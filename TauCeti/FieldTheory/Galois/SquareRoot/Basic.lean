/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.GroupTheory.Index.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases

/-!
# Automorphisms acting on square roots

An automorphism `σ` of a commutative `F`-algebra `L` without zero divisors sends a square root `x`
of an element of `F` to another square root of it, so `σ x = x` or `σ x = -x`. An algebra tower
also allows the radicands to come from a smaller semiring. Consequently an automorphism is
known on such roots once its signs on them are, and a group of automorphisms in which only the
identity fixes each of `n` square roots has at most `2ⁿ` elements. Conversely, a square root
generating a quadratic extension is negated by an automorphism, and in a normal extension with
`2 ≠ 0` a square root fixed by every automorphism lies in the base field.

## Main results

* `AlgEquiv.apply_eq_or_eq_neg_of_sq_eq`: `σ x = ± x` when `x ^ 2` comes from the base.
* `TauCeti.index_stabilizer_dvd_two_of_sq_eq`: the automorphisms fixing such a square root form a
  subgroup of index `1` or `2`.
* `TauCeti.exists_algEquiv_apply_eq_neg_of_sq_eq`: some automorphism negates a square root
  `y` generating a quadratic extension `K⟮y⟯ / K`.
* `TauCeti.two_ne_zero_of_sq_eq`: a separable square root outside the base field
  forces `2 ≠ 0` in the base field.
* `TauCeti.mem_range_algebraMap_of_sq_eq_of_forall_apply_eq`: in a normal extension, with
  `2 ≠ 0` in the base field, a square root fixed by every automorphism lies in the base field.
* `Subgroup.exists_mem_apply_eq_self_and_apply_eq_neg`: a subgroup that contains an element negating
  `y`, and an element negating a square root `x` and fixing `y`, contains one that fixes `x` and
  negates `y`.
* `Subgroup.card_le_two_pow_of_forall_apply_eq_self`: a subgroup in which only the identity fixes
  each of `n` square roots has at most `2ⁿ` elements.
* `Subgroup.card_eq_four_of_exists_apply_eq_neg`: a finite subgroup of order at most four
  that negates two elements and their nonzero product has order four when multiplication by
  `2` is injective.
-/

public section

open scoped IntermediateField

namespace AlgEquiv

variable {R F L : Type*} [CommSemiring R] [CommSemiring F] [CommRing L] [NoZeroDivisors L]
  [Algebra R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]

/-- An automorphism sends a square root of an element of the base semiring `R` to plus or minus
itself. -/
theorem apply_eq_or_eq_neg_of_sq_eq (σ : L ≃ₐ[F] L) {x : L} {c : R}
    (hx : x ^ 2 = algebraMap R L c) : σ x = x ∨ σ x = -x :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hx, IsScalarTower.algebraMap_apply R F L, commutes])

end AlgEquiv

namespace TauCeti

/-- **The stabilizer of a square root has index at most two**: if `x ^ 2` comes from the base
semiring `R`, the automorphisms of `L` fixing `x` form a subgroup of index `1` or `2` of
`L ≃ₐ[F] L`, since every automorphism fixes or negates `x`. -/
theorem index_stabilizer_dvd_two_of_sq_eq {R F L : Type*} [CommSemiring R] [CommSemiring F]
    [CommRing L] [NoZeroDivisors L] [Algebra R F] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] {x : L} {c : R} (hx : x ^ 2 = algebraMap R L c) :
    (MulAction.stabilizer (L ≃ₐ[F] L) x).index ∣ 2 := by
  refine Subgroup.index_dvd_two_of_mul_mem fun a b ha hb ↦ ?_
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at ha hb ⊢
  rw [AlgEquiv.mul_apply, (b.apply_eq_or_eq_neg_of_sq_eq hx).resolve_left hb, map_neg,
    (a.apply_eq_or_eq_neg_of_sq_eq hx).resolve_left ha, neg_neg]

/-- **A square root generating a quadratic extension is negated by an automorphism**:
if `L = K⟮y⟯` is an extension of degree two and `y ^ 2 ∈ K`, then some `K`-automorphism
of `L` sends `y` to `-y`. In characteristic `2` the identity does it; otherwise the extension is
separable. -/
theorem exists_algEquiv_apply_eq_neg_of_sq_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hL : Module.finrank K L = 2) {y : L} (hgen : K⟮y⟯ = ⊤) {c : K}
    (hy : y ^ 2 = algebraMap K L c) : ∃ σ : L ≃ₐ[K] L, σ y = -y := by
  by_cases h2 : (2 : K) = 0
  · refine ⟨.refl, ?_⟩
    have h2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 2, h2, map_zero]
    rw [AlgEquiv.coe_refl, id_eq]
    exact eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2L, zero_mul])
  have : Algebra.IsSeparable K L := Algebra.isSeparable_of_finrank_eq_two h2 hL
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  refine ⟨σ, (σ.apply_eq_or_eq_neg_of_sq_eq hy).resolve_left fun h ↦ hσ ?_⟩
  apply IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hgen
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact h

/-- A separable square root outside the base field forces the characteristic
to differ from `2`: in characteristic `2`, separability of `α` gives `K⟮α⟯ = K⟮α ^ 2⟯`, and
`α ^ 2` comes from `K`, so `α` would lie in `K`. -/
theorem two_ne_zero_of_sq_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : K} {α : L} (hsep : IsSeparable K α) (hα : α ^ 2 = algebraMap K L c)
    (hαK : α ∉ Set.range (algebraMap K L)) : (2 : K) ≠ 0 := by
  intro h2
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K L hsep 2
  rw [hα] at h
  refine hαK ?_
  have hmem : α ∈ K⟮α⟯ := IntermediateField.mem_adjoin_simple_self K α
  rw [h, IntermediateField.adjoin_simple_eq_bot_iff.mpr
    (IntermediateField.mem_bot.mpr ⟨c, rfl⟩)] at hmem
  exact IntermediateField.mem_bot.mp hmem

/-- **A square root fixed by every automorphism lies in the base field.** In a normal extension
`L/K` with `2 ≠ 0` in `K`, if `a ^ 2 ∈ K` and every `K`-automorphism of `L` fixes `a`, then
`a ∈ K`. The hypothesis `2 ≠ 0` is needed: in characteristic `2` a square root of a nonsquare is
purely inseparable, so every automorphism fixes it. -/
theorem mem_range_algebraMap_of_sq_eq_of_forall_apply_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Normal K L] {a : L} {c : K} (ha : a ^ 2 = algebraMap K L c)
    (h2 : (2 : K) ≠ 0) (hfix : ∀ g : L ≃ₐ[K] L, g a = a) :
    a ∈ Set.range (algebraMap K L) := by
  -- `a` is separable, being a square root of `c`, and it lies in the perfect closure
  have hsep : IsSeparable K a := isSeparable_of_pow_eq_algebraMap (by exact_mod_cast h2) ha
  have hmem : a ∈ separableClosure K L ⊓ perfectClosure K L :=
    ⟨mem_separableClosure_iff.mpr hsep, mem_perfectClosure_iff_fixed.mpr hfix⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  exact IntermediateField.mem_bot.mp hmem

end TauCeti

namespace Subgroup

variable {R F L : Type*} [CommSemiring R] [CommSemiring F] [CommRing L] [NoZeroDivisors L]
  [Algebra R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]

/-- **Correcting a sign.** Let `x` be a square root of an element of `R`. If a subgroup of
`L ≃ₐ[F] L` contains an element `φ` that negates `y` and an element `σ` that negates `x` and fixes
`y`, then it contains an element that fixes `x` and negates `y`, namely `φ` or `φ * σ`. -/
theorem exists_mem_apply_eq_self_and_apply_eq_neg (H : Subgroup (L ≃ₐ[F] L)) {x y : L} {c : R}
    (hx : x ^ 2 = algebraMap R L c) {φ σ : L ≃ₐ[F] L} (hφ : φ ∈ H) (hφy : φ y = -y) (hσ : σ ∈ H)
    (hσx : σ x = -x) (hσy : σ y = y) : ∃ ψ ∈ H, ψ x = x ∧ ψ y = -y := by
  rcases φ.apply_eq_or_eq_neg_of_sq_eq hx with hφx | hφx
  · exact ⟨φ, hφ, hφx, hφy⟩
  · exact ⟨φ * σ, mul_mem hφ hσ, by simp [hσx, hφx], by simp [hσy, hφy]⟩

/-- A subgroup of `L ≃ₐ[F] L` in which only the identity fixes each of `n` square roots of elements
of `R` has at most `2ⁿ` elements: an element is determined by the signs by which it acts on
them. -/
theorem card_le_two_pow_of_forall_apply_eq_self (H : Subgroup (L ≃ₐ[F] L))
    {n : ℕ} {y : Fin n → L} {c : Fin n → R} (hy : ∀ k, y k ^ 2 = algebraMap R L (c k))
    (h : ∀ τ ∈ H, (∀ k, τ (y k) = y k) → τ = 1) : Nat.card H ≤ 2 ^ n := by
  classical
  let f : H → Fin n → Bool := fun τ k => decide ((τ : L ≃ₐ[F] L) (y k) = y k)
  have hf : Function.Injective f := by
    intro σ τ hστ
    have hk (k : Fin n) : (σ : L ≃ₐ[F] L) (y k) = (τ : L ≃ₐ[F] L) (y k) := by
      have h := congrFun hστ k
      simp only [f, decide_eq_decide] at h
      rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq (σ : L ≃ₐ[F] L) (hy k) with h1 | h1
      · rw [h1, h.mp h1]
      · rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq (τ : L ≃ₐ[F] L) (hy k) with h2 | h2
        · rw [h.mpr h2, h2]
        · rw [h1, h2]
    have h1 := h ((τ : L ≃ₐ[F] L)⁻¹ * σ) (mul_mem (inv_mem τ.property) σ.property) fun k => by
      simp only [AlgEquiv.mul_apply, hk k, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply]
    exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  simpa using Nat.card_le_card_of_injective f hf

/-- A finite subgroup of `L ≃ₐ[F] L` with at most four elements, containing elements that negate
`y`, `z`, and their nonzero product, has exactly four elements when multiplication by `2` is
injective. -/
theorem card_eq_four_of_exists_apply_eq_neg {F L : Type*} [CommSemiring F] [Ring L]
    [Algebra F L] (H : Subgroup (L ≃ₐ[F] L)) [Finite H] (h2 : IsLeftRegular (2 : L))
    (hle : Nat.card H ≤ 4) {y z : L} (hyz : y * z ≠ 0)
    (h₁ : ∃ τ ∈ H, τ y = -y) (h₂ : ∃ τ ∈ H, τ z = -z)
    (h₃ : ∃ τ ∈ H, τ (y * z) = -(y * z)) : Nat.card H = 4 := by
  have hy := left_ne_zero_of_mul hyz
  have hz := right_ne_zero_of_mul hyz
  obtain ⟨τ₁, hτ₁, hτ₁y⟩ := h₁
  obtain ⟨τ₂, hτ₂, hτ₂z⟩ := h₂
  obtain ⟨τ₃, hτ₃, hτ₃yz⟩ := h₃
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hc : Nat.card H
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hc).1
    exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨τ₁, hτ₁⟩ : H) 1))
      (AlgEquiv.ne_one_of_apply_eq_neg τ₁ h2 hy hτ₁y)
  · obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : H)).mp hc
    have heq {τ : L ≃ₐ[F] L} (hτ : τ ∈ H) (hτ1 : τ ≠ 1) : τ = u :=
      congrArg Subtype.val (hu ⟨τ, hτ⟩ fun h => hτ1 (congrArg Subtype.val h))
    have h12 : τ₃ = τ₁ :=
      (heq hτ₃ (AlgEquiv.ne_one_of_apply_eq_neg τ₃ h2 hyz hτ₃yz)).trans
        (heq hτ₁ (AlgEquiv.ne_one_of_apply_eq_neg τ₁ h2 hy hτ₁y)).symm
    have h22 : τ₃ = τ₂ :=
      (heq hτ₃ (AlgEquiv.ne_one_of_apply_eq_neg τ₃ h2 hyz hτ₃yz)).trans
        (heq hτ₂ (AlgEquiv.ne_one_of_apply_eq_neg τ₂ h2 hz hτ₂z)).symm
    rw [h12, map_mul, hτ₁y, h12.symm.trans h22, hτ₂z, neg_mul_neg] at hτ₃yz
    exact False.elim
      (AlgEquiv.ne_one_of_apply_eq_neg (1 : L ≃ₐ[F] L) h2 hyz hτ₃yz rfl)
  · have hpow : τ₁ ^ 3 = 1 := by
      simpa only [hc, coe_pow, coe_one] using
        congrArg Subtype.val (pow_card_eq_one' (x := (⟨τ₁, hτ₁⟩ : H)))
    have hneg := congrArg (fun σ : L ≃ₐ[F] L => σ y) hpow
    simp only [pow_succ, pow_zero, AlgEquiv.mul_apply, AlgEquiv.one_apply, hτ₁y,
      map_neg, neg_neg] at hneg
    exact False.elim (AlgEquiv.ne_one_of_apply_eq_neg (1 : L ≃ₐ[F] L) h2 hy hneg.symm rfl)
  · rfl

end Subgroup
