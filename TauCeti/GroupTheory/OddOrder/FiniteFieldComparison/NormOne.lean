/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Norm-one scalars and finite-field comparison lemmas (Appendix C)

This file establishes the finite-field structure and Lemmas C.1 and C.2 from Bender and
Glauberman, Appendix C, used in the proof of the Odd Order prime comparison theorem.

## Main results

* `TauCeti.GroupTheory.OddOrder.mem_rootsOfUnity_iff_norm_eq_one`,
  `TauCeti.GroupTheory.OddOrder.natCard_rootsOfUnity_norm`,
  `TauCeti.GroupTheory.OddOrder.zmod_inter_rootsOfUnity_eq_one`,
  `TauCeti.GroupTheory.OddOrder.exists_unique_zmod_mul_rootsOfUnity`: identification of
  `rootsOfUnity ((p ^ q - 1) / (p - 1)) F` as the kernel of `Algebra.norm (ZMod p)` and the
  direct-product factorization `Fˣ ≃ (ZMod p)ˣ × rootsOfUnity ((p ^ q - 1) / (p - 1)) F`.
* `TauCeti.GroupTheory.OddOrder.appendixC_action_fixedPointFree`,
  `TauCeti.GroupTheory.OddOrder.appendixC_not_mem_normalizer_U`: freeness of the scalar
  conjugation action of `U` on `P \ {1}`.
* `TauCeti.GroupTheory.OddOrder.appendixC_le_of_inv_closed`: Lemma C.1 (polynomial bound
  `p ≤ q` from inversion closure of `{a ∈ F | N(a) = N(2 - a) = 1}`).
* `TauCeti.GroupTheory.OddOrder.appendixC_exists_norm_one_pair`: Lemma C.2 (existence of
  `a ≠ 1` with `N(a) = N(2 - a) = 1` for primes `q < p` under coprimality).

## References

* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, LMS Lecture Note
  Series 188, Cambridge University Press, 1994, Appendix C, Lemmas C.1 and C.2.
-/

namespace TauCeti.GroupTheory.OddOrder

public section

noncomputable section

open scoped BigOperators

/-! ### Arithmetic and finite-field norm structure -/

private theorem div_sub_one_mul {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    (p ^ q - 1) / (p - 1) * (p - 1) = p ^ q - 1 := by
  rw [← Nat.geomSum_eq hp q]
  exact (Nat.sub_eq_of_eq_add (by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p), eq_comm] using
      geom_sum_mul_add (p - 1) q)).symm

private theorem coprime_div_sub_one_iff {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1) ↔ Nat.Coprime q (p - 1) := by
  rw [← Nat.geomSum_eq hp q, Nat.Coprime, Nat.Coprime]
  have hmod : (∑ i ∈ Finset.range q, p ^ i) ≡ q [MOD p - 1] := by
    have : NeZero (p - 1) := ⟨by omega⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hp1 : (p : ZMod (p - 1)) = 1 := by
      rw [show p = (p - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simp [hp1]
  rw [hmod.gcd_eq]

/-- For primes `q < p` with `(p ^ q - 1) / (p - 1)` coprime to `p - 1`, both primes are odd with
`5 ≤ p` and `3 ≤ q`. -/
theorem appendixC_prime_bounds_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) (hlt : q < p) :
    5 ≤ p ∧ 3 ≤ q ∧ Odd p ∧ Odd q := by
  have hqcop := (coprime_div_sub_one_iff hp.two_le q).mp hcop
  have hpod : Odd p := hp.odd_of_ne_two (by have := hq.two_le; omega)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ p - 1 := by rcases hpod with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    exact absurd (Nat.dvd_gcd dvd_rfl hev) (by rw [hqcop.gcd_eq_one]; decide)
  have hqod : Odd q := hq.odd_of_ne_two hq2
  exact ⟨by rcases hpod with ⟨k, rfl⟩; have := hq.two_le; omega,
    by have := hq.two_le; omega, hpod, hqod⟩

/-- The `(p ^ q - 1) / (p - 1)`-th roots of unity in `F` are precisely the units of norm `1`. -/
theorem mem_rootsOfUnity_iff_norm_eq_one {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q) (u : Fˣ) :
    u ∈ rootsOfUnity ((p ^ q - 1) / (p - 1)) F ↔ Algebra.norm (ZMod p) (u : F) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_rootsOfUnity', ← (algebraMap (ZMod p) F).injective.eq_iff, map_one,
    FiniteField.algebraMap_norm_eq_pow, hcard, Nat.card_zmod]

/-- The norm-one subgroup `rootsOfUnity ((p ^ q - 1) / (p - 1)) F` has order
`(p ^ q - 1) / (p - 1)`. -/
theorem natCard_rootsOfUnity_norm {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q) :
    Nat.card (rootsOfUnity ((p ^ q - 1) / (p - 1)) F) = (p ^ q - 1) / (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hker : rootsOfUnity ((p ^ q - 1) / (p - 1)) F =
      (Units.map (Algebra.norm (ZMod p) : F →* ZMod p)).ker := by
    ext u; rw [mem_rootsOfUnity_iff_norm_eq_one hp hcard, MonoidHom.mem_ker, Units.ext_iff]; rfl
  have hind : (Units.map (Algebra.norm (ZMod p) : F →* ZMod p)).ker.index = p - 1 := by
    rw [show p - 1 = Nat.card (ZMod p)ˣ by rw [Nat.card_units, Nat.card_zmod]]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (FiniteField.unitsMap_norm_surjective (ZMod p) F))
  rw [hker]
  exact Nat.eq_div_of_mul_eq_left (by have := hp.two_le; omega) (by
    rw [← hind, Subgroup.card_mul_index, Nat.card_units, hcard])

/-- When `(p ^ q - 1) / (p - 1)` is coprime to `p - 1`, the prime-field units `(ZMod p)ˣ` and the
norm-one subgroup `rootsOfUnity ((p ^ q - 1) / (p - 1)) F` intersect trivially in `F`. -/
theorem zmod_inter_rootsOfUnity_eq_one {F : Type*} [Field F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {r : (ZMod p)ˣ} {u : rootsOfUnity ((p ^ q - 1) / (p - 1)) F}
    (heq : algebraMap (ZMod p) F (r : ZMod p) = ((u : Fˣ) : F)) : r = 1 ∧ u = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hrp : r ^ (p - 1) = 1 := by
    have := pow_card_eq_one (x := r)
    rwa [Fintype.card_units, ZMod.card] at this
  have hum : (u : Fˣ) ^ ((p ^ q - 1) / (p - 1)) = 1 := (mem_rootsOfUnity _ (u : Fˣ)).mp u.prop
  have hup : (u : Fˣ) ^ (p - 1) = 1 := Units.ext <| by
    simpa [← heq, ← map_pow] using congrArg (algebraMap (ZMod p) F) (congrArg Units.val hrp)
  have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hum) (orderOf_dvd_of_pow_eq_one hup)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  have hu1 : (u : Fˣ) = 1 := orderOf_eq_one_iff.mp hdvd
  exact ⟨Units.ext ((algebraMap (ZMod p) F).injective (by simp [heq, hu1])), Subtype.ext hu1⟩

private noncomputable def zmodRootsEquiv {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    (ZMod p)ˣ × rootsOfUnity ((p ^ q - 1) / (p - 1)) F ≃ Fˣ := by
  have : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite F; let := Fintype.ofFinite Fˣ
  let := Fintype.ofFinite (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)
  let f : (ZMod p)ˣ × rootsOfUnity ((p ^ q - 1) / (p - 1)) F → Fˣ :=
    fun x ↦ Units.map (algebraMap (ZMod p) F).toMonoidHom x.fst * (x.snd : Fˣ)
  have hinj : Function.Injective f := by
    rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ h
    have heq : algebraMap (ZMod p) F ((r₁ * r₂⁻¹ : (ZMod p)ˣ) : ZMod p) =
        (((u₂ * u₁⁻¹ : rootsOfUnity ((p ^ q - 1) / (p - 1)) F) : Fˣ) : F) := by
      have hval := congrArg Units.val h
      simp only [f, Units.val_mul, Units.coe_map] at hval
      have hr2 : algebraMap (ZMod p) F (r₂ : ZMod p) ≠ 0 := by simp
      have hu1 : ((u₁ : Fˣ) : F) ≠ 0 := (u₁ : Fˣ).ne_zero
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, Subgroup.coe_mul,
        Units.val_mul, InvMemClass.coe_inv, Units.val_inv_eq_inv_val]
      field_simp [hr2, hu1]; linear_combination hval
    obtain ⟨hr, hu⟩ := zmod_inter_rootsOfUnity_eq_one hp hcop heq
    exact Prod.ext (mul_inv_eq_one.mp hr) (mul_inv_eq_one.mp hu).symm
  exact Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    rw [Fintype.card_prod, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Fintype.card_eq_nat_card, Nat.card_units, Nat.card_units, Nat.card_zmod, hcard,
      natCard_rootsOfUnity_norm hp hcard, mul_comm, div_sub_one_mul hp.two_le q]⟩

/-- Every nonzero element of `F` factors uniquely as `algebraMap r * u` with `r : (ZMod p)ˣ` and
`u ∈ rootsOfUnity ((p ^ q - 1) / (p - 1)) F`. -/
theorem exists_unique_zmod_mul_rootsOfUnity {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) {z : F} (hz : z ≠ 0) :
    ∃! x : (ZMod p)ˣ × rootsOfUnity ((p ^ q - 1) / (p - 1)) F,
      algebraMap (ZMod p) F (x.fst : ZMod p) * ((x.snd : Fˣ) : F) = z := by
  let e := zmodRootsEquiv hp hcard hcop
  refine ⟨e.symm (Units.mk0 z hz), ?_, fun x hx ↦ ?_⟩
  · exact congrArg Units.val (e.apply_symm_apply (Units.mk0 z hz))
  · exact e.eq_symm_apply.mpr (Units.ext hx)

/-- The conjugation action of `U` on `P` in Appendix C is fixed-point-free on `P \ {1}`. -/
theorem appendixC_action_fixedPointFree {G F : Type*} [Group G] [Field F] {m : ℕ}
    {P U : Subgroup G} (Pe : Multiplicative F ≃* P) (Ue : rootsOfUnity m F ≃* U)
    (hact : ∀ (z : F) (w : rootsOfUnity m F),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G))
    {z : F} {w : rootsOfUnity m F}
    (hfix : (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
      (Pe (Multiplicative.ofAdd z) : G)) : z = 0 ∨ w = 1 := by
  rw [hact] at hfix
  have hmul : z * ((w : Fˣ) : F) = z := by
    simpa using congrArg Multiplicative.toAdd (Pe.injective (Subtype.ext hfix))
  rcases eq_or_ne z 0 with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext (Units.ext (mul_left_cancel₀ hz (by simpa using hmul))))

/-- When `rootsOfUnity m F` is nontrivial and `P ⊓ U = ⊥`, the image of `1 ∈ F` in `P` does not
normalize `U`. -/
theorem appendixC_not_mem_normalizer_U {G F : Type*} [Group G] [Field F] {m : ℕ}
    {P U : Subgroup G} (Pe : Multiplicative F ≃* P) (Ue : rootsOfUnity m F ≃* U)
    (hPU : P ⊓ U = ⊥) [Nontrivial (rootsOfUnity m F)]
    (hact : ∀ (z : F) (w : rootsOfUnity m F),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G)) :
    (Pe (Multiplicative.ofAdd (1 : F)) : G) ∉ Subgroup.normalizer (U : Set G) := by
  intro hnorm
  obtain ⟨w, hw1⟩ := exists_ne (1 : rootsOfUnity m F)
  let s : G := (Pe (Multiplicative.ofAdd (1 : F)) : G)
  have hcommP : (Ue w : G)⁻¹ * s⁻¹ * (Ue w : G) * s ∈ P := by
    have hinv : s⁻¹ = (Pe (Multiplicative.ofAdd (-1 : F)) : G) := by
      simp [s, ← InvMemClass.coe_inv, ← map_inv, ← ofAdd_neg]
    rw [hinv, hact]; exact mul_mem (Pe _).prop (Pe _).prop
  have hcommU : (Ue w : G)⁻¹ * s⁻¹ * (Ue w : G) * s ∈ U := by
    simpa [mul_assoc] using mul_mem (inv_mem (Ue w).prop)
      ((Subgroup.mem_normalizer_iff''.mp hnorm _).mp (Ue w).prop)
  have hcomm1 : (Ue w : G)⁻¹ * s⁻¹ * (Ue w : G) * s = 1 :=
    Subgroup.mem_bot.mp (hPU ▸ ⟨hcommP, hcommU⟩)
  have hfix : (Ue w : G)⁻¹ * s * (Ue w : G) = s := by
    calc _ = ((Ue w : G)⁻¹ * s⁻¹ * (Ue w : G))⁻¹ := by group
      _ = (s⁻¹)⁻¹ := by congr 1; exact eq_inv_of_mul_eq_one_left hcomm1
      _ = s := inv_inv _
  rcases appendixC_action_fixedPointFree Pe Ue hact hfix with h0 | hw
  · exact one_ne_zero h0
  · exact hw1 hw

/-! ### Lemma C.1: polynomial bound under inversion closure -/

private theorem mem_E_iter_ratio {F : Type*} [Field F] [Finite F] {p : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) {a : F}
    (ha : Algebra.norm (ZMod p) a = 1) (h2a : Algebra.norm (ZMod p) (2 - a) = 1)
    (hinv : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) x⁻¹ = 1 ∧ Algebra.norm (ZMod p) (2 - x⁻¹) = 1) (k : ℕ) :
    Algebra.norm (ZMod p) ((1 - a) * (k : F) + 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let h : ℕ → F := fun n ↦ (1 - a) * (n : F) + 1
  have hstep : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) (2 - x)⁻¹ = 1 ∧ Algebra.norm (ZMod p) (2 - (2 - x)⁻¹) = 1 :=
    fun x hx h2x ↦ hinv (2 - x) h2x (by simpa using hx)
  have hrat : ∀ n : ℕ, Algebra.norm (ZMod p) (h n / h (n + 1)) = 1 ∧
      Algebra.norm (ZMod p) (2 - h n / h (n + 1)) = 1 ∧ h (n + 1) ≠ 0 := by
    intro n; induction n with
    | zero =>
      have h1ne : h 1 ≠ 0 := fun h0 ↦ zero_ne_one (by
        have h2 : 2 - a = 0 := by simp only [h, Nat.cast_one, mul_one] at h0; linear_combination h0
        rw [← h2a, h2, Algebra.norm_zero])
      have hEq : h 0 / h 1 = (2 - a)⁻¹ := by
        simp only [h, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one, one_div]
        congr 1; ring
      have ⟨hA, hB⟩ := hstep a ha h2a
      exact ⟨hEq ▸ hA, hEq ▸ hB, h1ne⟩
    | succ n ih =>
      obtain ⟨hA, hB, hn1⟩ := ih; have ⟨hA', hB'⟩ := hstep _ hA hB
      have h2ne : 2 - h n / h (n + 1) ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [← hB, h0, Algebra.norm_zero])
      have hident : 2 - h n / h (n + 1) = h (n + 2) / h (n + 1) := by
        field_simp [hn1]; simp only [h]; push_cast; ring
      have hn2 : h (n + 2) ≠ 0 := fun h0 ↦ h2ne (by rw [hident, h0, zero_div])
      have hEq : h (n + 1) / h (n + 2) = (2 - h n / h (n + 1))⁻¹ := by rw [hident, inv_div]
      exact ⟨hEq ▸ hA', hEq ▸ hB', hn2⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hr, _, hk1⟩ := hrat k
    have hmul : Algebra.norm (ZMod p) (h k / h (k + 1)) * Algebra.norm (ZMod p) (h (k + 1)) =
        Algebra.norm (ZMod p) (h k) := by rw [← map_mul, div_mul_cancel₀ _ hk1]
    rwa [hr, one_mul, ih] at hmul

private theorem eval_normPoly_eq_one {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [CharP F p] [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q) {a : F}
    (ha : Algebra.norm (ZMod p) a = 1) (h2a : Algebra.norm (ZMod p) (2 - a) = 1)
    (hinv : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) x⁻¹ = 1 ∧ Algebra.norm (ZMod p) (2 - x⁻¹) = 1) (r : ZMod p) :
    (∏ i ∈ Finset.range q, (Polynomial.C ((1 - a) ^ p ^ i) * Polynomial.X + 1)).eval
      (algebraMap (ZMod p) F r) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have haddp : ∀ i (x y : F), (x + y) ^ p ^ i = x ^ p ^ i + y ^ p ^ i := fun i x y ↦ by
    induction i with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hrp : ∀ n : ℕ, r ^ p ^ n = r := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hpow : (∏ i ∈ Finset.range q, (Polynomial.C ((1 - a) ^ p ^ i) * Polynomial.X + 1)).eval
      (algebraMap (ZMod p) F r) =
      ((1 - a) * (r.val : F) + 1) ^ ((p ^ q - 1) / (p - 1)) := by
    rw [Polynomial.eval_prod, ← Nat.geomSum_eq hp.two_le q, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, haddp, mul_pow, one_pow, ← map_natCast (algebraMap (ZMod p) F),
      ZMod.natCast_zmod_val, ← map_pow, hrp]
  rw [hpow]
  have h1 := congrArg (algebraMap (ZMod p) F) (mem_E_iter_ratio hp ha h2a hinv r.val)
  rwa [map_one, FiniteField.algebraMap_norm_eq_pow, hcard, Nat.card_zmod] at h1

/-- **Lemma C.1** (Bender-Glauberman, Appendix C): if `{a ∈ F | N(a) = 1 ∧ N(2 - a) = 1}` is
closed under inversion and contains an element `a ≠ 1`, then `p ≤ q`. -/
theorem appendixC_le_of_inv_closed {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [CharP F p] [Algebra (ZMod p) F] (hp : p.Prime) (hq : 0 < q) (hcard : Nat.card F = p ^ q)
    (a : F) (ha : Algebra.norm (ZMod p) a = 1) (h2a : Algebra.norm (ZMod p) (2 - a) = 1)
    (ha1 : a ≠ 1)
    (hinv : ∀ x : F, Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
      Algebra.norm (ZMod p) x⁻¹ = 1 ∧ Algebra.norm (ZMod p) (2 - x⁻¹) = 1) : p ≤ q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  open Polynomial in
  let P : F[X] := ∏ i ∈ Finset.range q, (C ((1 - a) ^ p ^ i) * X + 1)
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hlin : ∀ i : ℕ, (C ((1 - a) ^ p ^ i) * X + 1 : F[X]).natDegree = 1 := fun i ↦ by
    have h1 : (C ((1 - a) ^ p ^ i) * X : F[X]).natDegree = 1 :=
      natDegree_C_mul_X _ (pow_ne_zero _ h1a)
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, h1]; omega), h1]
  have hdeg : P.natDegree = q := by
    rw [Polynomial.natDegree_prod _ _ fun i _ h0 ↦ by
      have := hlin i; rw [h0, natDegree_zero] at this; omega]
    rw [Finset.sum_congr rfl fun i _ ↦ hlin i]; simp
  have hP1ne : P - 1 ≠ 0 := fun h0 ↦ by
    have := hdeg; rw [sub_eq_zero.mp h0, Polynomial.natDegree_one] at this; omega
  have hcard_le : (Finset.univ.image (algebraMap (ZMod p) F)).card ≤ (P - 1).roots.card :=
    (Finset.card_le_card fun x hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1ne).mpr ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one,
        eval_normPoly_eq_one hp hcard ha h2a hinv r, sub_self]).trans
      (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) F).injective, Finset.card_univ,
    ZMod.card p] at hcard_le
  exact hcard_le.trans ((Polynomial.card_roots' _).trans
    ((Polynomial.natDegree_sub_le _ _).trans (by simp [hdeg])))

/-! ### Lemma C.2: existence of a nontrivial norm-one pair -/

private theorem irreducible_cubic_of_no_root {K : Type*} [Field K] {g : Polynomial K}
    (hdeg : g.natDegree = 3) (hno : ∀ r : K, g.eval r ≠ 0) : Irreducible g := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv ↦ ?_⟩
  have hu0 : u ≠ 0 := fun h ↦ hg0 (by simp [huv, h])
  have hv0 : v ≠ 0 := fun h ↦ hg0 (by simp [huv, h])
  have hsum : u.natDegree + v.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
  have h0u : ∀ f : Polynomial K, f ≠ 0 → f.natDegree = 0 → IsUnit f := fun f hf0 hd ↦
    Polynomial.isUnit_iff.mpr ⟨f.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hf0 <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, Polynomial.C_0],
      (Polynomial.eq_C_of_natDegree_eq_zero hd).symm⟩
  have hlin : ∀ f : Polynomial K, f.natDegree = 1 → ∃ r : K, f.eval r = 0 := fun f hf ↦ by
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf
    refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)]
    simp [div_eq_mul_inv]; field_simp [h1]; ring
  rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0 ∨ u.natDegree = 1 ∨ v.natDegree = 1) with
    h | h | h | h
  · exact Or.inl (h0u u hu0 h)
  · exact Or.inr (h0u v hv0 h)
  · obtain ⟨r, hr⟩ := hlin u h; exact absurd (by simp [huv, hr]) (hno r)
  · obtain ⟨r, hr⟩ := hlin v h; exact absurd (by simp [huv, hr]) (hno r)

private theorem exists_cubic_no_root {p : ℕ} (hp : p.Prime) :
    ∃ c : ZMod p, ∀ r : ZMod p,
      (Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C c) +
        (Polynomial.X - Polynomial.C 1)).eval r ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  open Polynomial in
  by_contra hall; push Not at hall; choose rf hrf using hall
  have hrf0 : ∀ c, rf c ≠ 0 := fun c h0 ↦ by have := hrf c; rw [h0] at this; simp at this
  have hrf2 : ∀ c, rf c ≠ 2 := fun c h2 ↦ by
    have := hrf c; rw [h2] at this
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
    exact one_ne_zero (by linear_combination this : (1 : ZMod p) = 0)
  have hinj : Function.Injective rf := fun c₁ c₂ h ↦ by
    have e1 := hrf c₁; have e2 := hrf c₂
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at e1 e2; rw [h] at e1
    rcases mul_eq_zero.mp (by linear_combination e1 - e2 :
      rf c₂ * (rf c₂ - 2) * (c₂ - c₁) = 0) with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 (hrf0 c₂)
      · exact absurd (sub_eq_zero.mp h0) (hrf2 c₂)
    · exact (sub_eq_zero.mp h0).symm
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hinj) 0; exact hrf0 c hc

private theorem exists_norm_one_pair_cubic {F : Type*} [Field F] [Finite F] {p : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ 3) :
    ∃ a : F, Algebra.norm (ZMod p) a = 1 ∧ Algebra.norm (ZMod p) (2 - a) = 1 ∧ a ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  open Polynomial in
  obtain ⟨c, hno⟩ := exists_cubic_no_root hp
  let g : (ZMod p)[X] := X * (X - C 2) * (X - C c) + (X - C 1)
  have h3 : (X * (X - C 2) * (X - C c) : (ZMod p)[X]).natDegree = 3 := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 2)) (X_sub_C_ne_zero c),
      natDegree_mul X_ne_zero (X_sub_C_ne_zero 2), natDegree_X, natDegree_X_sub_C,
      natDegree_X_sub_C]
  have h1lt3 : (X - C 1 : (ZMod p)[X]).natDegree <
      (X * (X - C 2) * (X - C c) : (ZMod p)[X]).natDegree := by
    have := natDegree_X_sub_C_le (1 : ZMod p); omega
  have hgmon : g.Monic :=
    ((monic_X.mul (monic_X_sub_C 2)).mul (monic_X_sub_C c)).add_of_left (degree_lt_degree h1lt3)
  have hgdeg : g.natDegree = 3 := by rw [natDegree_add_eq_left_of_natDegree_lt h1lt3, h3]
  have : Fact (Irreducible g) := ⟨irreducible_cubic_of_no_root hgdeg hno⟩
  let L := AdjoinRoot g; let pb := AdjoinRoot.powerBasis hgmon.ne_zero
  have hdim : pb.dim = 3 := by simp [pb, AdjoinRoot.powerBasis_dim, hgdeg]
  have hmin : minpoly (ZMod p) pb.gen = g := AdjoinRoot.minpoly_powerBasis_gen_of_monic hgmon
  have : Finite L := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let := Fintype.ofFinite F; let := Fintype.ofFinite L
  let e : L ≃ₐ[ZMod p] F := FiniteField.algEquivOfCardEq p (by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard,
      ← FiniteField.pow_finrank_eq_natCard p L, pb.finrank, hdim])
  refine ⟨e pb.gen, ?_, ?_, ?_⟩
  · rw [Algebra.norm_eq_of_algEquiv e, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hdim,
      hmin, coeff_zero_eq_eval_zero]
    simp only [g, eval_add, eval_mul, eval_sub, eval_X, eval_C]; ring
  · rw [show (2 : F) - e pb.gen = e (2 - pb.gen) by rw [map_sub, map_ofNat],
      Algebra.norm_eq_of_algEquiv e, Algebra.norm_eq_matrix_det pb.basis, map_sub,
      show Algebra.leftMulMatrix pb.basis (2 : L) = Matrix.scalar _ (2 : ZMod p) by
        rw [show (2 : L) = algebraMap (ZMod p) L 2 from (map_ofNat _ 2).symm, AlgHom.commutes]; rfl,
      ← Matrix.eval_charpoly, charpoly_leftMulMatrix pb, hmin]
    simp only [g, eval_add, eval_mul, eval_sub, eval_X, eval_C]; ring
  · intro h1
    have h0 := minpoly.aeval (ZMod p) pb.gen
    have hgen : pb.gen = 1 := e.injective (by simpa using h1)
    rw [hmin, hgen,
      show (1 : L) = algebraMap (ZMod p) L 1 from (map_one _).symm,
      Polynomial.aeval_algebraMap_apply] at h0
    exact hno 1 ((algebraMap (ZMod p) L).injective (by rw [map_zero]; exact h0))

private noncomputable def addChar (F : Type*) [Field F] (p : ℕ) [Algebra (ZMod p) F]
    (z : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p) ^ (Algebra.trace (ZMod p) F z).val

private theorem addChar_add {F : Type*} [Field F] {p : ℕ} [Algebra (ZMod p) F]
    (hp : p.Prime) (x y : F) : addChar F p (x + y) = addChar F p x * addChar F p y := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [addChar, map_add, ZMod.val_add, ← pow_add]
  set a := (Algebra.trace (ZMod p) F x).val + (Algebra.trace (ZMod p) F y).val
  conv_rhs => rw [← Nat.div_add_mod a p, pow_add, pow_mul,
    (Complex.isPrimitiveRoot_exp p hp.ne_zero).pow_eq_one, one_pow, one_mul]

private theorem addChar_star {F : Type*} [Field F] {p : ℕ} [Algebra (ZMod p) F]
    (hp : p.Prime) (x : F) : star (addChar F p x) = addChar F p (-x) := by
  have h1 : addChar F p x * addChar F p (-x) = 1 := by
    rw [← addChar_add hp, add_neg_cancel, addChar, map_zero, ZMod.val_zero, pow_zero]
  have hn : ‖addChar F p x‖ = 1 := by
    rw [addChar, norm_pow, show (2 * Real.pi * Complex.I / p : ℂ) =
      ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have h2 : addChar F p x * star (addChar F p x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  exact mul_left_cancel₀ (fun h0 ↦ by simp [h0] at h1) (h2.trans h1.symm)

private theorem sum_addChar_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q) (hq0 : 0 < q) (hlt : q < p)
    (z : F) : ∑ c : F, addChar F p (c * z) = if z = 0 then (p ^ q : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, addChar, map_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte]
    rw [Fintype.card_eq_nat_card, hcard, Nat.cast_pow]
  · simp only [hz, ↓reduceIte]
    have hpow : p ^ Module.finrank (ZMod p) F = p ^ q := by
      rw [FiniteField.pow_finrank_eq_natCard p F, hcard]
    have hfin := Nat.pow_right_injective hp.two_le hpow
    have hqne : (q : ZMod p) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd hq0 ((ZMod.natCast_eq_zero_iff q p).mp h0); omega
    have hχ1 : addChar F p 1 ≠ 1 := fun h1 ↦ by
      rw [addChar, ← map_one (algebraMap (ZMod p) F), Algebra.trace_algebraMap, nsmul_eq_mul,
        mul_one, hfin] at h1
      have hv : (q : ZMod p).val ≠ 0 := fun h0 ↦
        hqne (by rw [← ZMod.natCast_zmod_val (q : ZMod p), h0]; simp)
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv)
        ((Complex.isPrimitiveRoot_exp p hp.ne_zero).dvd_of_pow_eq_one _ h1))
        (not_le_of_gt (ZMod.val_lt _))
    have hsh : addChar F p 1 * ∑ c : F, addChar F p (c * z) = ∑ c : F, addChar F p (c * z) := by
      rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight z⁻¹) _ _ fun c ↦ ?_
      rw [← addChar_add hp]; simp [add_mul, inv_mul_cancel₀ hz, add_comm]
    exact (mul_eq_zero.mp (by linear_combination hsh :
      (addChar F p 1 - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hχ1)

private noncomputable def expSum (p q : ℕ) (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)] (c : F) : ℂ :=
  ∑ u : rootsOfUnity ((p ^ q - 1) / (p - 1)) F, addChar F p (c * ((u : Fˣ) : F))

private theorem expSum_mul {F : Type*} [Field F] {p q : ℕ} [Algebra (ZMod p) F]
    [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)] (c : F)
    (v : rootsOfUnity ((p ^ q - 1) / (p - 1)) F) :
    expSum p q F (c * ((v : Fˣ) : F)) = expSum p q F c :=
  Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun _ ↦ by simp [mul_assoc]

private theorem expSum_zero {F : Type*} [Field F] [Finite F] {p q : ℕ} [Algebra (ZMod p) F]
    [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)] (hp : p.Prime) (hcard : Nat.card F = p ^ q) :
    expSum p q F 0 = (((p ^ q - 1) / (p - 1) : ℕ) : ℂ) := by
  simp only [expSum, zero_mul, addChar, map_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_eq_nat_card, natCard_rootsOfUnity_norm hp hcard]

private theorem sum_nonzero_split {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] (hp : p.Prime) (hcard : Nat.card F = p ^ q)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) {α : Type*} [AddCommMonoid α]
    (g : F → α) (hg : ∀ (c : F) (u : rootsOfUnity ((p ^ q - 1) / (p - 1)) F),
      g (c * ((u : Fˣ) : F)) = g c) :
    ∑ c ∈ Finset.univ.erase (0 : F), g c =
      ((p ^ q - 1) / (p - 1)) • ∑ r : (ZMod p)ˣ, g (algebraMap (ZMod p) F (r : ZMod p)) := by
  let := Fintype.ofFinite (rootsOfUnity ((p ^ q - 1) / (p - 1)) F); let := Fintype.ofFinite Fˣ
  have h1 : ∑ c ∈ Finset.univ.erase (0 : F), g c = ∑ u : Fˣ, g (u : F) :=
    (Finset.sum_bij (fun (u : Fˣ) _ ↦ (u : F))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun c hc ↦ ⟨Units.mk0 c (Finset.mem_erase.mp hc).left, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h1, ← (zmodRootsEquiv hp hcard hcop).sum_comp]
  have h2 : ∀ x : (ZMod p)ˣ × rootsOfUnity ((p ^ q - 1) / (p - 1)) F,
      g (zmodRootsEquiv hp hcard hcop x : F) = g (algebraMap (ZMod p) F (x.fst : ZMod p)) :=
    fun ⟨r, u⟩ ↦ by simpa [zmodRootsEquiv] using hg (algebraMap (ZMod p) F r) u
  simp_rw [h2]; rw [Fintype.sum_prod_type_right]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    natCard_rootsOfUnity_norm hp hcard]

private theorem pos_div_sub_one {p q : ℕ} (hp : p.Prime) (hq0 : 0 < q) :
    0 < (p ^ q - 1) / (p - 1) := by
  rw [← Nat.geomSum_eq hp.two_le q]
  exact Finset.sum_pos (fun _ _ ↦ pow_pos hp.pos _) (Finset.nonempty_range_iff.mpr (by omega))

private theorem expSum_parseval {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)]
    (hp : p.Prime) (hcard : Nat.card F = p ^ q) (hq0 : 0 < q) (hlt : q < p)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    ∑ r : (ZMod p)ˣ, ‖expSum p q F (algebraMap (ZMod p) F (r : ZMod p))‖ ^ 2 =
      (p ^ q : ℝ) - (((p ^ q - 1) / (p - 1) : ℕ) : ℝ) := by
  classical
  let := Fintype.ofFinite F
  let m := (p ^ q - 1) / (p - 1)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_div_sub_one hp hq0).ne'
  have htot : ∑ c : F, (‖expSum p q F c‖ ^ 2 : ℂ) = (m : ℂ) * (p ^ q : ℂ) := by
    have hsq : ∀ c : F, (‖expSum p q F c‖ ^ 2 : ℂ) =
        ∑ v : rootsOfUnity m F, expSum p q F c * addChar F p (-(c * ((v : Fˣ) : F))) := fun c ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def, show expSum p q F c = ∑ v : rootsOfUnity m F,
          addChar F p (c * ((v : Fˣ) : F)) from rfl, star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [addChar_star hp]
    simp_rw [hsq]; rw [Finset.sum_comm]
    trans ∑ _v : rootsOfUnity m F, (p ^ q : ℂ)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_equiv (Equiv.mulRight₀ ((v : Fˣ) : F) (v : Fˣ).ne_zero) _
        (fun c : F ↦ expSum p q F c * addChar F p (-c)) fun c ↦ by
          change expSum p q F c * addChar F p (-(c * ((v : Fˣ) : F))) =
            expSum p q F (c * ((v : Fˣ) : F)) * addChar F p (-(c * ((v : Fˣ) : F)))
          rw [expSum_mul c v]]
      have h2 : ∀ c : F, expSum p q F c * addChar F p (-c) =
          ∑ u : rootsOfUnity m F, addChar F p (c * (((u : Fˣ) : F) - 1)) := fun c ↦ by
        rw [expSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← addChar_add hp]; congr 1; ring
      simp_rw [h2]; rw [Finset.sum_comm]
      simp_rw [sum_addChar_mul hp hcard hq0 hlt, sub_eq_zero]
      rw [Finset.sum_eq_single (1 : rootsOfUnity m F) (fun u _ hu ↦ by
        simp [show ((u : Fˣ) : F) ≠ 1 from fun h ↦ hu (Subtype.ext (Units.ext h))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        natCard_rootsOfUnity_norm hp hcard]
  have htotR : ∑ c : F, ‖expSum p q F c‖ ^ 2 = (m : ℝ) * (p ^ q : ℝ) := by exact_mod_cast htot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), expSum_zero hp hcard,
    Complex.norm_natCast, sum_nonzero_split hp hcard hcop _ (fun c u ↦ by rw [expSum_mul]),
    nsmul_eq_mul] at htotR
  apply mul_left_cancel₀ hm0
  have hfin : (m : ℝ) * ∑ r : (ZMod p)ˣ,
      ‖expSum p q F (algebraMap (ZMod p) F (r : ZMod p))‖ ^ 2 =
        (m : ℝ) * ((p ^ q : ℝ) - (m : ℝ)) := by
    change (m : ℝ) ^ 2 + (m : ℝ) * _ = (m : ℝ) * (p ^ q : ℝ) at htotR
    linear_combination htotR
  convert hfin using 2

private theorem expSum_sq_sum {F : Type*} [Field F] [Fintype F] {p q : ℕ}
    [Algebra (ZMod p) F] [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)]
    (hp : p.Prime) (hcard : Nat.card F = p ^ q) (hq0 : 0 < q) (hlt : q < p) :
    ∑ c : F, expSum p q F c ^ 2 * addChar F p (-(2 * c)) =
      (p ^ q : ℂ) * (Nat.card {u : rootsOfUnity ((p ^ q - 1) / (p - 1)) F //
        Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1} : ℂ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let m := (p ^ q - 1) / (p - 1)
  have h2 : ∀ c : F, expSum p q F c ^ 2 * addChar F p (-(2 * c)) =
      ∑ u : rootsOfUnity m F, ∑ v : rootsOfUnity m F,
        addChar F p (c * (((u : Fˣ) : F) + ((v : Fˣ) : F) - 2)) := fun c ↦ by
    rw [sq, mul_assoc, expSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← addChar_add hp, ← addChar_add hp]; congr 1; ring
  simp_rw [h2]; rw [Finset.sum_comm]
  trans ∑ u : rootsOfUnity m F,
      if Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1 then (p ^ q : ℂ) else 0
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [sum_addChar_mul hp hcard hq0 hlt]
    by_cases hE : Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1
    · simp only [hE, ↓reduceIte]
      have h20 : 2 - ((u : Fˣ) : F) ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [← hE, h0, Algebra.norm_zero])
      let v₀ : rootsOfUnity m F := ⟨Units.mk0 _ h20,
        (mem_rootsOfUnity_iff_norm_eq_one hp hcard _).mpr hE⟩
      rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ by
        simp only [ite_eq_right_iff]; intro hv
        have hv0 : ((v₀ : Fˣ) : F) = 2 - ((u : Fˣ) : F) := rfl
        exact absurd (Subtype.ext (Units.ext (by rw [hv0]; linear_combination hv))) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [v₀]
    · simp only [hE, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ ↦ by
        simp only [ite_eq_right_iff]; intro hv
        have hveq : 2 - ((u : Fˣ) : F) = ((v : Fˣ) : F) := by linear_combination -hv
        exact absurd (hveq ▸ (mem_rootsOfUnity_iff_norm_eq_one hp hcard _).mp v.prop) hE
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem expSum_pair_count {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) F] [Fintype (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)]
    (hp : p.Prime) (hcard : Nat.card F = p ^ q) (hq0 : 0 < q) (hlt : q < p)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    (p ^ q : ℂ) * (Nat.card {u : rootsOfUnity ((p ^ q - 1) / (p - 1)) F //
        Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1} : ℂ) =
      (((p ^ q - 1) / (p - 1) : ℕ) : ℂ) ^ 2 +
      ∑ r : (ZMod p)ˣ, expSum p q F (algebraMap (ZMod p) F (r : ZMod p)) ^ 2 *
        star (expSum p q F (algebraMap (ZMod p) F ((2 : ZMod p) * (r : ZMod p)))) := by
  classical
  let := Fintype.ofFinite F
  let m := (p ^ q - 1) / (p - 1)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_div_sub_one hp hq0).ne'
  have hcount : ∑ c : F, expSum p q F c ^ 2 * star (expSum p q F (2 * c)) =
      (m : ℂ) * ((p ^ q : ℂ) * (Nat.card {u : rootsOfUnity m F //
        Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1} : ℂ)) := by
    have hsq : ∀ c : F, expSum p q F c ^ 2 * star (expSum p q F (2 * c)) =
        ∑ w : rootsOfUnity m F, expSum p q F c ^ 2 * addChar F p (-(2 * c * ((w : Fˣ) : F))) :=
      fun c ↦ by
        rw [show expSum p q F (2 * c) = ∑ w : rootsOfUnity m F,
          addChar F p (2 * c * ((w : Fˣ) : F)) from rfl, star_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [addChar_star hp]
    simp_rw [hsq]; rw [Finset.sum_comm]
    trans ∑ _w : rootsOfUnity m F, ∑ c : F, expSum p q F c ^ 2 * addChar F p (-(2 * c))
    · refine Finset.sum_congr rfl fun w _ ↦
        Fintype.sum_equiv (Equiv.mulRight₀ ((w : Fˣ) : F) (w : Fˣ).ne_zero) _ _ fun c ↦ by
          change expSum p q F c ^ 2 * addChar F p (-(2 * c * ((w : Fˣ) : F))) =
            expSum p q F (c * ((w : Fˣ) : F)) ^ 2 * addChar F p (-(2 * (c * ((w : Fˣ) : F))))
          rw [expSum_mul c w, mul_assoc]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        natCard_rootsOfUnity_norm hp hcard, expSum_sq_sum hp hcard hq0 hlt]
  have h0 : expSum p q F 0 ^ 2 * star (expSum p q F (2 * 0)) = (m : ℂ) ^ 3 := by
    simp only [mul_zero, expSum_zero hp hcard, star_natCast]; dsimp only [m]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), h0,
    sum_nonzero_split hp hcard hcop _ (fun c u ↦ by rw [expSum_mul, ← mul_assoc, expSum_mul]),
    nsmul_eq_mul] at hcount
  apply mul_left_cancel₀ hm0
  have hfin : (m : ℂ) * ((p ^ q : ℂ) * (Nat.card {u : rootsOfUnity m F //
      Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1} : ℂ)) = (m : ℂ) * ((m : ℂ) ^ 2 +
      ∑ r : (ZMod p)ˣ, expSum p q F (algebraMap (ZMod p) F (r : ZMod p)) ^ 2 *
        star (expSum p q F (2 * algebraMap (ZMod p) F (r : ZMod p)))) := by
    linear_combination hcount.symm
  convert hfin using 3
  refine Finset.sum_congr (congrArg _ (Subsingleton.elim _ _)) fun r _ ↦ ?_
  rw [map_mul, map_ofNat]

private theorem ge_five_ineq {p q : ℕ} (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) :
    (p ^ q) ^ 3 < (((p ^ q - 1) / (p - 1)) ^ 2 - p ^ q) ^ 2 := by
  have hmge : p ^ (q - 1) ≤ (p ^ q - 1) / (p - 1) := by
    rw [← Nat.geomSum_eq (by omega) q]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have h1 : p ^ q * p ^ (q - 2) = (p ^ (q - 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
  have h2 : p ^ q * p ^ (q - 2) ≤ ((p ^ q - 1) / (p - 1)) ^ 2 := h1 ▸ Nat.pow_le_pow_left hmge 2
  have h3 : 5 ≤ p ^ (q - 4) := hp5.trans (Nat.le_self_pow (by omega) p)
  have h4 : 5 ^ 3 ≤ p ^ (q - 2) :=
    (Nat.pow_le_pow_left hp5 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : p ^ (q - 2) * p ^ (q - 2) = p ^ q * p ^ (q - 4) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h6 : p ^ q * (p ^ (q - 2) - 1) ≤ ((p ^ q - 1) / (p - 1)) ^ 2 - p ^ q := by
    rw [Nat.mul_sub, mul_one]; exact Nat.sub_le_sub_right h2 _
  set a := p ^ (q - 2) - 1
  have ha : a + 1 = p ^ (q - 2) := by omega
  have h7 : p ^ q < a ^ 2 := by nlinarith
  have h8 : (p ^ q) ^ 3 < (p ^ q * a) ^ 2 := by
    calc (p ^ q) ^ 3 = (p ^ q) ^ 2 * p ^ q := by ring
      _ < (p ^ q) ^ 2 * a ^ 2 := Nat.mul_lt_mul_of_pos_left h7 (pow_pos (pow_pos (by omega) q) 2)
      _ = (p ^ q * a) ^ 2 := by ring
  exact h8.trans_le (Nat.pow_le_pow_left h6 2)

private theorem sum_sq_mul_shift_le {G : Type*} [Group G] [Fintype G]
    (S : G → ℝ) (u : G) {B : ℝ} (hB : ∑ r : G, S r ^ 2 ≤ B) :
    (∑ r : G, S r ^ 2 * S (u * r)) ^ 2 ≤ B ^ 3 := by
  set T := ∑ r : G, S r ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4le : ∑ r : G, (S r ^ 2) ^ 2 ≤ T ^ 2 := by
    calc ∑ r : G, (S r ^ 2) ^ 2 = ∑ r : G, S r ^ 2 * S r ^ 2 := by simp_rw [sq]
      _ ≤ ∑ r : G, S r ^ 2 * T := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)) (sq_nonneg _)
      _ = T ^ 2 := by rw [← Finset.sum_mul, sq]
  have h2eq : ∑ r : G, S (u * r) ^ 2 = T :=
    Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun _ ↦ rfl
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ S r ^ 2) (fun r ↦ S (u * r))).trans
    (by rw [h2eq]; exact (mul_le_mul_of_nonneg_right h4le hT0).trans (by
      rw [show T ^ 2 * T = T ^ 3 by ring]; exact pow_le_pow_left₀ hT0 hB 3))

private theorem exists_norm_one_pair_ge_five {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hlt : q < p)
    (hcard : Nat.card F = p ^ q) (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    ∃ a : F, Algebra.norm (ZMod p) a = 1 ∧ Algebra.norm (ZMod p) (2 - a) = 1 ∧ a ≠ 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩; let := Fintype.ofFinite F
  let := Fintype.ofFinite (rootsOfUnity ((p ^ q - 1) / (p - 1)) F)
  let m := (p ^ q - 1) / (p - 1)
  by_contra hnone; push Not at hnone
  have hE1 : Nat.card {u : rootsOfUnity m F //
      Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, show (Finset.univ.filter
        fun u : rootsOfUnity m F ↦ Algebra.norm (ZMod p) (2 - ((u : Fˣ) : F)) = 1) = {1} by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h2 ↦ Subtype.ext (Units.ext (hnone _
        ((mem_rootsOfUnity_iff_norm_eq_one hp hcard _).mp u.prop) h2)),
        fun h ↦ by rw [h]; simp [show (2 : F) - 1 = 1 by ring]⟩]; simp
  have hcnt := expSum_pair_count hp hcard (by omega) hlt hcop
  have hpar := expSum_parseval hp hcard (by omega) hlt hcop
  let S : (ZMod p)ˣ → ℝ := fun r ↦ ‖expSum p q F (algebraMap (ZMod p) F (r : ZMod p))‖
  have h2u : IsUnit (2 : ZMod p) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have hR : |(m : ℝ) ^ 2 - (p ^ q : ℝ)| ≤ ∑ r : (ZMod p)ˣ, S r ^ 2 * S (h2u.unit * r) := by
    rw [hE1, Nat.cast_one, mul_one] at hcnt
    have hdiff : ∑ r : (ZMod p)ˣ, expSum p q F (algebraMap (ZMod p) F (r : ZMod p)) ^ 2 *
        star (expSum p q F (algebraMap (ZMod p) F ((2 : ZMod p) * (r : ZMod p)))) =
        (((p ^ q : ℝ) - (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (((p ^ q : ℝ) - (m : ℝ) ^ 2 : ℝ) : ℂ) = (p ^ q : ℂ) - (m : ℂ) ^ 2 by push_cast; rfl]
      linear_combination -hcnt
    have := norm_sum_le (s := Finset.univ) (f := fun r : (ZMod p)ˣ ↦
      expSum p q F (algebraMap (ZMod p) F (r : ZMod p)) ^ 2 *
        star (expSum p q F (algebraMap (ZMod p) F ((2 : ZMod p) * (r : ZMod p)))))
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at this
    exact this.trans (Finset.sum_le_sum fun r _ ↦ by
      simp only [S, norm_mul, norm_pow, norm_star, Units.val_mul, IsUnit.unit_spec]; rfl)
  have hCS : |(m : ℝ) ^ 2 - (p ^ q : ℝ)| ^ 2 ≤ (p ^ q : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hR 2).trans
      (sum_sq_mul_shift_le S h2u.unit (by linarith [hpar, Nat.cast_nonneg (α := ℝ) m]))
  have hle : p ^ q ≤ m ^ 2 := (Nat.pow_le_pow_right hp.pos (by omega : q ≤ 2 * (q - 1))).trans <| by
    rw [mul_comm, pow_mul]; refine Nat.pow_le_pow_left ?_ 2
    change p ^ (q - 1) ≤ (p ^ q - 1) / (p - 1); rw [← Nat.geomSum_eq hp.two_le q]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hbigR : (p ^ q : ℝ) ^ 3 < |(m : ℝ) ^ 2 - (p ^ q : ℝ)| ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]; exact_mod_cast ge_five_ineq hp5 hq5
  linarith

/-- **Lemma C.2** (Bender-Glauberman, Appendix C): for primes `q < p` with
`gcd((p ^ q - 1) / (p - 1), p - 1) = 1`, there exists `a ∈ F` with `a ≠ 1` and
`N(a) = N(2 - a) = 1`. -/
theorem appendixC_exists_norm_one_pair {F : Type*} [Field F] [Finite F] {p q : ℕ}
    [Algebra (ZMod p) F] (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card F = p ^ q)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) (hlt : q < p) :
    ∃ a : F, Algebra.norm (ZMod p) a = 1 ∧ Algebra.norm (ZMod p) (2 - a) = 1 ∧ a ≠ 1 := by
  obtain ⟨hp5, hq3, _, hqod⟩ := appendixC_prime_bounds_of_lt hp hq hcop hlt
  by_cases hqeq : q = 3
  · subst hqeq; exact exists_norm_one_pair_cubic hp hcard
  · exact exists_norm_one_pair_ge_five hp hp5 (by rcases hqod with ⟨k, rfl⟩; omega) hlt hcard hcop


/-! ### Concrete field-side checks -/

/-- Check at `p = 3, q = 2, F = GF(9)`: the norm kernel has order `4`, and coprimality fails. -/
example : Nat.card (rootsOfUnity ((3 ^ 2 - 1) / (3 - 1)) (GaloisField 3 2)) = 4 ∧
    ¬ Nat.Coprime ((3 ^ 2 - 1) / (3 - 1)) (3 - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  have h := natCard_rootsOfUnity_norm (F := GaloisField 3 2) (p := 3) (q := 2) (by decide)
    (GaloisField.card 3 2 (by omega))
  simpa using h


/-- Check at `p = 3, q = 5`: `y = 1` cannot normalize `U` because `U` acts freely on `P \ {1}`. -/
example {G : Type*} [Group G] {P U : Subgroup G}
    (Pe : Multiplicative (GaloisField 3 5) ≃* P)
    (Ue : rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5) ≃* U)
    (hPU : P ⊓ U = ⊥)
    (hact : ∀ (z : GaloisField 3 5) (w : rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : (GaloisField 3 5)ˣ) : GaloisField 3 5))) : G))
    (h1 : (Pe (Multiplicative.ofAdd (1 : GaloisField 3 5)) : G) ∈ Subgroup.normalizer (U : Set G)) :
    False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)) = 121 := by
    simpa using natCard_rootsOfUnity_norm (F := GaloisField 3 5) (p := 3) (q := 5) (by decide)
      (GaloisField.card 3 5 (by omega))
  have : Nontrivial (rootsOfUnity ((3 ^ 5 - 1) / (3 - 1)) (GaloisField 3 5)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact appendixC_not_mem_normalizer_U Pe Ue hPU hact h1


end
end

end TauCeti.GroupTheory.OddOrder
