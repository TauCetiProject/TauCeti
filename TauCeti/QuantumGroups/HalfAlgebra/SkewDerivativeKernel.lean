/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearDisjoint
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# Kernels of the skew derivatives of the half algebra

Let `Rᵢ` and `Lᵢ` be the right and left skew derivatives of Lusztig's half algebra `f` at a
generator `θᵢ`. Their kernels are subalgebras. This file shows that the powers of `θᵢ` form a basis
of `f` as a left module over `ker Rᵢ`, and as a right module over `ker Lᵢ`, when their norms in
Lusztig's form are units.

## Main definitions and results

* `halfRemoveRightKer`, `halfRemoveKer`: the kernels of `Rᵢ` and `Lᵢ` as subalgebras.
* `toSubmodule_mul_adjoin_halfGenerator_eq_top`: `A · R[θᵢ] = f` for a subalgebra `A` containing the
  other generators and stable under the skew commutator with `θᵢ`.
* `linearDisjoint_halfRemoveRightKer`, `halfRemoveRightKer_mul_adjoin_halfGenerator`: the
  factorization `ker Rᵢ ⊗ R[θᵢ] ≃ f`, and its mirror images `linearDisjoint_halfRemoveKer`,
  `adjoin_halfGenerator_mul_halfRemoveKer`.
* `eq_halfRemoveRightKer`: a subalgebra `A ≤ ker Rᵢ` as above is all of `ker Rᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 38.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Polynomial

section CommRing

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
  (hχ : ∀ i j, χ i j = χ j i)

local notation "θ" => halfGenerator χ hχ

/-- The kernel of the right skew derivative `Rᵢ`, a subalgebra of the half algebra. -/
def halfRemoveRightKer (i : I) : Subalgebra R (Half χ hχ) where
  carrier := {x | halfRemoveRight χ hχ i x = 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [halfRemoveRight_mul, hx, hy, mul_zero, zero_mul, add_zero]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- The kernel of the left skew derivative `Lᵢ`, a subalgebra of the half algebra. -/
def halfRemoveKer (i : I) : Subalgebra R (Half χ hχ) where
  carrier := {x | halfRemove χ hχ i x = 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [SigmaDerivation.leibniz, hx, hy, mul_zero, zero_mul, add_zero]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]

variable {χ hχ} {i : I}

@[simp]
theorem mem_halfRemoveRightKer {x : Half χ hχ} :
    x ∈ halfRemoveRightKer χ hχ i ↔ halfRemoveRight χ hχ i x = 0 := Iff.rfl

@[simp]
theorem mem_halfRemoveKer {x : Half χ hχ} :
    x ∈ halfRemoveKer χ hχ i ↔ halfRemove χ hχ i x = 0 := Iff.rfl

/-- The reversal exchanges the kernels of the two skew derivatives. -/
theorem halfReverse_mem_halfRemoveKer {x : Half χ hχ} :
    halfReverse χ hχ x ∈ halfRemoveKer χ hχ i ↔ x ∈ halfRemoveRightKer χ hχ i := by
  simp

/-- The reversal exchanges the kernels of the two skew derivatives. -/
theorem halfReverse_mem_halfRemoveRightKer {x : Half χ hχ} :
    halfReverse χ hχ x ∈ halfRemoveRightKer χ hχ i ↔ x ∈ halfRemoveKer χ hχ i := by
  simp

/-- Diagonal scalings preserve the kernel of `Rᵢ`. -/
theorem halfScale_mem_halfRemoveRightKer (c : I → R) {x : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) :
    halfScale χ hχ c x ∈ halfRemoveRightKer χ hχ i := by
  rw [mem_halfRemoveRightKer] at hx ⊢
  rw [halfRemoveRight_halfScale, hx, map_zero, smul_zero]

/-- The kernel of `Rᵢ` is stable under the skew commutator with `θᵢ`. -/
theorem halfGenerator_mul_sub_mem_halfRemoveRightKer {x : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) :
    θ i * x - halfScale χ hχ (χ i) x * θ i ∈ halfRemoveRightKer χ hχ i := by
  have hs := halfScale_mem_halfRemoveRightKer (χ i) hx
  rw [mem_halfRemoveRightKer] at hx hs ⊢
  simp [halfRemoveRight_mul, hx, hs]

/-- If a subalgebra `A` contains the generators other than `θᵢ`, and for every `x ∈ A` there is
`y ∈ A` with `θᵢ x - y θᵢ ∈ A`, then `A · R[θᵢ]` is the whole half algebra. -/
theorem toSubmodule_mul_adjoin_halfGenerator_eq_top (A : Subalgebra R (Half χ hχ))
    (hA : ∀ j, j ≠ i → θ j ∈ A) (hθ : ∀ x ∈ A, ∃ y ∈ A, θ i * x - y * θ i ∈ A) :
    Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) = ⊤ := by
  set M := Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) with hM
  have hgen : ∀ j, ∀ m ∈ M, θ j * m ∈ M := by
    intro j m hm
    induction hm using Submodule.mul_induction_on' with
    | add x _ y _ hx hy => rw [mul_add]; exact add_mem hx hy
    | mem_mul_mem a ha p hp =>
      rcases eq_or_ne j i with rfl | hj
      · obtain ⟨y, hy, h⟩ := hθ a ha
        have : θ j * (a * p) = (θ j * a - y * θ j) * p + y * (θ j * p) := by
          simp only [sub_mul, mul_assoc]; abel
        rw [this]
        exact add_mem (Submodule.mul_mem_mul h hp) (Submodule.mul_mem_mul hy
          (Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton R _) hp))
      · rw [← mul_assoc]
        exact Submodule.mul_mem_mul (A.mul_mem (hA j hj) ha) hp
  have hall : ∀ x : Half χ hχ, ∀ m ∈ M, x * m ∈ M := by
    intro x
    have hx : x ∈ Algebra.adjoin R (Set.range θ) := by
      rw [adjoin_range_halfGenerator]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hgen j
    | algebraMap c =>
      intro m hm; rw [← Algebra.smul_def]; exact M.smul_mem c hm
    | add x y _ _ hx hy => intro m hm; rw [add_mul]; exact add_mem (hx m hm) (hy m hm)
    | mul x y _ _ hx hy => intro m hm; rw [mul_assoc]; exact hx _ (hy m hm)
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : (1 : Half χ hχ) ∈ M := by
    simpa using Submodule.mul_mem_mul (M := Subalgebra.toSubmodule A)
      (N := Subalgebra.toSubmodule (Algebra.adjoin R {θ i})) A.one_mem (Subalgebra.one_mem _)
  simpa using hall x 1 h1

variable (χ hχ i) in
/-- `ker Rᵢ · R[θᵢ]` is the whole half algebra. -/
theorem halfRemoveRightKer_mul_adjoin_halfGenerator :
    Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) *
      Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) = ⊤ :=
  toSubmodule_mul_adjoin_halfGenerator_eq_top _ (fun j hj => by simp [hj.symm]) fun _ hx =>
    ⟨_, halfScale_mem_halfRemoveRightKer (χ i) hx, halfGenerator_mul_sub_mem_halfRemoveRightKer hx⟩

/-- Every element of `A · R[θᵢ]` is a polynomial in `θᵢ` with left coefficients in `A`. -/
theorem exists_sum_mul_halfGenerator_pow_eq (A : Subalgebra R (Half χ hχ)) {x : Half χ hχ}
    (hx : x ∈ Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i})) :
    ∃ a : ℕ →₀ A, a.sum (fun n b => (b : Half χ hχ) * θ i ^ n) = x := by
  have hadd : ∀ x y : Half χ hχ,
      (∃ a : ℕ →₀ A, a.sum (fun n b => (b : Half χ hχ) * θ i ^ n) = x) →
      (∃ a : ℕ →₀ A, a.sum (fun n b => (b : Half χ hχ) * θ i ^ n) = y) →
      ∃ a : ℕ →₀ A, a.sum (fun n b => (b : Half χ hχ) * θ i ^ n) = x + y := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Finsupp.sum_add_index' (by simp) (by simp [add_mul])⟩
  induction hx using Submodule.mul_induction_on' with
  | add x _ y _ hx hy => exact hadd x y hx hy
  | mem_mul_mem a ha p hp =>
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hp
    obtain ⟨f, rfl⟩ := hp
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, mul_add]; exact hadd _ _ hf hg
    | monomial n c =>
      refine ⟨Finsupp.single n (c • ⟨a, ha⟩), ?_⟩
      rw [Finsupp.sum_single_index (by simp), aeval_monomial, ← Algebra.smul_def]
      simp

/-- `Rᵢ(x θᵢⁿ⁺¹) = (1 + χᵢᵢ + ⋯ + χᵢᵢⁿ) x θᵢⁿ` for `x ∈ ker Rᵢ`. -/
theorem halfRemoveRight_mul_halfGenerator_pow_succ {x : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) (n : ℕ) :
    halfRemoveRight χ hχ i (x * θ i ^ (n + 1)) =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • (x * θ i ^ n) := by
  rw [mem_halfRemoveRightKer] at hx
  induction n with
  | zero => simp [halfRemoveRight_mul, hx]
  | succ n ih =>
    have hs : ∑ m ∈ Finset.range (n + 1 + 1), χ i i ^ m =
        1 + χ i i * ∑ m ∈ Finset.range (n + 1), χ i i ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
      simp only [pow_succ']
    rw [pow_succ, ← mul_assoc, halfRemoveRight_mul, ih, hs]
    simp only [halfRemoveRight_generator, ↓reduceIte, mul_one, halfScale_generator,
      smul_mul_assoc, mul_smul_comm, smul_smul, add_smul, one_smul, mul_assoc,
      ← pow_succ]

variable (χ hχ i) in
/-- The reversal fixes polynomials in `θᵢ`. -/
@[simp]
theorem halfReverse_aeval_halfGenerator (f : R[X]) :
    halfReverse χ hχ (aeval (θ i) f) = aeval (θ i) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c => simp [aeval_monomial, ← Algebra.smul_def]

/-- The reversal preserves `R[θᵢ]`. -/
theorem halfReverse_mem_adjoin_halfGenerator {x : Half χ hχ}
    (hx : x ∈ Algebra.adjoin R {θ i}) : halfReverse χ hχ x ∈ Algebra.adjoin R {θ i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f, (halfReverse_aeval_halfGenerator χ hχ i f).symm⟩

variable (χ hχ i) in
/-- `R[θᵢ] · ker Lᵢ` is the whole half algebra. -/
theorem adjoin_halfGenerator_mul_halfRemoveKer :
    Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) *
      Subalgebra.toSubmodule (halfRemoveKer χ hχ i) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : halfReverse χ hχ x ∈ Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) *
      Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) := by
    rw [halfRemoveRightKer_mul_adjoin_halfGenerator]; trivial
  rw [← halfReverse_halfReverse χ hχ x]
  generalize halfReverse χ hχ x = y at hx ⊢
  induction hx using Submodule.mul_induction_on' with
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul_mem a ha p hp =>
    rw [halfReverse_mul]
    exact Submodule.mul_mem_mul (halfReverse_mem_adjoin_halfGenerator hp)
      (halfReverse_mem_halfRemoveKer.2 ha)

/-- The powers of `θᵢ` are left linearly independent over `ker Rᵢ`, when their norms in Lusztig's
form are units. -/
theorem eq_zero_of_sum_mul_halfGenerator_pow_eq_zero
    (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n))) {N : ℕ} {a : ℕ → Half χ hχ}
    (ha : ∀ n, a n ∈ halfRemoveRightKer χ hχ i)
    (hsum : ∑ n ∈ Finset.range N, a n * θ i ^ n = 0) {n : ℕ} (hn : n < N) : a n = 0 := by
  have hc : ∀ n : ℕ, IsUnit (∑ m ∈ Finset.range (n + 1), χ i i ^ m) := fun n => by
    have hn := h (n + 1)
    rw [freePairing_ι_pow_ι_pow, Finset.prod_range_succ] at hn
    exact isUnit_of_mul_isUnit_right hn
  induction N generalizing a n with
  | zero => omega
  | succ N ih =>
    have hR := congrArg (halfRemoveRight χ hχ i) hsum
    rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, mul_one,
      mem_halfRemoveRightKer.1 (ha 0), add_zero, map_zero] at hR
    simp only [halfRemoveRight_mul_halfGenerator_pow_succ (ha _), ← smul_mul_assoc] at hR
    have hpos : ∀ m < N, a (m + 1) = 0 := fun m hm =>
      (hc m).smul_eq_zero.1
        (ih (fun k => Subalgebra.smul_mem _ (ha (k + 1)) _) hR hm)
    rcases n with _ | n
    · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun m hm => by
        rw [hpos m (Finset.mem_range.1 hm), zero_mul]] at hsum
      simpa using hsum
    · exact hpos n (by omega)

/-- **Factorization of the half algebra at a simple generator, right form.** When the powers of
`θᵢ` have unit norm, `ker Rᵢ` and `R[θᵢ]` are linearly disjoint. Their product is everything by
`halfRemoveRightKer_mul_adjoin_halfGenerator`, so multiplication is an isomorphism
`ker Rᵢ ⊗ R[θᵢ] ≃ f`. -/
theorem linearDisjoint_halfRemoveRightKer
    (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i)).LinearDisjoint
      (Subalgebra.toSubmodule (Algebra.adjoin R {θ i})) := by
  have ht : Transcendental R (θ i) := transcendental_iff_injective.2 fun p r hpr => by
    ext n
    apply (h n).mul_left_cancel
    simpa only [halfPairing_generator_pow_aeval] using
      congrArg (halfPairing χ hχ (θ i ^ n)) hpr
  let b := (basisMonomials R).map (algEquivOfTranscendental R (θ i) ht).toLinearEquiv
  have hb : ∀ n, ((b n : Algebra.adjoin R {θ i}) : Half χ hχ) = θ i ^ n := by
    intro n; simp [b]
  refine Submodule.LinearDisjoint.of_basis_right' _ _ b ?_
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext n
  by_cases hn : n ∈ a.support
  · refine eq_zero_of_sum_mul_halfGenerator_pow_eq_zero h (N := a.support.sup id + 1)
      (a := fun n => (a n : Half χ hχ)) (fun n => (a n).property) ?_
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    rw [← ha, Submodule.mulRightMap_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_range_sup_succ _) _ (by simp)]
    exact Finset.sum_congr rfl fun n _ => by rw [← hb n]
  · simp [Finsupp.notMem_support_iff.1 hn]

/-- **Factorization of the half algebra at a simple generator, left form.** When the powers of
`θᵢ` have unit norm, `R[θᵢ]` and `ker Lᵢ` are linearly disjoint. Their product is everything by
`adjoin_halfGenerator_mul_halfRemoveKer`, so multiplication is an isomorphism
`R[θᵢ] ⊗ ker Lᵢ ≃ f`. -/
theorem linearDisjoint_halfRemoveKer
    (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (Subalgebra.toSubmodule (Algebra.adjoin R {θ i})).LinearDisjoint
      (Subalgebra.toSubmodule (halfRemoveKer χ hχ i)) := by
  have hinj : Function.Injective (halfReverseOpHom χ hχ) := fun x y hxy => by simpa using hxy
  have hd := (linearDisjoint_halfRemoveRightKer (hχ := hχ) h).map _ hinj
  rw [Submodule.linearDisjoint_op]
  convert hd using 1
  · ext x
    constructor
    · intro hx
      exact ⟨halfReverse χ hχ x.unop, halfReverse_mem_halfRemoveRightKer.2 hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      rw [LinearMap.coe_ofClass, halfReverseOpHom_apply]
      exact halfReverse_mem_halfRemoveKer.2 hy
  · ext x
    constructor
    · intro hx
      exact ⟨halfReverse χ hχ x.unop, halfReverse_mem_adjoin_halfGenerator hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      rw [LinearMap.coe_ofClass, halfReverseOpHom_apply]
      exact halfReverse_mem_adjoin_halfGenerator hy

/-- A subalgebra of `ker Rᵢ` which contains the generators other than `θᵢ` and is stable under the
skew commutator with `θᵢ` is all of `ker Rᵢ`. -/
theorem eq_halfRemoveRightKer (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n)))
    {A : Subalgebra R (Half χ hχ)} (hle : A ≤ halfRemoveRightKer χ hχ i)
    (hA : ∀ j, j ≠ i → θ j ∈ A) (hθ : ∀ x ∈ A, ∃ y ∈ A, θ i * x - y * θ i ∈ A) :
    A = halfRemoveRightKer χ hχ i := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨a, ha⟩ := exists_sum_mul_halfGenerator_pow_eq (i := i) A (x := x)
    (by rw [toSubmodule_mul_adjoin_halfGenerator_eq_top A hA hθ]; trivial)
  have hsum : ∑ n ∈ Finset.range (a.support.sup id + 1),
      ((a n : Half χ hχ) - if n = 0 then x else 0) * θ i ^ n = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [← Finsupp.sum_of_support_subset a (Finset.subset_range_sup_succ _)
      (fun n b => (b : Half χ hχ) * θ i ^ n) (by simp), ha]
    simp
  have h0 := eq_zero_of_sum_mul_halfGenerator_pow_eq_zero h (fun n => sub_mem (hle (a n).property)
    (by split_ifs <;> [exact hx; exact zero_mem _])) hsum (Nat.succ_pos _)
  rw [ite_eq_left rfl, sub_eq_zero] at h0
  exact h0 ▸ (a 0).property

end CommRing

end TauCeti
