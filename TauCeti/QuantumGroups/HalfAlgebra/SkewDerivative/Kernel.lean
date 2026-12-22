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
* `linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator`,
  `halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top`: the factorization `ker Rᵢ ⊗ R[θᵢ] ≃ f`.
* `linearDisjoint_adjoin_halfGenerator_halfRemoveKer`,
  `adjoin_halfGenerator_mul_halfRemoveKer_eq_top`: the factorization `R[θᵢ] ⊗ ker Lᵢ ≃ f`.
* `eq_halfRemoveRightKer`: a subalgebra `A ≤ ker Rᵢ` as above is all of `ker Rᵢ`, with no
  hypothesis on the norms.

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

/-- Diagonal scalings preserve the kernel of `Lᵢ`. -/
theorem halfScale_mem_halfRemoveKer (c : I → R) {x : Half χ hχ} (hx : x ∈ halfRemoveKer χ hχ i) :
    halfScale χ hχ c x ∈ halfRemoveKer χ hχ i := by
  rw [mem_halfRemoveKer] at hx ⊢
  rw [halfRemove_halfScale, hx, map_zero, smul_zero]

/-- Diagonal scalings preserve the kernel of `Rᵢ`. -/
theorem halfScale_mem_halfRemoveRightKer (c : I → R) {x : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) :
    halfScale χ hχ c x ∈ halfRemoveRightKer χ hχ i := by
  rw [mem_halfRemoveRightKer] at hx ⊢
  rw [halfRemoveRight_halfScale, hx, map_zero, smul_zero]

private theorem halfScale_inv_halfScale {c : I → R} (hc : ∀ j, IsUnit (c j)) (x : Half χ hχ) :
    halfScale χ hχ (fun j => Ring.inverse (c j)) (halfScale χ hχ c x) = x := by
  have h : (fun j => Ring.inverse (c j)) * c = 1 :=
    funext fun j => Ring.inverse_mul_cancel _ (hc j)
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale, h, halfScale_one, AlgHom.id_apply]

/-- A diagonal scaling by units reflects the kernel of `Lᵢ`. -/
theorem halfScale_mem_halfRemoveKer_iff {c : I → R} (hc : ∀ j, IsUnit (c j)) {x : Half χ hχ} :
    halfScale χ hχ c x ∈ halfRemoveKer χ hχ i ↔ x ∈ halfRemoveKer χ hχ i :=
  ⟨fun hx => halfScale_inv_halfScale hc x ▸ halfScale_mem_halfRemoveKer _ hx,
    halfScale_mem_halfRemoveKer c⟩

/-- A diagonal scaling by units reflects the kernel of `Rᵢ`. -/
theorem halfScale_mem_halfRemoveRightKer_iff {c : I → R} (hc : ∀ j, IsUnit (c j))
    {x : Half χ hχ} :
    halfScale χ hχ c x ∈ halfRemoveRightKer χ hχ i ↔ x ∈ halfRemoveRightKer χ hχ i :=
  ⟨fun hx => halfScale_inv_halfScale hc x ▸ halfScale_mem_halfRemoveRightKer _ hx,
    halfScale_mem_halfRemoveRightKer c⟩

/-- The kernel of `Rᵢ` is stable under the skew commutator with `θᵢ`. -/
theorem halfGenerator_mul_sub_mem_halfRemoveRightKer {x : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) :
    θ i * x - halfScale χ hχ (χ i) x * θ i ∈ halfRemoveRightKer χ hχ i := by
  have hs := halfScale_mem_halfRemoveRightKer (χ i) hx
  rw [mem_halfRemoveRightKer] at hx hs ⊢
  simp [halfRemoveRight_mul, hx, hs]

/-- The kernel of `Lᵢ` is stable under the mirrored skew commutator with `θᵢ`. -/
theorem mul_halfGenerator_sub_mem_halfRemoveKer {x : Half χ hχ} (hx : x ∈ halfRemoveKer χ hχ i) :
    x * θ i - θ i * halfScale χ hχ (χ i) x ∈ halfRemoveKer χ hχ i := by
  have hs := halfScale_mem_halfRemoveKer (χ i) hx
  rw [mem_halfRemoveKer] at hx hs ⊢
  simp [SigmaDerivation.leibniz, hx, hs]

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
theorem halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top :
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
/-- `R[θᵢ] · ker Lᵢ` is the whole half algebra. -/
theorem adjoin_halfGenerator_mul_halfRemoveKer_eq_top :
    Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) *
      Subalgebra.toSubmodule (halfRemoveKer χ hχ i) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : halfReverse χ hχ x ∈ Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) *
      Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) := by
    rw [halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top]; trivial
  rw [← halfReverse_halfReverse χ hχ x]
  generalize halfReverse χ hχ x = y at hx ⊢
  induction hx using Submodule.mul_induction_on' with
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul_mem a ha p hp =>
    rw [halfReverse_mul]
    exact Submodule.mul_mem_mul (halfReverse_mem_adjoin_halfGenerator_iff.2 hp)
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
`halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top`, so multiplication is an isomorphism
`ker Rᵢ ⊗ R[θᵢ] ≃ f`. -/
theorem linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator
    (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i)).LinearDisjoint
      (Subalgebra.toSubmodule (Algebra.adjoin R {θ i})) := by
  have ht : Transcendental R (θ i) := transcendental_iff_injective.2
    (aeval_halfGenerator_injective χ hχ i fun n => (h n).isRegular.left)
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

/-- The reversal of a submodule, as a submodule of the opposite algebra. -/
private theorem equivOpposite_symm_op_eq_map {S T : Submodule R (Half χ hχ)}
    (h : ∀ x, halfReverse χ hχ x ∈ T ↔ x ∈ S) :
    Submodule.equivOpposite.symm (MulOpposite.op S) =
      T.map (halfReverseOpHom χ hχ : Half χ hχ →ₗ[R] (Half χ hχ)ᵐᵒᵖ) := by
  ext x
  refine ⟨fun hx => ⟨halfReverse χ hχ x.unop, (h _).2 hx, by simp⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (h _).1 (by simpa using hy)

/-- **Factorization of the half algebra at a simple generator, left form.** When the powers of
`θᵢ` have unit norm, `R[θᵢ]` and `ker Lᵢ` are linearly disjoint. Their product is everything by
`adjoin_halfGenerator_mul_halfRemoveKer_eq_top`, so multiplication is an isomorphism
`R[θᵢ] ⊗ ker Lᵢ ≃ f`. -/
theorem linearDisjoint_adjoin_halfGenerator_halfRemoveKer
    (h : ∀ n : ℕ, IsUnit (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (Subalgebra.toSubmodule (Algebra.adjoin R {θ i})).LinearDisjoint
      (Subalgebra.toSubmodule (halfRemoveKer χ hχ i)) := by
  have hinj : Function.Injective (halfReverseOpHom χ hχ) := fun x y hxy => by simpa using hxy
  have hd := (linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator (hχ := hχ) h).map _ hinj
  have hker := equivOpposite_symm_op_eq_map
    (S := Subalgebra.toSubmodule (halfRemoveKer χ hχ i))
    (T := Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
    fun _ => halfReverse_mem_halfRemoveRightKer
  have hadj := equivOpposite_symm_op_eq_map
    (S := Subalgebra.toSubmodule (Algebra.adjoin R {θ i}))
    (T := Subalgebra.toSubmodule (Algebra.adjoin R {θ i}))
    fun _ => halfReverse_mem_adjoin_halfGenerator_iff
  rwa [Submodule.linearDisjoint_op, hker, hadj]

/-- If `A · R[θᵢ]` is the whole half algebra, then every element is in `A + f θᵢ`. -/
private theorem exists_add_mul_halfGenerator_eq {A : Subalgebra R (Half χ hχ)}
    (hA : Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) = ⊤)
    (x : Half χ hχ) : ∃ a ∈ A, ∃ z, a + z * θ i = x := by
  have hx : x ∈ Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) :=
    hA ▸ Submodule.mem_top
  induction hx using Submodule.mul_induction_on' with
  | add x _ y _ hx hy =>
    obtain ⟨⟨a, ha, z, rfl⟩, b, hb, w, rfl⟩ := hx, hy
    exact ⟨a + b, A.add_mem ha hb, z + w, by rw [add_mul]; abel⟩
  | mem_mul_mem a ha p hp =>
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hp
    obtain ⟨f, rfl⟩ := hp
    refine ⟨f.coeff 0 • a, A.smul_mem ha _, a * aeval (θ i) f.divX, ?_⟩
    conv_rhs => rw [← f.divX_mul_X_add]
    simp [mul_add, mul_assoc, Algebra.commutes, Algebra.smul_def, add_comm]

/-- The kernel of `Rᵢ` meets `f θᵢ` only in `0`: the two are orthogonal for Lusztig's form, and
together they span. -/
theorem mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer {z : Half χ hχ}
    (hz : z * θ i ∈ halfRemoveRightKer χ hχ i) : z * θ i = 0 := by
  refine (halfPairing_nondegenerate χ hχ).1 _ fun w => ?_
  obtain ⟨a, ha, y, rfl⟩ := exists_add_mul_halfGenerator_eq
    (halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i) w
  rw [mem_halfRemoveRightKer] at hz ha
  rw [map_add, halfPairing_mul_generator_left, ha, map_zero, zero_add,
    ← (isSymm_halfPairing χ hχ).eq, halfPairing_mul_generator_left, hz, map_zero]

/-- A subalgebra of `ker Rᵢ` which contains the generators other than `θᵢ` and is stable under the
skew commutator with `θᵢ` is all of `ker Rᵢ`. -/
theorem eq_halfRemoveRightKer {A : Subalgebra R (Half χ hχ)} (hle : A ≤ halfRemoveRightKer χ hχ i)
    (hA : ∀ j, j ≠ i → θ j ∈ A) (hθ : ∀ x ∈ A, ∃ y ∈ A, θ i * x - y * θ i ∈ A) :
    A = halfRemoveRightKer χ hχ i := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨a, ha, z, rfl⟩ := exists_add_mul_halfGenerator_eq
    (toSubmodule_mul_adjoin_halfGenerator_eq_top A hA hθ) x
  have hz := mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer
    ((add_mem_cancel_left (hle ha)).1 hx)
  rwa [hz, add_zero]

end CommRing

end TauCeti
