/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LinearDisjoint
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal

import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.RingTheory.Adjoin.Polynomial.Transcendental

/-!
# Kernels of the skew derivatives of the half algebra

Let `Rᵢ` and `Lᵢ` be the right and left skew derivatives of Lusztig's half algebra `f` at a
generator `θᵢ`. Their kernels are subalgebras. This file shows that the powers of `θᵢ` form a basis
of `f` as a left module over `ker Rᵢ`, and as a right module over `ker Lᵢ`, when their norms in
Lusztig's form are not zero divisors.

## Main definitions and results

* `halfRemoveRightKer`, `halfRemoveKer`: the kernels of `Rᵢ` and `Lᵢ` as subalgebras.
* `halfRemoveRightKerEquiv`: the reversal, as a linear equivalence `ker Rᵢ ≃ ker Lᵢ`.
* `halfAd_mem_halfRemoveRightKer`: `ker Rᵢ` is stable under the skew commutator
  `x ↦ θᵢ x - σᵢ(x) θᵢ` with `θᵢ` (`halfAd`).
* `decompose_mem_halfRemoveRightKer`, `decompose_mem_halfRemoveKer`: the two kernels are graded
  subspaces for the multidegree.
* `toSubmodule_mul_adjoin_halfGenerator_eq_top`: `A · R[θᵢ] = f` for a subalgebra `A` containing the
  other generators, if for every `x ∈ A` there is `y ∈ A` with `θᵢ x - y θᵢ ∈ A`.
* `linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator`,
  `halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top`: the factorization `ker Rᵢ ⊗ R[θᵢ] ≃ f`. The
  linear disjointness assumes that the norms of the powers of `θᵢ` are not zero divisors.
* `linearDisjoint_adjoin_halfGenerator_halfRemoveKer`,
  `adjoin_halfGenerator_mul_halfRemoveKer_eq_top`: the factorization `R[θᵢ] ⊗ ker Lᵢ ≃ f`, under
  the same assumption for the linear disjointness.
* `eq_halfRemoveRightKer`: a subalgebra `A ≤ ker Rᵢ` as above is all of `ker Rᵢ`, with no
  hypothesis on the norms.
* `isCompl_halfRemoveRightKer_range_mulRight`: `f` is the direct sum of `ker Rᵢ` and `f θᵢ`, with no
  hypothesis on the norms.
* `isCompl_halfRemoveKer_range_mulLeft`: `f` is the direct sum of `ker Lᵢ` and `θᵢ f`, with no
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
theorem halfReverse_mem_halfRemoveKer_iff {x : Half χ hχ} :
    halfReverse χ hχ x ∈ halfRemoveKer χ hχ i ↔ x ∈ halfRemoveRightKer χ hχ i := by
  simp

/-- The reversal exchanges the kernels of the two skew derivatives. -/
theorem halfReverse_mem_halfRemoveRightKer_iff {x : Half χ hχ} :
    halfReverse χ hχ x ∈ halfRemoveRightKer χ hχ i ↔ x ∈ halfRemoveKer χ hχ i := by
  simp

variable (χ hχ i) in
/-- The kernel of `Lᵢ` is the image of the kernel of `Rᵢ` under the reversal. -/
theorem map_halfReverse_toSubmodule_halfRemoveRightKer :
    (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i)).map (halfReverse χ hχ).toLinearMap =
      Subalgebra.toSubmodule (halfRemoveKer χ hχ i) := by
  ext x
  rw [Submodule.mem_map_equiv, halfReverse_symm, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_toSubmodule, halfReverse_mem_halfRemoveRightKer_iff]

variable (χ hχ i) in
/-- The kernel of `Rᵢ` is the image of the kernel of `Lᵢ` under the reversal. -/
theorem map_halfReverse_toSubmodule_halfRemoveKer :
    (Subalgebra.toSubmodule (halfRemoveKer χ hχ i)).map (halfReverse χ hχ).toLinearMap =
      Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) := by
  ext x
  rw [Submodule.mem_map_equiv, halfReverse_symm, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_toSubmodule, halfReverse_mem_halfRemoveKer_iff]

variable (χ hχ i) in
/-- The reversal, as a linear equivalence from the kernel of `Rᵢ` to the kernel of `Lᵢ`. -/
def halfRemoveRightKerEquiv : halfRemoveRightKer χ hχ i ≃ₗ[R] halfRemoveKer χ hχ i :=
  (halfReverse χ hχ).ofSubmodules (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
    (Subalgebra.toSubmodule (halfRemoveKer χ hχ i))
    (map_halfReverse_toSubmodule_halfRemoveRightKer χ hχ i)

@[simp]
theorem coe_halfRemoveRightKerEquiv (x : halfRemoveRightKer χ hχ i) :
    (halfRemoveRightKerEquiv χ hχ i x : Half χ hχ) = halfReverse χ hχ x := (rfl)

@[simp]
theorem coe_halfRemoveRightKerEquiv_symm (x : halfRemoveKer χ hχ i) :
    ((halfRemoveRightKerEquiv χ hχ i).symm x : Half χ hχ) = halfReverse χ hχ x := by
  obtain ⟨y, rfl⟩ := (halfRemoveRightKerEquiv χ hχ i).surjective x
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

/-- A diagonal scaling by units reflects the kernel of `Lᵢ`. -/
theorem halfScale_mem_halfRemoveKer_iff {c : I → R} (hc : ∀ j, IsUnit (c j)) {x : Half χ hχ} :
    halfScale χ hχ c x ∈ halfRemoveKer χ hχ i ↔ x ∈ halfRemoveKer χ hχ i :=
  ⟨fun hx => halfScale_inverse_halfScale hc x ▸ halfScale_mem_halfRemoveKer _ hx,
    halfScale_mem_halfRemoveKer c⟩

/-- A diagonal scaling by units reflects the kernel of `Rᵢ`. -/
theorem halfScale_mem_halfRemoveRightKer_iff {c : I → R} (hc : ∀ j, IsUnit (c j))
    {x : Half χ hχ} :
    halfScale χ hχ c x ∈ halfRemoveRightKer χ hχ i ↔ x ∈ halfRemoveRightKer χ hχ i :=
  ⟨fun hx => halfScale_inverse_halfScale hc x ▸ halfScale_mem_halfRemoveRightKer _ hx,
    halfScale_mem_halfRemoveRightKer c⟩

/-- The kernel of `Rᵢ` is stable under the skew commutator with `θᵢ`. -/
theorem halfAd_mem_halfRemoveRightKer {x : Half χ hχ} (hx : x ∈ halfRemoveRightKer χ hχ i) :
    halfAd χ hχ i x ∈ halfRemoveRightKer χ hχ i := by
  rw [mem_halfRemoveRightKer, halfRemoveRight_def] at hx ⊢
  rw [halfAd_eq_ad]
  exact HalfQuotient.removeRight_ad_eq_zero _ _ _ hx

/-- The kernel of `Lᵢ` is stable under the mirrored skew commutator with `θᵢ`. -/
theorem mul_halfGenerator_sub_mem_halfRemoveKer {x : Half χ hχ} (hx : x ∈ halfRemoveKer χ hχ i) :
    x * θ i - θ i * halfScale χ hχ (χ i) x ∈ halfRemoveKer χ hχ i := by
  have hs := halfScale_mem_halfRemoveKer (χ i) hx
  rw [mem_halfRemoveKer] at hx hs ⊢
  simp [SigmaDerivation.leibniz, hx, hs]

/-- The multidegree components of an element of `ker Rᵢ` lie in `ker Rᵢ`. -/
theorem decompose_mem_halfRemoveRightKer {x : Half χ hχ} (hx : x ∈ halfRemoveRightKer χ hχ i)
    (ν : I →₀ ℕ) :
    (DirectSum.decompose (halfGradedPiece χ hχ) x ν : Half χ hχ) ∈ halfRemoveRightKer χ hχ i := by
  rw [mem_halfRemoveRightKer] at hx ⊢
  by_cases hν : ν i = 0
  · exact halfRemoveRight_eq_zero_of_mem_halfGradedPiece hν (SetLike.coe_mem _)
  · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
      ⟨ν - Finsupp.single i 1, (Finsupp.sub_add_single_one_cancel hν).symm⟩
    rw [← decompose_halfRemoveRight, hx, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]

/-- The multidegree components of an element of `ker Lᵢ` lie in `ker Lᵢ`. -/
theorem decompose_mem_halfRemoveKer {x : Half χ hχ} (hx : x ∈ halfRemoveKer χ hχ i)
    (ν : I →₀ ℕ) :
    (DirectSum.decompose (halfGradedPiece χ hχ) x ν : Half χ hχ) ∈ halfRemoveKer χ hχ i := by
  rw [← halfReverse_mem_halfRemoveRightKer_iff, ← decompose_halfReverse]
  exact decompose_mem_halfRemoveRightKer (halfReverse_mem_halfRemoveRightKer_iff.2 hx) ν

/-- If a subalgebra `A` contains the generators other than `θᵢ`, and for every `x ∈ A` there is
`y ∈ A` with `θᵢ x - y θᵢ ∈ A`, then `A · R[θᵢ]` is the whole half algebra. -/
theorem toSubmodule_mul_adjoin_halfGenerator_eq_top (A : Subalgebra R (Half χ hχ))
    (hA : ∀ j, j ≠ i → θ j ∈ A) (hθ : ∀ x ∈ A, ∃ y ∈ A, θ i * x - y * θ i ∈ A) :
    Subalgebra.toSubmodule A * Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) = ⊤ :=
  Submodule.mul_toSubmodule_adjoin_singleton_eq_top (adjoin_range_halfGenerator χ hχ) _ A.one_mem
    (fun j hj _ hx => A.mul_mem (hA j hj) hx) fun x hx => by
      obtain ⟨y, hy, h⟩ := hθ x hx
      exact ⟨_, h, y, hy, (sub_add_cancel _ _).symm⟩

variable (χ hχ i) in
/-- `ker Rᵢ · R[θᵢ]` is the whole half algebra. -/
theorem halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top :
    Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i) *
      Subalgebra.toSubmodule (Algebra.adjoin R {θ i}) = ⊤ :=
  toSubmodule_mul_adjoin_halfGenerator_eq_top _ (fun j hj => by simp [hj.symm]) fun _ hx =>
    ⟨_, halfScale_mem_halfRemoveRightKer (χ i) hx, by
      rw [← halfAd_apply]; exact halfAd_mem_halfRemoveRightKer hx⟩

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
      (halfReverse_mem_halfRemoveKer_iff.2 ha)

/-- If the norms of the powers of `θᵢ` in Lusztig's form are not zero divisors, neither are the
geometric sums `1 + χᵢᵢ + ⋯ + χᵢᵢⁿ`. -/
private theorem isLeftRegular_geom_sum_of_isLeftRegular_freePairing
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) (n : ℕ) :
    IsLeftRegular (∑ m ∈ Finset.range (n + 1), χ i i ^ m) := by
  have hn := h (n + 1)
  rw [freePairing_ι_pow_ι_pow, Finset.prod_range_succ] at hn
  exact hn.of_mul

/-- **Factorization of the half algebra at a simple generator, right form.** When the norms of
the powers of `θᵢ` are not zero divisors, `ker Rᵢ` and `R[θᵢ]` are linearly disjoint. Their product
is everything by
`halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top`, so multiplication is an isomorphism
`ker Rᵢ ⊗ R[θᵢ] ≃ f`. -/
theorem linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (halfRemoveRightKer χ hχ i).LinearDisjoint (Algebra.adjoin R {θ i}) := by
  have ht : Transcendental R (θ i) := transcendental_iff_injective.2
    (aeval_halfGenerator_injective χ hχ i h)
  refine Submodule.LinearDisjoint.of_basis_right' _ _ ht.basisAdjoin ?_
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext n
  by_cases hn : n ∈ a.support
  · refine eq_zero_of_sum_mul_halfGenerator_pow_eq_zero
      (isLeftRegular_geom_sum_of_isLeftRegular_freePairing h) (N := a.support.sup id + 1)
      (a := fun n => (a n : Half χ hχ)) (fun n => (a n).property) ?_
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    rw [← ha, Submodule.mulRightMap_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_range_sup_succ _) _ (by simp)]
    exact Finset.sum_congr rfl fun n _ => by rw [← ht.coe_basisAdjoin n]
  · simp [Finsupp.notMem_support_iff.1 hn]

/-- The reversal of a submodule, as a submodule of the opposite algebra. -/
private theorem equivOpposite_symm_op_eq_map {S T : Submodule R (Half χ hχ)}
    (h : ∀ x, halfReverse χ hχ x ∈ T ↔ x ∈ S) :
    Submodule.equivOpposite.symm (MulOpposite.op S) =
      T.map (halfReverseOpHom χ hχ : Half χ hχ →ₗ[R] (Half χ hχ)ᵐᵒᵖ) := by
  ext x
  rw [Submodule.equivOpposite_symm_apply, MulOpposite.unop_op, Submodule.mem_comap,
    LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv_symm]
  refine ⟨fun hx => ⟨halfReverse χ hχ x.unop, (h _).2 hx, by simp⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (h _).1 (by simpa using hy)

/-- **Factorization of the half algebra at a simple generator, left form.** When the norms of
the powers of `θᵢ` are not zero divisors, `R[θᵢ]` and `ker Lᵢ` are linearly disjoint. Their product
is everything by
`adjoin_halfGenerator_mul_halfRemoveKer_eq_top`, so multiplication is an isomorphism
`R[θᵢ] ⊗ ker Lᵢ ≃ f`. -/
theorem linearDisjoint_adjoin_halfGenerator_halfRemoveKer
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    (Algebra.adjoin R {θ i}).LinearDisjoint (halfRemoveKer χ hχ i) := by
  have hinj : Function.Injective (halfReverseOpHom χ hχ) := fun x y hxy => by simpa using hxy
  have hd := Submodule.LinearDisjoint.map
    (linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator (hχ := hχ) h) _ hinj
  have hker := equivOpposite_symm_op_eq_map
    (S := Subalgebra.toSubmodule (halfRemoveKer χ hχ i))
    (T := Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
    fun _ => halfReverse_mem_halfRemoveRightKer_iff
  have hadj := equivOpposite_symm_op_eq_map
    (S := Subalgebra.toSubmodule (Algebra.adjoin R {θ i}))
    (T := Subalgebra.toSubmodule (Algebra.adjoin R {θ i}))
    fun _ => halfReverse_mem_adjoin_halfGenerator_iff
  rwa [Subalgebra.linearDisjoint_iff, Submodule.linearDisjoint_op, hker, hadj]

/-- The kernel of `Rᵢ` meets `f θᵢ` only in `0`: the two are orthogonal for Lusztig's form, and
together they span. -/
theorem mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer {z : Half χ hχ}
    (hz : z * θ i ∈ halfRemoveRightKer χ hχ i) : z * θ i = 0 := by
  refine (halfPairing_nondegenerate χ hχ).1 _ fun w => ?_
  obtain ⟨a, ha, y, rfl⟩ := Submodule.exists_add_mul_eq
    ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := w)))
  rw [Subalgebra.mem_toSubmodule, mem_halfRemoveRightKer] at ha
  rw [mem_halfRemoveRightKer] at hz
  rw [map_add, halfPairing_mul_generator_left, ha, map_zero, zero_add,
    ← (isSymm_halfPairing χ hχ).eq, halfPairing_mul_generator_left, hz, map_zero]

variable (χ hχ i) in
/-- The half algebra is the direct sum of the kernel of `Rᵢ` and the left ideal `f θᵢ`. In
particular, the kernel of `Rᵢ` is a direct summand. -/
theorem isCompl_halfRemoveRightKer_range_mulRight :
    IsCompl (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
      (LinearMap.range (LinearMap.mulRight R (θ i))) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rintro _ hx ⟨z, rfl⟩
    exact mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer hx
  · obtain ⟨a, ha, z, rfl⟩ := Submodule.exists_add_mul_eq
      ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := x)))
    exact Submodule.add_mem_sup ha ⟨z, rfl⟩

variable (χ hχ i) in
/-- The half algebra is the direct sum of the kernel of `Lᵢ` and the right ideal `θᵢ f`. In
particular, the kernel of `Lᵢ` is a direct summand. -/
theorem isCompl_halfRemoveKer_range_mulLeft :
    IsCompl (Subalgebra.toSubmodule (halfRemoveKer χ hχ i))
      (LinearMap.range (LinearMap.mulLeft R (θ i))) := by
  have hr : (LinearMap.range (LinearMap.mulRight R (θ i))).map (halfReverse χ hχ).toLinearMap =
      LinearMap.range (LinearMap.mulLeft R (θ i)) := by
    have h : (halfReverse χ hχ).toLinearMap ∘ₗ LinearMap.mulRight R (θ i) =
        LinearMap.mulLeft R (θ i) ∘ₗ (halfReverse χ hχ).toLinearMap :=
      LinearMap.ext fun x => by simp [halfReverse_mul]
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← map_halfReverse_toSubmodule_halfRemoveRightKer, ← hr]
  exact (Submodule.orderIsoMapComap (halfReverse χ hχ)).isCompl_iff.1
    (isCompl_halfRemoveRightKer_range_mulRight χ hχ i)

/-- If a subalgebra `A` of `ker Rᵢ` contains the generators other than `θᵢ`, and for every `x ∈ A`
there is `y ∈ A` with `θᵢ x - y θᵢ ∈ A`, then `A` is all of `ker Rᵢ`. -/
theorem eq_halfRemoveRightKer {A : Subalgebra R (Half χ hχ)} (hle : A ≤ halfRemoveRightKer χ hχ i)
    (hA : ∀ j, j ≠ i → θ j ∈ A) (hθ : ∀ x ∈ A, ∃ y ∈ A, θ i * x - y * θ i ∈ A) :
    A = halfRemoveRightKer χ hχ i := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨a, ha, z, rfl⟩ := Submodule.exists_add_mul_eq
    ((toSubmodule_mul_adjoin_halfGenerator_eq_top A hA hθ).ge (Submodule.mem_top (x := x)))
  have hz := mul_halfGenerator_eq_zero_of_mem_halfRemoveRightKer
    ((add_mem_cancel_left (hle ha)).1 hx)
  rwa [hz, add_zero]

end CommRing

end TauCeti
