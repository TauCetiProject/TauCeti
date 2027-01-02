/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Completely positive maps into adjointable operators

Let `F` be a Hilbert C⋆-module over `A`. For complete `F` the adjointable operators `L_A(F)` form a
C⋆-algebra, and a matrix `(Tᵢⱼ)` over it is positive if and only if `0 ≤ ∑ᵢ ∑ⱼ ⟨yᵢ, Tᵢⱼ yⱼ⟩_A` for
all `yᵢ : F`. So complete positivity of a map `φ : B → L_A(F)` can be stated by quadratic forms. In
this form it also makes sense when `F` is not complete, and it holds for every `⋆`-homomorphism.

## Main declarations

* `CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg`: a matrix of adjointable operators
  is positive if and only if its quadratic forms are.
* `TauCeti.AdjointableMap.IsCompletelyPositive`: complete positivity of `φ : B → L_A(F)` by
  quadratic forms, with instances for `⋆`-homomorphisms and, for complete `F`, for the completely
  positive maps of Mathlib. `TauCeti.AdjointableMap.isCompletelyPositive_iff` compares the two for
  complete `F`.
* `NonUnitalStarAlgHom.sum_inner_map_nonneg`: the quadratic forms for a `⋆`-homomorphism.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Lemma 4.1.
-/

public section

open TauCeti

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- For a `⋆`-homomorphism `φ` into the adjointable operators, the quadratic form of the image of a
positive matrix is positive. -/
theorem NonUnitalStarAlgHom.sum_inner_map_nonneg (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)
    {n : Type*} [Fintype n] {M : CStarMatrix n n B}
    (hM : 0 ≤ M) (y : n → F) : 0 ≤ ∑ i, ∑ j, inner A (y i) (φ (M i j) (y j)) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  -- The form is `∑ₖ ⟨zₖ, zₖ⟩` with `zₖ = ∑ⱼ φ (R k j) yⱼ`.
  have h : ∑ i, ∑ j, inner A (y i) (φ ((star R * R) i j) (y j)) =
      ∑ k, inner A (∑ i, φ (R k i) (y i)) (∑ j, φ (R k j) (y j)) := by
    simp_rw [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, sum_apply,
      CStarModule.inner_sum_left, CStarModule.inner_sum_right, map_mul, mul_apply_eq_comp,
      ← AdjointableMap.inner_map_apply_left]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => CStarModule.inner_self_nonneg

/-- A matrix of adjointable operators on a complete Hilbert C⋆-module `F` is positive in the
C⋆-algebra `CStarMatrix n n (AdjointableMap A F F)` if and only if all of its quadratic forms
`∑ i, ∑ j, ⟪y i, M i j (y j)⟫_A` are positive in `A`. This is the Hilbert-module form of
`CStarMatrix.nonneg_iff_forall_sum_inner_nonneg`. -/
theorem CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg [CompleteSpace F]
    {n : Type*} [Fintype n] {M : CStarMatrix n n (AdjointableMap A F F)} :
    0 ≤ M ↔ ∀ y : n → F, 0 ≤ ∑ i, ∑ j, inner A (y i) (M i j (y j)) := by
  refine ⟨fun hM ↦ (NonUnitalStarAlgHom.id ℂ (AdjointableMap A F F)).sum_inner_map_nonneg hM,
    fun h ↦ nonneg_iff_forall_sum_nonneg.mpr fun T ↦
      AdjointableMap.nonneg_iff_forall_inner_nonneg.mpr fun y ↦ ?_⟩
  simpa only [_root_.sum_apply, CStarModule.inner_sum_right, mul_apply_eq_comp,
    AdjointableMap.star_eq_adjoint, AdjointableMap.adjoint_inner_right] using h fun i ↦ T i y

namespace TauCeti.AdjointableMap

variable {Φ : Type*} [FunLike Φ B (AdjointableMap A F F)]

/-- A map `φ : B → L_A(F)` is *completely positive* when, for every positive matrix `(bᵢⱼ)` over `B`
and all `yᵢ : F`, the sum `∑ᵢ ∑ⱼ ⟨yᵢ, φ bᵢⱼ yⱼ⟩_A` is positive. For complete `F` this says that `φ`
maps positive matrices to positive matrices (`isCompletelyPositive_iff`). In this form it makes
sense for every `F`, and it holds for every `⋆`-homomorphism. -/
class IsCompletelyPositive (φ : Φ) : Prop where
  /-- The quadratic forms of the image of a positive matrix are positive. -/
  sum_inner_nonneg (φ) {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) B} (hM : 0 ≤ M) (y : Fin n → F) :
    0 ≤ ∑ i, ∑ j, inner A (y i) (φ (M i j) (y j))

instance (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : IsCompletelyPositive φ where
  sum_inner_nonneg hM y := φ.sum_inner_map_nonneg hM y

/-- For complete `F`, a map into the C⋆-algebra `L_A(F)` is completely positive in the sense of
quadratic forms if and only if it maps positive matrices to positive matrices. -/
theorem isCompletelyPositive_iff [CompleteSpace F] {φ : Φ} :
    IsCompletelyPositive φ ↔
      ∀ (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) B), 0 ≤ M → 0 ≤ M.map φ :=
  ⟨fun _ _ _ hM ↦ CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg.mpr
    (IsCompletelyPositive.sum_inner_nonneg φ hM), fun h ↦
    ⟨fun hM ↦ CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg.mp (h _ _ hM)⟩⟩

instance [CompleteSpace F] [CompletelyPositiveMapClass Φ B (AdjointableMap A F F)] (φ : Φ) :
    IsCompletelyPositive φ :=
  isCompletelyPositive_iff.mpr (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' φ)

end TauCeti.AdjointableMap
