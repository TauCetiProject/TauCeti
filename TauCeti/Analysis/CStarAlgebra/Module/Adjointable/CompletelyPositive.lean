/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic

/-!
# Completely positive maps into adjointable operators

Let `F` be a Hilbert C⋆-module over `A`. For complete `F` the adjointable operators `L_A(F)` form a
C⋆-algebra, and a matrix `(Tᵢⱼ)` over it is positive if and only if `0 ≤ ∑ᵢ ∑ⱼ ⟨yᵢ, Tᵢⱼ yⱼ⟩_A` for
all `yᵢ : F` (`CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg`). So complete
positivity of a map `φ : B → L_A(F)` can be stated by quadratic forms. In this form it also makes
sense when `F` is not complete, and it holds for every `⋆`-homomorphism.

## Main declarations

* `TauCeti.AdjointableMap.IsCompletelyPositive`: complete positivity of `φ : B → L_A(F)` by
  quadratic forms, with instances for `⋆`-homomorphisms and, for complete `F`, for the completely
  positive maps of Mathlib. `TauCeti.AdjointableMap.isCompletelyPositive_iff` compares the two for
  complete `F`.
* `CompletelyPositiveMap.compToAdjointableMap`: a completely positive map into `B(H)`, for a complex
  Hilbert space `H`, as a completely positive map into the adjointable operators on `H`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Lemma 4.1.
-/

public section

open TauCeti

variable {A B F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

namespace TauCeti.AdjointableMap

variable {Φ : Type*} [FunLike Φ B (AdjointableMap A F F)]

/-- A map `φ : B → L_A(F)` is *completely positive* when, for every positive matrix `(bᵢⱼ)` over `B`
and all `yᵢ : F`, the sum `∑ᵢ ∑ⱼ ⟨yᵢ, φ bᵢⱼ yⱼ⟩_A` is positive. For complete `F` this says that `φ`
maps positive matrices to positive matrices (`isCompletelyPositive_iff`). In this form it makes
sense for every `F`, and it holds for every `⋆`-homomorphism. -/
class IsCompletelyPositive (φ : Φ) : Prop where
  /-- The quadratic forms of the image of a positive matrix are positive. Use
  `IsCompletelyPositive.sum_inner_nonneg`, which allows any finite index type. -/
  sum_inner_nonneg' (φ) {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) B} (hM : 0 ≤ M) (y : Fin n → F) :
    0 ≤ ∑ i, ∑ j, inner A (y i) (φ (M i j) (y j))

instance [NonUnitalAlgHomClass Φ ℂ B (AdjointableMap A F F)]
    [StarHomClass Φ B (AdjointableMap A F F)] (φ : Φ) : IsCompletelyPositive φ where
  sum_inner_nonneg' hM y := CStarMatrix.sum_inner_map_nonneg φ hM y

omit [StarOrderedRing A] in
/-- For a completely positive `φ : B → L_A(F)` and a positive matrix `(bᵢⱼ)` over `B`, with any finite
index type, the sums `∑ᵢ ∑ⱼ ⟨yᵢ, φ bᵢⱼ yⱼ⟩_A` are positive. -/
theorem IsCompletelyPositive.sum_inner_nonneg (φ : Φ) [IsCompletelyPositive φ] {n : Type*}
    [Fintype n] {M : CStarMatrix n n B} (hM : 0 ≤ M) (y : n → F) :
    0 ≤ ∑ i, ∑ j, inner A (y i) (φ (M i j) (y j)) := by
  let e := Fintype.equivFin n
  have h := sum_inner_nonneg' (A := A) (F := F) φ (CStarMatrix.submatrix_nonneg e.symm hM)
    (y ∘ e.symm)
  simpa [← e.symm.sum_comp] using h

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

namespace CompletelyPositiveMap

open scoped CStarAlgebra ComplexOrder WithCStarModule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : B →CP (H →L[ℂ] H))

/-- A completely positive map into the bounded operators on a complex Hilbert space `H`, with its
values read as adjointable operators on the Hilbert C⋆-module `H` over `ℂ`. -/
noncomputable def compToAdjointableMap : B →CP AdjointableMap ℂ H H :=
  (CompletelyPositiveMap.ofClass
    (AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)).symm).comp φ

@[simp]
theorem compToAdjointableMap_apply (b : B) (x : H) : φ.compToAdjointableMap b x = φ b x := by
  simp [compToAdjointableMap]

@[simp]
theorem norm_toContinuousLinearMap_compToAdjointableMap :
    ‖φ.compToAdjointableMap.toContinuousLinearMap‖ = ‖φ.toContinuousLinearMap‖ := by
  have h : φ.compToAdjointableMap.toContinuousLinearMap =
      AdjointableMap.equivContinuousLinearMapComplex.symm.toLinearIsometry.toContinuousLinearMap ∘L
        φ.toContinuousLinearMap := by ext b x; simp
  rw [h, LinearIsometry.norm_toContinuousLinearMap_comp]

end CompletelyPositiveMap
