/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite

/-!
# The components of an adelic point of `GLₙ` as matrices

The adelic points of an algebraic group are the product of its points in the completions at the
infinite places and its finite adelic points. For `GLₙ` over `K` the factors are groups of matrices:
the points at an infinite place `w` are `GLₙ(K_w)`, by
`TauCeti.GeneralLinear.pointsContinuousMulEquiv`, and the finite adelic points are `GLₙ(𝔸_{K,f})`.
The finite adeles may be formed for any Dedekind domain `R` with fraction field `K`, while the group
of adelic points uses an integral extension `B` of `R`, for example `𝓞 ℚ` over `ℤ`; the comparison
includes this change of the ring of integers. The diagonal rational points become the matrices in
`GLₙ(K)`.

## Main definitions

* `TauCeti.AdelicPoints.finiteAdelicPointsGLContinuousMulEquiv`: the finite adelic points of `GLₙ`
  as matrices, with the finite adeles formed for another ring of integers.

## Main results

* `TauCeti.AdelicPoints.mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_iff`: the diagonal
  rational points are the rational matrices.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.AdelicPoints

open GeneralLinear PointTopology

/-! ### The finite adelic points -/

variable (R K B : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]
  [Algebra R B] [IsScalarTower R B K] [Algebra.IsIntegral R B] (n : ℕ)

/-- **The finite adelic points of `GLₙ` as matrices**, for an integral extension `B / R` of
Dedekind domains with the same fraction field `K`: the points in the finite adeles for `B` are the
invertible matrices over the finite adeles for `R`. -/
def finiteAdelicPointsGLContinuousMulEquiv :
    FiniteAdelicPoints B K (coordinateHopfAlgebra K n) ≃ₜ* GL (Fin n) (FiniteAdeleRing R K) :=
  (finiteAdelicPointsExtensionContinuousMulEquiv R K (coordinateHopfAlgebra K n) B).symm.trans
    (pointsContinuousMulEquiv n)

variable {R K B n}

/-- The matrix of a finite adelic point over the finite adeles for `R` has as entries those of its
matrix of coordinates, brought back from the finite adeles for `B`. -/
@[simp]
theorem finiteAdelicPointsGLContinuousMulEquiv_apply_apply
    (g : FiniteAdelicPoints B K (coordinateHopfAlgebra K n)) (i j : Fin n) :
    finiteAdelicPointsGLContinuousMulEquiv R K B n g i j =
      (finiteAdeleExtensionEquiv R K B).symm (pointsMulEquiv n g i j) := by
  simp only [finiteAdelicPointsGLContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    pointsContinuousMulEquiv_apply, pointsMulEquiv_apply, pointToGeneralLinear_apply,
    finiteAdelicPointsExtensionContinuousMulEquiv_symm_apply_apply]

/-- The finite adelic point with a given matrix over the finite adeles for `R` is the point whose
coordinates are the images of the entries in the finite adeles for `B`. -/
@[simp]
theorem finiteAdelicPointsGLContinuousMulEquiv_symm_apply (M : GL (Fin n) (FiniteAdeleRing R K)) :
    (finiteAdelicPointsGLContinuousMulEquiv R K B n).symm M =
      (pointsMulEquiv n).symm (GeneralLinearGroup.map (finiteAdeleExtension R K B K) M) := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  ext i j
  simp only [finiteAdelicPointsGLContinuousMulEquiv_apply_apply, MulEquiv.apply_symm_apply,
    GeneralLinearGroup.map_apply, finiteAdeleExtensionEquiv_symm_finiteAdeleExtension]

/-- The matrix of a rational point is the rational matrix. -/
@[simp]
theorem finiteAdelicPointsGLContinuousMulEquiv_finiteDiagonal
    (g : WithConv (coordinateHopfAlgebra K n →ₐ[K] K)) :
    finiteAdelicPointsGLContinuousMulEquiv R K B n (finiteDiagonal B K _ g) =
      GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) (pointsMulEquiv n g) := by
  rw [finiteAdelicPointsGLContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    finiteAdelicPointsExtensionContinuousMulEquiv_symm_finiteDiagonal,
    pointsContinuousMulEquiv_apply, pointsMulEquiv_finiteDiagonal]

/-- **The diagonal rational points of `GLₙ` are the rational matrices**: a pair of components comes
from a rational point exactly when all its matrices are the images of one matrix in `GLₙ(K)`. -/
theorem mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_iff
    {g : (∀ w, InfiniteLocalPoints K (coordinateHopfAlgebra K n) w) ×
      FiniteAdelicPoints B K (coordinateHopfAlgebra K n)} :
    g ∈ rationalSubgroupOfInfinitePlacesFinite B K (coordinateHopfAlgebra K n) ↔
      ∃ γ : GL (Fin n) K, (∀ w : InfinitePlace K,
          GeneralLinearGroup.map (algebraMap K w.Completion) γ =
            pointsContinuousMulEquiv (k := K) (R := w.Completion) n (g.1 w)) ∧
        GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ =
          finiteAdelicPointsGLContinuousMulEquiv R K B n g.2 := by
  rw [mem_rationalSubgroupOfInfinitePlacesFinite_iff,
    (pointsMulEquiv (R := K) (A := K) n).surjective.exists]
  refine exists_congr fun x ↦ and_congr (forall_congr' fun w ↦ ?_) ?_
  · rw [pointsContinuousMulEquiv_apply, ← Algebra.toRingHom_ofId, ← pointsMulEquiv_mapValue,
      EmbeddingLike.apply_eq_iff_eq]
  · rw [← finiteAdelicPointsGLContinuousMulEquiv_finiteDiagonal (R := R) (B := B),
      EmbeddingLike.apply_eq_iff_eq]

end TauCeti.AdelicPoints
