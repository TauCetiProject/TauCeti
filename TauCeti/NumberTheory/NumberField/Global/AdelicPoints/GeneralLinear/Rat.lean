/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear.Matrix
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The adelic points of `GLₙ` over `ℚ` as matrices

The field `ℚ` has one infinite place, with completion `ℝ`, so the points of `GLₙ` at the infinite
places are the matrices in `GLₙ(ℝ)`. Under this isomorphism of topological groups, and the one of
the finite adelic points with `GLₙ(𝔸_f)`, the diagonal rational points become the rational matrices.
The finite adeles are formed for any Dedekind domain `R` with fraction field `ℚ` over which `𝓞 ℚ` is
integral, for example `ℤ`.

## Main definitions

* `TauCeti.AdelicPoints.ratInfinitePlacesGLContinuousMulEquiv`: the isomorphism
  `∏_{w ∣ ∞} GLₙ(ℚ_w) ≃ GLₙ(ℝ)`.

## Main results

* `TauCeti.AdelicPoints.mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff`: the
  diagonal rational points are the rational matrices.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField
open NumberField.InfinitePlace.Completion
open scoped NumberField

namespace TauCeti.AdelicPoints

open GeneralLinear PointTopology

attribute [local instance high] InfinitePlace.completionAlgebra

variable (n : ℕ)

/-- The product over the infinite places of `ℚ` has one factor. -/
private def ratInfinitePlacesPointsContinuousMulEquiv :
    (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ≃ₜ*
      InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) Rat.infinitePlace :=
  { MulEquiv.piUnique _ with
    continuous_toFun := continuous_apply Rat.infinitePlace
    continuous_invFun := (Homeomorph.piUnique _).symm.continuous }

/-- The completion of `ℚ` at the infinite place is `ℝ`, so its invertible matrices are the real
ones. -/
private def ratCompletionGLContinuousMulEquiv :
    GL (Fin n) Rat.infinitePlace.Completion ≃ₜ* GL (Fin n) ℝ :=
  { GeneralLinearGroup.mapEquiv (Fin n) (ringEquivRealOfIsReal Rat.isReal_infinitePlace) with
    continuous_toFun := GeneralLinearGroup.continuous_mapEquiv _
      (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous
    continuous_invFun := GeneralLinearGroup.continuous_mapEquiv
      (ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
      (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm.continuous }

/-- **The points of `GLₙ` at the infinite place of `ℚ` are the real matrices.** The product over the
infinite places has one factor, and the completion there is `ℝ`. -/
def ratInfinitePlacesGLContinuousMulEquiv :
    (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ≃ₜ* GL (Fin n) ℝ :=
  ((ratInfinitePlacesPointsContinuousMulEquiv n).trans
    (pointsContinuousMulEquiv (k := ℚ) (R := Rat.infinitePlace.Completion) n)).trans
      (ratCompletionGLContinuousMulEquiv n)

variable {n}

-- This is `rfl` because `MulEquiv.piUnique` evaluates at `default`, and the default infinite place
-- of `ℚ` is `Rat.infinitePlace` by definition.
private theorem ratInfinitePlacesPointsContinuousMulEquiv_apply
    (g : ∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) :
    ratInfinitePlacesPointsContinuousMulEquiv n g = g Rat.infinitePlace :=
  rfl

private theorem ratCompletionGLContinuousMulEquiv_apply
    (g : GL (Fin n) Rat.infinitePlace.Completion) :
    ratCompletionGLContinuousMulEquiv n g =
      GeneralLinearGroup.map (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace) g := by
  ext i j
  -- The underlying function of the equivalence is that of `GeneralLinearGroup.mapEquiv`.
  refine (congrFun₂ (GeneralLinearGroup.coe_mapEquiv_apply _ _ g) i j).trans ?_
  rw [RingEquiv.mapMatrix_apply, Matrix.map_apply, ringEquivRealOfIsReal_apply,
    GeneralLinearGroup.map_apply]

/-- The real matrix of a family of points at the infinite places is the matrix at the infinite
place, read in `ℝ`. -/
@[simp]
theorem ratInfinitePlacesGLContinuousMulEquiv_apply
    (g : ∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) :
    ratInfinitePlacesGLContinuousMulEquiv n g =
      GeneralLinearGroup.map (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
        (pointsContinuousMulEquiv (k := ℚ) (R := Rat.infinitePlace.Completion) n
          (g Rat.infinitePlace)) := by
  rw [ratInfinitePlacesGLContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply, ratInfinitePlacesPointsContinuousMulEquiv_apply,
    ratCompletionGLContinuousMulEquiv_apply]

/-- The point at the infinite place with a given real matrix is the point whose matrix has the
corresponding entries in the completion. -/
@[simp]
theorem ratInfinitePlacesGLContinuousMulEquiv_symm_apply (M : GL (Fin n) ℝ) :
    (ratInfinitePlacesGLContinuousMulEquiv n).symm M Rat.infinitePlace =
      (pointsContinuousMulEquiv (k := ℚ) (R := Rat.infinitePlace.Completion) n).symm
        (GeneralLinearGroup.map
          (ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm.toRingHom M) := by
  have hM := (ratInfinitePlacesGLContinuousMulEquiv n).apply_symm_apply M
  rw [ratInfinitePlacesGLContinuousMulEquiv_apply] at hM
  rw [ContinuousMulEquiv.eq_symm_apply]
  ext i j
  refine (ringEquivRealOfIsReal Rat.isReal_infinitePlace).injective ?_
  rw [ringEquivRealOfIsReal_apply, ← GeneralLinearGroup.map_apply, hM,
    GeneralLinearGroup.map_apply]
  simp

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [Algebra R (𝓞 ℚ)] [IsScalarTower R (𝓞 ℚ) ℚ] [Algebra.IsIntegral R (𝓞 ℚ)]

/-- **The diagonal rational points of `GLₙ` over `ℚ` are the rational matrices**, embedded
diagonally in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
theorem mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff
    {g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n)} :
    g ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n) ↔
      ∃ γ : GL (Fin n) ℚ, GeneralLinearGroup.map (algebraMap ℚ ℝ) γ =
          ratInfinitePlacesGLContinuousMulEquiv n g.1 ∧
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing R ℚ)) γ =
          finiteAdelicPointsGLContinuousMulEquiv R ℚ (𝓞 ℚ) n g.2 := by
  rw [mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_iff (R := R)]
  have hforall {p : InfinitePlace ℚ → Prop} : (∀ w, p w) ↔ p Rat.infinitePlace := Unique.forall_iff
  refine exists_congr fun γ ↦ and_congr_left' (hforall.trans ?_)
  have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin n)
      (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)) :=
    GeneralLinearGroup.map_injective (RingHom.injective _)
  rw [ratInfinitePlacesGLContinuousMulEquiv_apply, ← hinj.eq_iff, ← MonoidHom.comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (algebraMap ℚ ℝ)
      ((extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
        (algebraMap ℚ Rat.infinitePlace.Completion))]

end TauCeti.AdelicPoints
