/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The quadric measures of a floor in the coordinates of its hyperbolic pair

Let `V_l` be the span of the basis vectors of floor at least `l` of the split form of `T`. The
quadric measures of a floor (`TauCeti.HyperbolicBasis.floorQuadricMeasure`) are defined with the
first hyperbolic plane of a hyperbolic basis of the middle block. For a floor `a < ϱ`, the space
`V_a` is also the orthogonal sum of the plane of `e_a` and `e*_a` and of `V_{a+1}`. When `det T` is
a unit of modulus `1`, both are disintegrations of the Haar measure of `V_a` along the split form,
and as disintegrations are unique, the quadric measures obtained from this decomposition are the
same. (`T` is hermitian, as it has a hyperbolic basis: `TauCeti.HyperbolicBasis.isHermitian`.)

## Main results

* `TauCeti.HyperbolicBasis.floorQuadricMeasure_eq_map`: when `det T` is a unit of modulus `1`, the
  quadric measures of floor `a < ϱ` in the coordinates of `e_a`, `e*_a` and `V_{a+1}`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Levels.lean`, declaration
`New.Floors.PlaceData.floorQuadricMeasure_castSucc_eq_map`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] {μ : Type*} [Fintype μ] [DecidableEq μ] {ϱ : ℕ}
  {T : Matrix μ μ A}

/-- For `a < ϱ`, when `det T` is a unit of modulus `1`, the quadric measures of floor `a` can be
computed with the pair `e_a`, `e*_a` as the hyperbolic plane: they are the quadric measures of this
plane plus the form on `V_{a+1}`, extended by zero. -/
theorem HyperbolicBasis.floorQuadricMeasure_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (F : HyperbolicBasis T ι m) (a : Fin ϱ) {u : Aˣ} (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) (β : skewAdjoint A) :
    F.floorQuadricMeasure P ϱ a β = (P.quadricMeasure (T.upperGram ϱ (a + 1)) β).map
      fun x ↦ Function.extend a.floorPairIncl x (0 : SplitIndex ϱ μ → A) := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have := P.isAddHaarMeasure_volume
  have h_inj := a.floorPairIncl_injective (μ := μ)
  let E := (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id a.floorPairIncl
  have hE : E.mulVec = fun x ↦ Function.extend a.floorPairIncl x (0 : SplitIndex ϱ μ → A) := by
    funext x
    rw [← mulVec_extend_zero h_inj, one_mulVec]
  -- both sides are members of a disintegration of the Haar measure of `V_a` along the form
  have h_gram : Eᴴ * splitGram ϱ T * E = splitGram 1 (T.upperGram ϱ (a + 1)) := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one,
      splitGram_submatrix_floorPairIncl]
  have h_left : Eᴴ * E = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one]
    exact submatrix_one_mul_submatrix_one ⟨a.floorPairIncl, h_inj⟩
  have hU : (T.upperGram ϱ (a + 1)).IsHermitian :=
    (isHermitian_hyperbolicGram (κ := Fin ϱ) F.isHermitian).submatrix Subtype.val
  have h := (P.isDisintegration_quadricMeasure hU).map P h_gram h_left
  rw [hE, map_extend_zero_eq_floorVolume _ h_inj (a.mem_range_floorPairIncl)] at h
  exact congrFun ((F.isDisintegration_floorQuadricMeasure P a.isLt.le hu h_mod).unique P h) β

end TauCeti
