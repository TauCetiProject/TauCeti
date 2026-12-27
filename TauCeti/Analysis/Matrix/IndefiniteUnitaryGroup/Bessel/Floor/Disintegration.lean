/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Disintegration of the volume of a floor over its quadrics

Let `A` be a place (`TauCeti.HermitianPlace`), `h = splitGram ϱ T` the split form on
`A^{SplitIndex ϱ μ}`, and `V_b` the span of the basis vectors of floor at least `b`, with the Haar
measure `TauCeti.floorVolume A ϱ μ b`. Suppose that `det T` is a unit `u` of modulus
`distribHaarChar A u = 1`. Then for a hyperbolic basis `F` of the middle block the quadric
measures `TauCeti.HyperbolicBasis.floorQuadricMeasure` of floor `b ≤ ϱ` disintegrate this Haar
measure along `h`. As disintegrations are unique, a matrix that preserves `h` and the Haar measure
of `V_b` preserves each of the quadric measures of floor `b`; such matrices are given by
`TauCeti.HermitianPlace.map_mulVec_floorVolume`.

## Main results

* `TauCeti.HyperbolicBasis.isDisintegration_map_quadricMeasure`: when `det T` is a unit of modulus
  `1`, a hyperbolic basis carries quadric measures to a disintegration of the Haar measure of `A^μ`
  along `T`.
* `TauCeti.HyperbolicBasis.isDisintegration_floorQuadricMeasure`: when `det T` is a unit of
  modulus `1`, the quadric measures of floor `b` disintegrate the Haar measure of `V_b`.
* `TauCeti.HyperbolicBasis.map_mulVec_floorQuadricMeasure`: when `det T` is a unit of modulus `1`,
  a left-invertible matrix that preserves the form and the Haar measure of `V_b` preserves the
  quadric measures of floor `b`.
* `TauCeti.HyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem_floorFixingSubgroup`: the fixer
  `G_b` of the basis vectors of floor below `b` preserves the quadric measures of floor `b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`, and
`grh/src/New/Spanning/Frames/Levels.lean`, declaration
`New.Floors.PlaceData.measurePreserving_mulVec_orbitPoint`, whose step about the quadric measures
of `V_b` is stated here for matrices. `TauCeti.HyperbolicBasis.isDisintegration_map_quadricMeasure`
is adapted from `New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis` in
`src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0), which
descends from grh-lean.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {μ : Type*} [Fintype μ]
  [DecidableEq μ] {ϱ : ℕ} [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
  [BorelSpace A]

namespace HyperbolicBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m : ℕ}
  (F : HyperbolicBasis T ι m) {b : ℕ} {u : Aˣ}

/-- A hyperbolic basis `F` of `A^μ` for `T`, with `det T` a unit of modulus `1`, carries the
quadric measures of its first hyperbolic plane plus the other basis vectors to a disintegration of
the Haar measure of `A^μ` along `T`. -/
theorem isDisintegration_map_quadricMeasure (hu : T.det = u) (h_mod : distribHaarChar A u = 1) :
    P.IsDisintegration T volume fun β ↦
      (P.quadricMeasure (splitGram m (1 : Matrix ι ι A)) β).map F.basisMatrix.mulVec := by
  -- the Gram matrix of `F` has square one, which gives a left inverse of `F`
  have h_left : splitGram 1 (splitGram m (1 : Matrix ι ι A)) * (F.basisMatrixᴴ * T) *
      F.basisMatrix = 1 := by
    rw [Matrix.mul_assoc, F.gram_eq, splitGram_mul_splitGram, splitGram_mul_splitGram]
    simp [fromBlocks_one]
  have h := (P.isDisintegration_quadricMeasure
    (isHermitian_hyperbolicGram (κ := Fin m) (isHermitian_one (n := ι) (α := A)))).map P
    F.gram_eq h_left
  have h_vol := (F.measurePreserving_mulVec P hu h_mod).map_eq
  rwa [h_vol] at h

/-- For `b ≤ ϱ`, the quadric measures of floor `b` disintegrate the Haar measure of `V_b` along the
split form, when `det T` is a unit of modulus `1`. -/
theorem isDisintegration_floorQuadricMeasure (hb : b ≤ ϱ) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) :
    P.IsDisintegration (splitGram ϱ T) (floorVolume A ϱ μ b) (F.floorQuadricMeasure P ϱ b) := by
  classical
  have := P.isAddHaarMeasure_volume
  let G : Matrix (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) _ A :=
    hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)
  -- the Gram matrix of `F.floorBasis ϱ b` has square one, which gives a left inverse
  have h_sq : splitGram 1 G * splitGram 1 G = 1 := by
    have hG : G * G = 1 := by
      ext (i | i | i) (j | j | j) <;>
        simp [G, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [splitGram_mul_splitGram, hG, fromBlocks_one, fromBlocks_one]
    congr!
  have h_left : splitGram 1 G * ((F.floorBasis ϱ b)ᴴ * splitGram ϱ T) * F.floorBasis ϱ b = 1 := by
    rw [Matrix.mul_assoc, F.gram_floorBasis, h_sq]
  have h := (P.isDisintegration_quadricMeasure (isHermitian_hyperbolicGram
    (κ := FloorPairs ϱ b m) (isHermitian_one (n := ι) (α := A)))).map P (F.gram_floorBasis b) h_left
  rw [← F.map_floorBasis_volume b P hb hu h_mod]
  rw [funext (F.floorQuadricMeasure_def P ϱ b)]
  exact h

/-- A matrix `M` with a left inverse that preserves the split form and the Haar measure of `V_b`,
`b ≤ ϱ`, preserves every quadric measure of floor `b`, when `det T` is a unit of modulus `1`. -/
theorem map_mulVec_floorQuadricMeasure (hb : b ≤ ϱ) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) {M L : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A}
    (hL : L * M = 1) (h_form : Mᴴ * splitGram ϱ T * M = splitGram ϱ T)
    (h_vol : (floorVolume A ϱ μ b).map (M *ᵥ ·) = floorVolume A ϱ μ b) (β : skewAdjoint A) :
    (F.floorQuadricMeasure P ϱ b β).map (M *ᵥ ·) = F.floorQuadricMeasure P ϱ b β := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have h := F.isDisintegration_floorQuadricMeasure P hb hu h_mod
  have h_image := h.map P h_form hL
  exact congrFun ((h_vol ▸ h_image).unique P h) β

end HyperbolicBasis

namespace HyperbolicBasis

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The fixer `G_b` of the basis vectors of floor below `b ≤ ϱ` preserves the quadric measures of
floor `b`, when `det T` is a unit of modulus `1`. -/
theorem map_mulVec_floorQuadricMeasure_of_mem_floorFixingSubgroup (F : HyperbolicBasis T ι m)
    {b : ℕ} (hb : b ≤ ϱ) {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T b)
    (β : skewAdjoint A) :
    (F.floorQuadricMeasure P ϱ b β).map ((s : GL (BesselIndex ϱ κ) A).val *ᵥ ·) =
      F.floorQuadricMeasure P ϱ b β := by
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A := (s : GL (BesselIndex ϱ κ) A)
  let B := M.toBlock (b ≤ splitFloor ·) (b ≤ splitFloor ·)
  have hTu : IsUnit T := (isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit)
  have hdet : M.det = B.det := det_eq_det_toBlock_of_mem_floorFixingSubgroup hb hs
  have hB : B.det ∈ unitary A :=
    hdet ▸ det_mem_unitary_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hTu) s.property
  exact F.map_mulVec_floorQuadricMeasure P hb hu h_mod (Units.inv_mul _)
    ((Matrix.mul_assoc _ _ _).trans (unitaryGroupOf.conjTranspose_mul_mul_cancel s))
    (P.map_mulVec_floorVolume (u := Unitary.toUnits ⟨B.det, hB⟩)
      (fun i j ↦ apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le hs) rfl
      (distribHaarChar_eq_one_of_mem_unitary hB)) β

end HyperbolicBasis

end TauCeti
