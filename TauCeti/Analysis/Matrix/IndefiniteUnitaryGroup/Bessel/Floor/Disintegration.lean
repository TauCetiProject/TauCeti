/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.Data.Matrix.Mul
import TauCeti.Logic.Function.Extend
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Disintegration of the volume of a floor over its quadrics

Let `A` be a place (`TauCeti.HermitianPlace`), `h = splitGram ϱ T` the split form on
`A^{SplitIndex ϱ μ}`, and `V_b` the span of the basis vectors of floor at least `b`, with the Haar
measure `TauCeti.floorVolume A ϱ μ b`. For a hyperbolic basis `F` of the middle block the quadric
measures `TauCeti.HyperbolicBasis.floorQuadricMeasure` of floor `b ≤ ϱ` disintegrate this Haar
measure along `h`. As disintegrations are unique, a matrix that preserves `h` and the Haar measure
of `V_b` preserves each of the quadric measures of floor `b`.

## Main results

* `TauCeti.HermitianPlace.map_mulVec_floorVolume`: a matrix that maps `V_l` to itself preserves its
  Haar measure, if its block on `V_l` has determinant of modulus `1`.
* `TauCeti.HyperbolicBasis.isDisintegration_floorQuadricMeasure`: the quadric measures of floor `b`
  disintegrate the Haar measure of `V_b`.
* `TauCeti.HyperbolicBasis.map_mulVec_floorQuadricMeasure`: a left-invertible matrix that preserves
  the form and the Haar measure of `V_b` preserves the quadric measures of floor `b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`, and
`grh/src/New/Spanning/Frames/Levels.lean`, declaration
`New.Floors.PlaceData.measurePreserving_mulVec_orbitPoint`, whose steps about the Haar measure of
`V_b` and its quadrics are stated here for matrices.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {μ : Type*} [Fintype μ]
  [DecidableEq μ] {ϱ : ℕ} [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
  [BorelSpace A]

include P in
/-- Let the matrix `M` map the span `V_l` of the basis vectors of floor at least `l` to itself. If
the block of `M` on `V_l` has determinant a unit of modulus `1`, then `M` preserves the Haar measure
of `V_l`. -/
theorem HermitianPlace.map_mulVec_floorVolume {M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A}
    {l : ℕ} (hM : ∀ i j, ¬ l ≤ splitFloor i → l ≤ splitFloor j → M i j = 0) {u : Aˣ}
    (hu : (M.toBlock (l ≤ splitFloor ·) (l ≤ splitFloor ·)).det = u)
    (h_mod : distribHaarChar A u = 1) :
    (floorVolume A ϱ μ l).map (M *ᵥ ·) = floorVolume A ϱ μ l := by
  have := P.isAddHaarMeasure_volume
  let B := M.toBlock (l ≤ splitFloor ·) (l ≤ splitFloor ·)
  have hB : Measurable (B *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
  let E (v : {i : SplitIndex ϱ μ // l ≤ splitFloor i} → A) : SplitIndex ϱ μ → A :=
    Function.extend Subtype.val v 0
  have hE : Measurable E := TauCeti.MeasureTheory.measurable_extend _ _
  have hM_meas : Measurable (M *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
  -- extension by zero intertwines `M` and its block
  have h_comm : (M *ᵥ ·) ∘ E = E ∘ (B *ᵥ ·) := by
    funext v
    change M *ᵥ Function.extend Subtype.val v 0 = Function.extend Subtype.val (B *ᵥ v) 0
    rw [mulVec_extend_zero Subtype.val_injective]
    refine (Function.extend_comp_eq_of_forall_notMem_range
      (v := M.submatrix id Subtype.val *ᵥ v) fun i hi ↦ ?_).symm
    have hni : ¬ l ≤ splitFloor i := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    rw [mulVec_apply_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [submatrix_apply, id_eq, hM i j hni j.property, zero_mul]
  have h_vol : (volume : Measure ({i : SplitIndex ϱ μ // l ≤ splitFloor i} → A)).map (B *ᵥ ·) =
      volume := by rw [P.map_mulVec_volume B u hu, h_mod, inv_one, one_smul]
  rw [floorVolume_def]
  change (volume.map E).map (M *ᵥ ·) = volume.map E
  rw [Measure.map_map hM_meas hE, h_comm, ← Measure.map_map hE hB, h_vol]

namespace HyperbolicBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m : ℕ}
  (F : HyperbolicBasis T ι m) {b : ℕ} {u : Aˣ}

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
  rw [show F.floorQuadricMeasure P ϱ b = _ from funext (F.floorQuadricMeasure_def P ϱ b)]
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

end TauCeti
