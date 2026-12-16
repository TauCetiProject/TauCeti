/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# The quadric measures of a floor in the coordinates of its hyperbolic pair

Let `V_l` be the span of the basis vectors of floor at least `l` of the split form of `T`. The
quadric measures of a floor (`TauCeti.HyperbolicBasis.floorQuadricMeasure`) are defined with the
first hyperbolic plane of a hyperbolic basis of the middle block. For a floor `a < ϱ`, the space
`V_a` is also the orthogonal sum of the plane of `e_a` and `e*_a` and of `V_{a+1}`. As
disintegrations are unique, the quadric measures obtained from this decomposition are the same.

## Main definitions

* `TauCeti.floorPairIncl`: the basis indices of `V_a`, as the pair `e_a`, `e*_a` around those of
  `V_{a+1}`.
* `TauCeti.upperGram`: the Gram matrix of the basis vectors of floor at least `l`.

## Main results

* `TauCeti.HyperbolicBasis.floorQuadricMeasure_eq_map`: the quadric measures of floor `a < ϱ` in the
  coordinates of `e_a`, `e*_a` and `V_{a+1}`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Levels.lean`, declarations `New.Floors.PlaceData.floorIndexEnum`,
`New.Floors.PlaceData.upperGram` and `New.Floors.PlaceData.floorQuadricMeasure_castSucc_eq_map`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] {μ : Type*} {ϱ : ℕ}

/-- The basis indices of `V_a`: the pair `e_a`, `e*_a` around the indices of `V_{a+1}`. -/
def floorPairIncl (a : Fin ϱ) :
    SplitIndex 1 {i : SplitIndex ϱ μ // (a : ℕ) + 1 ≤ splitFloor i} → SplitIndex ϱ μ :=
  Sum.elim (fun _ ↦ .inl a) (Sum.elim Subtype.val fun _ ↦ .inr (.inr a))

@[simp]
theorem floorPairIncl_inl (a : Fin ϱ) (c : Fin 1) : floorPairIncl (μ := μ) a (.inl c) = .inl a :=
  (rfl)

@[simp]
theorem floorPairIncl_inr_inl (a : Fin ϱ)
    (i : {i : SplitIndex ϱ μ // (a : ℕ) + 1 ≤ splitFloor i}) :
    floorPairIncl a (.inr (.inl i)) = i := (rfl)

@[simp]
theorem floorPairIncl_inr_inr (a : Fin ϱ) (c : Fin 1) :
    floorPairIncl (μ := μ) a (.inr (.inr c)) = .inr (.inr a) := (rfl)

theorem floorPairIncl_injective (a : Fin ϱ) :
    Function.Injective (floorPairIncl (μ := μ) a) := by
  have h (c : Fin ϱ) (hc : a < c) : a ≠ c := hc.ne
  have h' (c : Fin ϱ) (hc : a < c) : c ≠ a := hc.ne'
  simpa [floorPairIncl, Function.Injective] using ⟨h, h', h⟩

/-- The indices in the range of `floorPairIncl a` are those of the basis vectors of `V_a`. -/
theorem mem_range_floorPairIncl (a : Fin ϱ) (i : SplitIndex ϱ μ) :
    i ∈ Set.range (floorPairIncl a) ↔ (a : ℕ) ≤ splitFloor i := by
  rcases i with c | j | c <;> simp [floorPairIncl, Fin.ext_iff] <;> omega

variable (T : Matrix μ μ A)

/-- The Gram matrix of the basis vectors of floor at least `l`. -/
abbrev upperGram (ϱ l : ℕ) :
    Matrix {i : SplitIndex ϱ μ // l ≤ splitFloor i} {i : SplitIndex ϱ μ // l ≤ splitFloor i} A :=
  (splitGram ϱ T).submatrix Subtype.val Subtype.val

/-- In the order `floorPairIncl a`, the split form on `V_a` is a hyperbolic plane plus the form on
`V_{a+1}`. -/
private theorem splitGram_submatrix_floorPairIncl (a : Fin ϱ) :
    (splitGram ϱ T).submatrix (floorPairIncl a) (floorPairIncl a) =
      splitGram 1 (upperGram T ϱ (a + 1)) := by
  simp [floorPairIncl, ← ext_iff, Matrix.one_apply]

variable [StarRing A] [Fintype μ] [DecidableEq μ] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) [ContinuousStar A] [PolishSpace A]
  [BorelSpace A] {T}

/-- For `a < ϱ`, the quadric measures of floor `a` can be computed with the pair `e_a`, `e*_a` as
the hyperbolic plane: they are the quadric measures of this plane plus the form on `V_{a+1}`,
extended by zero. -/
theorem HyperbolicBasis.floorQuadricMeasure_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (F : HyperbolicBasis T ι m) (hT : T.IsHermitian) (a : Fin ϱ) {u : Aˣ} (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) (β : skewAdjoint A) :
    F.floorQuadricMeasure P ϱ a β = (P.quadricMeasure (upperGram T ϱ (a + 1)) β).map
      fun x ↦ Function.extend (floorPairIncl a) x (0 : SplitIndex ϱ μ → A) := by
  have := P.isAddHaarMeasure_volume
  have h_inj := floorPairIncl_injective (μ := μ) a
  let E := (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id (floorPairIncl a)
  have hE : E.mulVec = fun x ↦ Function.extend (floorPairIncl a) x (0 : SplitIndex ϱ μ → A) := by
    funext x
    rw [← mulVec_extend_zero h_inj, one_mulVec]
  -- both sides are members of a disintegration of the Haar measure of `V_a` along the form
  have h_gram : Eᴴ * splitGram ϱ T * E = splitGram 1 (upperGram T ϱ (a + 1)) := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, splitGram_submatrix_floorPairIncl]
  have h_left : Eᴴ * E = 1 := by
    rw [← Matrix.mul_one Eᴴ, conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_one,
      Matrix.one_mul, Matrix.one_mul, submatrix_one _ h_inj]
  have hU : (upperGram T ϱ (a + 1)).IsHermitian :=
    (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).submatrix Subtype.val
  have h := (P.isDisintegration_quadricMeasure hU).map P h_gram h_left
  rw [hE, map_extend_zero_eq_floorVolume _ h_inj
    (mem_range_floorPairIncl a)] at h
  exact congrFun ((F.isDisintegration_floorQuadricMeasure P a.isLt.le hu h_mod).unique P h) β

end TauCeti
