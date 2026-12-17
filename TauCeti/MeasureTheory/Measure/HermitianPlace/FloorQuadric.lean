/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric

/-!
# Quadric measures of the floors

Let `A` be a place (`TauCeti.HermitianPlace`) and `h = splitGram ϱ T` the split form on
`A^{SplitIndex ϱ μ}`, with `V_b` the span of the basis vectors of floor at least `b`.
For a hyperbolic basis `F` of the middle block (`TauCeti.HyperbolicBasis`), the **quadric measure
of floor `b`** (`TauCeti.HyperbolicBasis.floorQuadricMeasure`) with skew parameter `β` is the
image of the quadric measure `TauCeti.HermitianPlace.quadricMeasure` under the matrix
`F.floorBasis ϱ b`. It is carried by the quadric `h(y, y) = δ⁻¹β` and, for `b ≤ ϱ`, by `V_b`.

## Main definitions

* `TauCeti.HyperbolicBasis.floorPairsGram`: the Gram matrix of `F.floorBasis ϱ b` after the
  first pair.
* `TauCeti.HyperbolicBasis.floorQuadricMeasure`: the quadric measure of floor `b`.

## Main results

* `TauCeti.HyperbolicBasis.ae_floorQuadricMeasure`: the quadric measure of floor `b` is carried
  by its quadric.
* `TauCeti.HyperbolicBasis.ae_floorQuadricMeasure_apply_eq_zero`: for `b ≤ ϱ` it is carried by
  `V_b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.HyperbolicBasis.floorQuadricMeasure`. grh-lean's `hyperbolicGram (FloorPairs b m) 1`
is `floorPairsGram ϱ b`, and the skew parameter of the quadric measure is explicit rather than a
default computed from `h(f_b, f_b)`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

namespace HyperbolicBasis

variable {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  {T : Matrix μ μ A} {m : ℕ} (F : HyperbolicBasis T ι m) (ϱ b : ℕ)

/-- The Gram matrix of the vectors of `F.floorBasis ϱ b` after the first pair: hyperbolic planes
for the pairs indexed by `FloorPairs ϱ b m` and the identity on `ι`
(`TauCeti.HyperbolicBasis.gram_floorBasis`). -/
abbrev floorPairsGram : Matrix (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)
    (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) A :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks 1 0 0 0)

/-- The **quadric measure of floor `b`** with skew parameter `β`: the image of the quadric
measure of `floorPairsGram ϱ b` under the matrix `F.floorBasis ϱ b`. -/
noncomputable def floorQuadricMeasure (β : skewAdjoint A) : Measure (SplitIndex ϱ μ → A) :=
  (P.quadricMeasure (floorPairsGram ϱ b (ι := ι) (m := m)) β).map (F.floorBasis ϱ b *ᵥ ·)

/-- The quadric measure of floor `b` as an image measure. -/
theorem floorQuadricMeasure_def (β : skewAdjoint A) :
    F.floorQuadricMeasure P ϱ b β =
      (P.quadricMeasure (floorPairsGram ϱ b (ι := ι) (m := m)) β).map (F.floorBasis ϱ b *ᵥ ·) :=
  (rfl)

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [Fintype ι] in
/-- The Gram matrix `floorPairsGram` is hermitian. -/
theorem isHermitian_floorPairsGram :
    (floorPairsGram ϱ b : Matrix (FloorPairs ϱ b m ⊕ ι ⊕ _) _ A).IsHermitian := by
  simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose]

/-- The quadric measure of floor `b` with parameter `β` is carried by the quadric
`h(y, y) = δ⁻¹β` of the split form. -/
theorem ae_floorQuadricMeasure [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (β : skewAdjoint A) :
    ∀ᵐ y ∂F.floorQuadricMeasure P ϱ b β, star y ⬝ᵥ splitGram ϱ T *ᵥ y = ↑P.δ⁻¹ * β := by
  have hs : MeasurableSet {y : SplitIndex ϱ μ → A | star y ⬝ᵥ splitGram ϱ T *ᵥ y = ↑P.δ⁻¹ * β} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hm : Measurable (F.floorBasis ϱ b *ᵥ · : _ → SplitIndex ϱ μ → A) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  rw [floorQuadricMeasure, ae_map_iff hm.aemeasurable hs]
  refine (P.ae_quadricMeasure β (isHermitian_floorPairsGram ϱ b)).mono fun x hx ↦ ?_
  rw [← hx, ← F.gram_floorBasis, mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-- For `b ≤ ϱ` the quadric measure of floor `b` is carried by `V_b`: the coordinates of floor
below `b` vanish. -/
theorem ae_floorQuadricMeasure_apply_eq_zero [SecondCountableTopology A] [BorelSpace A]
    [T1Space A] {b : ℕ} (hb : b ≤ ϱ) (β : skewAdjoint A) :
    ∀ᵐ y ∂F.floorQuadricMeasure P ϱ b β, ∀ i, splitFloor i < b → y i = 0 := by
  have hm : Measurable (F.floorBasis ϱ b *ᵥ · : _ → SplitIndex ϱ μ → A) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  rw [floorQuadricMeasure, ae_map_iff hm.aemeasurable]
  · refine .of_forall fun x i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have h_ne {a : Fin ϱ} (ha : (a : ℕ) < b) (c : FloorIndex ϱ b) : a ≠ c.val := by
      rintro rfl
      exact absurd c.property ha.not_ge
    have h_row : (F.floorBasis ϱ b).col j i = 0 := by
      rcases i with a | i | a
      · have := h_ne (by simpa using hi)
        rcases j with c | ((c | c) | c | c | c) | c <;> simp [-col_apply, this]
      · exact absurd hb (by simpa using hi)
      · have := h_ne (by simpa using hi)
        rcases j with c | ((c | c) | c | c | c) | c <;> simp [-col_apply, this]
    exact mul_eq_zero_of_left h_row _
  · simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurable_pi_apply i (measurableSet_singleton 0)

end HyperbolicBasis

end TauCeti
