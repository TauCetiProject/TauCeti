/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric.Finite
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Quadric measures of the floors

Let `A` be a place (`TauCeti.HermitianPlace`) and `h = splitGram ϱ T` the split form on
`A^{SplitIndex ϱ μ}`, with `V_b` the span of the basis vectors of floor at least `b`.
For a hyperbolic basis `F` of the middle block (`TauCeti.HyperbolicBasis`), the **quadric measure
of floor `b`** (`TauCeti.HyperbolicBasis.floorQuadricMeasure`) with skew parameter `β` is the
image of the quadric measure `TauCeti.HermitianPlace.quadricMeasure` under the matrix
`F.floorBasis ϱ b`. It is carried by the quadric `h(y, y) = δ⁻¹β` and, for `b ≤ ϱ`, by `V_b`, so
by the quadric of floor `b` with norm `δ⁻¹β` (`TauCeti.floorQuadric`).

## Main definitions

* `TauCeti.HyperbolicBasis.floorQuadricMeasure`: the quadric measure of floor `b`.

## Main results

* `TauCeti.HyperbolicBasis.star_floorBasis_mulVec_quadricChart_dotProduct_splitGram_mulVec`: the
  points of the quadric of floor `b` whose first parameter is a unit have `h(y, y) = δ⁻¹β`.
* `TauCeti.HyperbolicBasis.floorBasis_mulVec_quadricChart_mem`: at a finite place, the point with
  integral parameters, the first of them a unit of `O`, is integral, for an integral basis and an
  integral `β`.
* `TauCeti.HyperbolicBasis.ae_floorQuadricMeasure`: the quadric measure of floor `b` is carried
  by its quadric.
* `TauCeti.HyperbolicBasis.floorQuadricMeasure_ne_zero`: it is nonzero.
* `TauCeti.HyperbolicBasis.ae_floorQuadricMeasure_apply_eq_zero`: for `b ≤ ϱ` it is carried by
  `V_b`, and so by the quadric of floor `b` (`TauCeti.HyperbolicBasis.ae_mem_floorQuadric`).

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.HyperbolicBasis.floorQuadricMeasure`. grh-lean's `hyperbolicGram (FloorPairs b m) 1`
is `hyperbolicGram (FloorPairs ϱ b m) 1` here, and the skew parameter of the quadric measure is
explicit rather than a default computed from `h(f_b, f_b)`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

namespace HyperbolicBasis

variable {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  {T : Matrix μ μ A} {m : ℕ} (F : HyperbolicBasis T ι m) (ϱ b : ℕ)

/-- The **quadric measure of floor `b`** with skew parameter `β`: the image under the matrix
`F.floorBasis ϱ b` of the quadric measure for the Gram matrix of its columns after the first pair
(`TauCeti.HyperbolicBasis.gram_floorBasis`). -/
noncomputable def floorQuadricMeasure (β : skewAdjoint A) : Measure (SplitIndex ϱ μ → A) :=
  (P.quadricMeasure (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)) β).map
    (F.floorBasis ϱ b *ᵥ ·)

/-- The quadric measure of floor `b` as an image measure. -/
theorem floorQuadricMeasure_def (β : skewAdjoint A) :
    F.floorQuadricMeasure P ϱ b β =
      (P.quadricMeasure (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)) β).map
        (F.floorBasis ϱ b *ᵥ ·) := (rfl)

/-- The point `v` of the quadric of floor `b` with parameters `p` has `h(v, v) = δ⁻¹ β`, when the
first coordinate of `p` is a unit. -/
theorem star_floorBasis_mulVec_quadricChart_dotProduct_splitGram_mulVec
    (β : skewAdjoint A) {p : A × (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m → A) × skewAdjoint A}
    (hp : IsUnit p.1) :
    star (F.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) ⬝ᵥ
      splitGram ϱ T *ᵥ
        (F.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) =
      ↑P.δ⁻¹ * β := by
  rw [← P.star_quadricChart_dotProduct_splitGram_mulVec β
    (isHermitian_hyperbolicGram isHermitian_one) hp, ← F.gram_floorBasis b,
    star_dotProduct_conjTranspose_mul_mul_mulVec]

variable {P} in
/-- At a finite place, the point of the quadric of floor `b` with integral parameters, the first of
them a unit of `O`, is integral, for an integral hyperbolic basis and an integral `β`. -/
theorem floorBasis_mulVec_quadricChart_mem {O : Subring A} (hP : P.IsFinitePlace O)
    (hF : ∀ i j, F.basisMatrix i j ∈ O) {β : skewAdjoint A} (hβ : (β : A) ∈ O)
    {p : A × (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m → A) × skewAdjoint A} (ht : p.1 ∈ O)
    (ht' : Ring.inverse p.1 ∈ O) (hw : ∀ i, p.2.1 i ∈ O) (ha : (p.2.2 : A) ∈ O)
    (i : SplitIndex ϱ μ) :
    (F.floorBasis ϱ b *ᵥ P.quadricChart (hyperbolicGram _ (1 : Matrix ι ι A)) β p) i ∈ O :=
  Matrix.mulVec_apply_mem (F.floorBasis_mem hF b)
    (hP.quadricChart_mem (hyperbolicGram_mem_matrix (one_mem _)) hβ ht ht' hw ha) i

/-- The quadric measure of floor `b` with parameter `β` is carried by the quadric
`h(y, y) = δ⁻¹β` of the split form. -/
theorem ae_floorQuadricMeasure [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (β : skewAdjoint A) :
    ∀ᵐ y ∂F.floorQuadricMeasure P ϱ b β, star y ⬝ᵥ splitGram ϱ T *ᵥ y = ↑P.δ⁻¹ * β := by
  have hs : MeasurableSet {y : SplitIndex ϱ μ → A | star y ⬝ᵥ splitGram ϱ T *ᵥ y = ↑P.δ⁻¹ * β} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [floorQuadricMeasure, ae_map_iff (by fun_prop) hs]
  refine (P.ae_quadricMeasure β (isHermitian_hyperbolicGram isHermitian_one)).mono fun x hx ↦ ?_
  rw [← hx, ← F.gram_floorBasis, star_dotProduct_conjTranspose_mul_mul_mulVec]

/-- The quadric measure of floor `b` is nonzero. -/
@[simp]
theorem floorQuadricMeasure_ne_zero [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (β : skewAdjoint A) : F.floorQuadricMeasure P ϱ b β ≠ 0 := by
  rw [floorQuadricMeasure_def, Ne, Measure.map_eq_zero_iff (by fun_prop)]
  exact P.quadricMeasure_ne_zero _ β

/-- For `b ≤ ϱ` the quadric measure of floor `b` is carried by `V_b`: the coordinates of floor
below `b` vanish. -/
theorem ae_floorQuadricMeasure_apply_eq_zero [SecondCountableTopology A] [BorelSpace A]
    [T1Space A] {b : ℕ} (hb : b ≤ ϱ) (β : skewAdjoint A) :
    ∀ᵐ y ∂F.floorQuadricMeasure P ϱ b β, ∀ i, splitFloor i < b → y i = 0 := by
  rw [floorQuadricMeasure, ae_map_iff (by fun_prop)]
  · exact .of_forall fun x _ hi ↦ F.floorBasis_mulVec_apply_eq_zero hb x hi
  · simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurable_pi_apply i (measurableSet_singleton 0)

/-- For `b ≤ ϱ` the quadric measure of floor `b` with parameter `β` is carried by the quadric of
floor `b` with norm `δ⁻¹β`. -/
theorem ae_mem_floorQuadric [ContinuousStar A] [PolishSpace A] [BorelSpace A] {b : ℕ}
    (hb : b ≤ ϱ) (β : skewAdjoint A) :
    ∀ᵐ y ∂F.floorQuadricMeasure P ϱ b β, y ∈ floorQuadric ϱ b T (↑P.δ⁻¹ * β) :=
  ((F.ae_floorQuadricMeasure_apply_eq_zero P ϱ hb β).and (F.ae_floorQuadricMeasure P ϱ b β)).mono
    fun _ h ↦ mem_floorQuadric.2 h

end HyperbolicBasis

end TauCeti
