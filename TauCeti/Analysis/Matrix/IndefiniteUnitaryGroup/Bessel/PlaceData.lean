/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.LowerFloorMeasure
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Place data and the measures of the floors

Let `A` be a place (`TauCeti.HermitianPlace`), `T` a hermitian matrix on `κ ⊕ Unit`, and `G` the
unitary group of the split form `h = splitGram ϱ T` on `A^{BesselIndex ϱ κ}`, with the frame
`f = (e_0, …, e_{ϱ-1}, z)` (`TauCeti.besselFrame`). Let `G_l = TauCeti.floorFixingSubgroup ϱ T l`
be the fixer of the basis vectors of floor below `l`, `H = G_{ϱ+1}` and `U = TauCeti.besselU ϱ T`.

A **place datum** (`TauCeti.PlaceData`) consists of a hyperbolic basis of the middle block, a
measure `θ_top` of the top floor `G_ϱ`, a measure `μ_H` of `H`, a level, a set of close pairs of
vectors, a compact set `K` of `G` and a set of positions. This file uses only the hyperbolic basis
and the two measures, to build the measures of the floors. The other data are carried for the
later steps of the construction at one place: the level is a self-adjoint unit, the close pairs
form an open neighbourhood of `(0, 0)` with compact closure, the box `K` is compact with
`μ_H{h | h g ∈ U K} ≤ 1` for every `g`, and the positions form a measurable set. The structure
asks nothing more of them. The condition on `θ_top` is that its
image under `σ ↦ σ⁻¹ z` (`TauCeti.frameOrbitPoint`, measurable by
`TauCeti.measurable_frameOrbitPoint`) is the quadric measure of the top floor, that is
the one on the quadric `h(y, y) = h(z, z)` of the span of the middle block. The measure
`TauCeti.HyperbolicBasis.floorQuadricMeasure` with skew parameter `β` lives on `h(y, y) = δ⁻¹β`,
so the parameter of the quadric through `f_b` is `β = δ h(f_b, f_b)`
(`TauCeti.HermitianPlace.frameSkew`): this is `δ h(z, z)` on the top floor, and `0` on the floors
`b < ϱ`.

From these data one gets a measure `θ_l` on `G_l` for every floor `l`
(`TauCeti.PlaceData.floorMeasure`): the measure `TauCeti.HermitianPlace.lowerFloorMeasure` for
`l < ϱ`, then `θ_ϱ = θ_top` and `θ_{ϱ+1} = μ_H`, and the unit mass at `1` for `l ≥ ϱ + 2`.

## Main definitions

* `TauCeti.HermitianPlace.frameSkew`: the skew element `δ h(f_b, f_b)`.
* `TauCeti.PlaceData`: place data.
* `TauCeti.PlaceData.floorMeasure`: the measure `θ_l` of floor `l`.

## Main results

* `TauCeti.PlaceData.floorMeasure_of_lt`, `TauCeti.PlaceData.floorMeasure_top`,
  `TauCeti.PlaceData.floorMeasure_succ_top`, `TauCeti.PlaceData.floorMeasure_of_gt`: the measure
  `θ_l` on each floor.
* `TauCeti.measurable_frameOrbitPoint`: `σ ↦ σ⁻¹ f_b` is measurable.
* `TauCeti.PlaceData.isUnit_gram`: the matrix `T` of a place datum is invertible.
* `TauCeti.PlaceData.measureH_ne_zero`: the measure `μ_H` is nonzero.
* `TauCeti.PlaceData.ae_floorMeasure_mem_floorFixingSubgroup`: `θ_l` is carried by `G_l`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/New/Spanning/Frames/Levels.lean`, declarations `New.Floors.PlaceData`,
`New.Floors.PlaceData.floorMeasure` and `New.Floors.PlaceData.ae_floorMeasure_mem`, and
`grh/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`, declaration
`New.Floors.FloorGroups.orbitPoint`. The conjunctions among the fields of grh-lean's structure are
separate fields here, and the condition on `det T`, a field of grh-lean's hyperbolic bases, is a
field of the place datum.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal MeasureTheory Pointwise

namespace TauCeti

/-! ### The frame vectors and their quadrics -/

/-- The vector `σ⁻¹ f_b` of a frame vector `f_b` is measurable in `σ`. -/
@[fun_prop]
theorem measurable_frameOrbitPoint {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [MeasurableSpace R] [SecondCountableTopology R] [BorelSpace R] {ϱ : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ T))] (b : Fin (ϱ + 1)) :
    Measurable (frameOrbitPoint (T := T) b) :=
  (continuous_frameOrbitPoint b).measurable

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

namespace HermitianPlace

variable (P : HermitianPlace A) (hT : T.IsHermitian)

/-- The skew element `β = δ h(f_b, f_b)` for a vector `f_b` of the frame `(e_0, …, e_{ϱ-1}, z)`:
the quadric `h(y, y) = δ⁻¹β` is the one through `f_b`. -/
def frameSkew (b : Fin (ϱ + 1)) : skewAdjoint A :=
  ⟨P.δ * splitGram ϱ T (besselFrame b) (besselFrame b), by
    rw [← smul_eq_mul]
    exact (show IsSelfAdjoint (splitGram ϱ T (besselFrame b) (besselFrame b)) from
      (isHermitian_hyperbolicGram hT).apply _ _).smul_mem_skewAdjoint
      (skewAdjoint.mem_iff.mpr P.star_δ)⟩

@[simp]
theorem coe_frameSkew (b : Fin (ϱ + 1)) :
    (P.frameSkew hT b : A) = P.δ * splitGram ϱ T (besselFrame b) (besselFrame b) := (rfl)

/-- On a floor `b < ϱ` the frame vector `e_b` is isotropic and the skew element is `0`. -/
@[simp]
theorem frameSkew_castSucc (b : Fin ϱ) : P.frameSkew hT b.castSucc = 0 := by
  ext
  simp

/-- On the top floor the skew element is `δ h(z, z)`. -/
theorem coe_frameSkew_last :
    (P.frameSkew hT (Fin.last ϱ) : A) = P.δ * T (.inr ()) (.inr ()) := by
  simp

end HermitianPlace

/-! ### Place data -/

variable [Fintype κ] [DecidableEq κ]

/-- A **place datum** for the unitary group `G` of the split form of a hermitian `T`, at the place
`P`: a hyperbolic basis of the middle block with `m` further pairs and orthonormal part indexed by
`ι`, where `det T` has modulus `1`; a measure of the top floor and a measure of
`H = besselH ϱ T`; the level, a unit; a set of close pairs of vectors; a compact set `K` of `G`,
the box; and a set of positions in `G`. -/
structure PlaceData (P : HermitianPlace A) (ϱ : ℕ) (hT : T.IsHermitian) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (m : ℕ) extends HyperbolicBasis T ι m where
  /-- The determinant of `T` is a unit of modulus `1`. -/
  exists_det_eq : ∃ u : Aˣ, T.det = u ∧ distribHaarChar A u = 1
  /-- The measure `θ_top` of the top floor. -/
  topFloorMeasure : Measure (unitaryGroupOf (splitGram ϱ T))
  /-- `θ_top` is s-finite. -/
  [sFinite_topFloorMeasure : SFinite topFloorMeasure]
  /-- `θ_top` is carried by the fixer `G_ϱ` of the hyperbolic pairs. -/
  ae_topFloorMeasure_mem_floorFixingSubgroup : ∀ᵐ σ ∂topFloorMeasure, σ ∈ floorFixingSubgroup ϱ T ϱ
  /-- The image of `θ_top` under `σ ↦ σ⁻¹ z` is the quadric measure of the top floor, the one of
  the quadric `h(y, y) = h(z, z)`. -/
  map_topFloorMeasure : topFloorMeasure.map (frameOrbitPoint (Fin.last ϱ)) =
    toHyperbolicBasis.floorQuadricMeasure P ϱ ϱ (P.frameSkew hT (Fin.last ϱ))
  /-- The measure `μ_H` of `H`. -/
  measureH : Measure (unitaryGroupOf (splitGram ϱ T))
  /-- `μ_H` is s-finite. -/
  [sFinite_measureH : SFinite measureH]
  /-- `μ_H` is not zero. -/
  [neZero_measureH : NeZero measureH]
  /-- `μ_H` is carried by `H`. -/
  ae_measureH_mem_besselH : ∀ᵐ h ∂measureH, h ∈ besselH ϱ T
  /-- `μ_H` is invariant under right translation by `H`. -/
  map_mul_right_measureH : ∀ s ∈ besselH ϱ T, measureH.map (· * s) = measureH
  /-- The level, a unit. -/
  level : Aˣ
  /-- The level is fixed by the involution. -/
  star_level : star (level : A) = level
  /-- The set of close pairs of vectors. -/
  closePairs : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))
  /-- The set of close pairs is open. -/
  isOpen_closePairs : IsOpen closePairs
  /-- The pair `(0, 0)` is close. -/
  zero_mem_closePairs : 0 ∈ closePairs
  /-- The set of close pairs has compact closure. -/
  isCompact_closure_closePairs : IsCompact (closure closePairs)
  /-- The box `K`. -/
  box : Set (unitaryGroupOf (splitGram ϱ T))
  /-- The box is compact. -/
  isCompact_box : IsCompact box
  /-- For every `g`, the `h` with `h g ∈ U K` have mass at most `1` for `μ_H`. -/
  measureH_setOf_mul_mem_le_one : ∀ g : unitaryGroupOf (splitGram ϱ T),
    measureH {h | h * g ∈ (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) * box} ≤ 1
  /-- A set of positions in `G`. -/
  positions : Set (unitaryGroupOf (splitGram ϱ T))
  /-- The set of positions is measurable. -/
  measurableSet_positions : MeasurableSet positions

namespace PlaceData

attribute [instance] sFinite_topFloorMeasure sFinite_measureH neZero_measureH

variable {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} (F : PlaceData P ϱ hT ι m) {l : ℕ}

include F in
/-- The matrix `T` of a place datum is invertible: its determinant is a unit. -/
theorem isUnit_gram : IsUnit T := by
  obtain ⟨u, hu, -⟩ := F.exists_det_eq
  exact (isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit)

/-- The measure `μ_H` of a place datum is nonzero. -/
@[simp]
theorem measureH_ne_zero : F.measureH ≠ 0 := NeZero.ne _

/-! ### The measures of the floors -/

/-- The measure `θ_l` of floor `l`, on the fixer `G_l` of the basis vectors of floor below `l`: the
measure `TauCeti.HermitianPlace.lowerFloorMeasure` for `l < ϱ`, the measure `θ_top` for `l = ϱ`,
the measure `μ_H` for `l = ϱ + 1`, and the unit mass at `1` for higher floors. -/
noncomputable def floorMeasure (l : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  if h : l < ϱ then P.lowerFloorMeasure hT ⟨l, h⟩
  else if l = ϱ then F.topFloorMeasure
  else if l = ϱ + 1 then F.measureH
  else .dirac 1

/-- `θ_l` for `l < ϱ`. -/
theorem floorMeasure_of_lt (h : l < ϱ) : F.floorMeasure l = P.lowerFloorMeasure hT ⟨l, h⟩ := by
  simp [floorMeasure, h]

/-- `θ_ϱ = θ_top`. -/
@[simp]
theorem floorMeasure_top : F.floorMeasure ϱ = F.topFloorMeasure := by
  simp [floorMeasure]

/-- `θ_{ϱ+1} = μ_H`. -/
@[simp]
theorem floorMeasure_succ_top : F.floorMeasure (ϱ + 1) = F.measureH := by
  simp [floorMeasure]

/-- `θ_l` is the unit mass at `1` for `l ≥ ϱ + 2`. -/
theorem floorMeasure_of_gt (h : ϱ + 1 < l) : F.floorMeasure l = .dirac 1 := by
  have h1 : ¬ l < ϱ := by omega
  simp [floorMeasure, h1, h.ne', show l ≠ ϱ by omega]

/-- Every floor measure is s-finite. -/
instance [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A] (l : ℕ) :
    SFinite (F.floorMeasure l) := by
  have := P.sigmaFinite_volume
  unfold floorMeasure
  split_ifs <;> infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The measure `θ_l` is carried by the fixer `G_l` of the basis vectors of floor below `l`. -/
theorem ae_floorMeasure_mem_floorFixingSubgroup (l : ℕ) :
    ∀ᵐ σ ∂F.floorMeasure l, σ ∈ floorFixingSubgroup ϱ T l := by
  unfold floorMeasure
  split_ifs with h h h
  · exact P.ae_lowerFloorMeasure_mem_floorFixingSubgroup hT ⟨l, h⟩
  · exact h ▸ F.ae_topFloorMeasure_mem_floorFixingSubgroup
  · exact h ▸ F.ae_measureH_mem_besselH
  · exact (ae_dirac_iff (measurableSet_floorFixingSubgroup T l)).2
      (floorFixingSubgroup ϱ T l).one_mem

end PlaceData

end TauCeti
