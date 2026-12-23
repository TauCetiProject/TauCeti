/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary

/-!
# The Banach realization of fractional boundary spaces

For a boundary measure `σ`, the boundary energy of order `s` is the
Slobodeckij energy of order `s - 1 / p` with respect to `σ`.  This file uses that identity to
realize `W^{s,p}(∂Ω)` as the existing closed-graph space `FractionalSobolev`.  The realization
inherits its normed-space and complete-space structures, and its `Lᵖ` image is exactly
`boundarySobolevSet`.

This formulation keeps the boundary space a genuine Banach space while leaving the geometric
estimates for Lipschitz charts to the boundary-domain files.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F]

section BoundarySpace

variable {Ω : Set F} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Banach realization of `W^{s,p}(∂Ω)`.

Its underlying `Lᵖ` class is the boundary value, and its graph component records the
Slobodeckij difference field for the shifted order `s - 1 / p`. -/
abbrev BoundarySobolev (Ω : Set F) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  FractionalSobolev ℝ ℝ (boundaryMeasure Ω) (s - 1 / p.toReal) p

namespace BoundarySobolev

/-- The continuous inclusion of the boundary space into its `Lᵖ` space. -/
abbrev toLp : BoundarySobolev Ω s p →L[ℝ] Lp ℝ p (boundaryMeasure Ω) :=
  FractionalSobolev.toLp ℝ ℝ (boundaryMeasure Ω) (s - 1 / p.toReal) p

theorem mem_range_toLp_iff [SFinite (boundaryMeasure Ω)] (hp : p ≠ ∞)
    {g : Lp ℝ p (boundaryMeasure Ω)} :
    g ∈ LinearMap.range (toLp (Ω := Ω) (s := s) (p := p)).toLinearMap ↔
      g ∈ boundarySobolevSet Ω s p := by
  rw [mem_boundarySobolevSet_iff]
  rw [show LinearMap.range (toLp (Ω := Ω) (s := s) (p := p)).toLinearMap =
      LinearMap.range
        (FractionalSobolev.toLp ℝ ℝ (boundaryMeasure Ω) (s - 1 / p.toReal) p).toLinearMap
    from rfl]
  rw [FractionalSobolev.mem_range_toLp_iff hp]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [boundaryEnergy_eq_slobodeckijEnergy (Ω := Ω)
    (s := s) (g := (g : F → ℝ)) hp0 hp (Lp.aestronglyMeasurable g)]
  exact lt_top_iff_ne_top

theorem norm_eq [SFinite (boundaryMeasure Ω)] (hp : p ≠ ∞)
    (u : BoundarySobolev Ω s p) :
    ‖u‖ = ‖toLp (Ω := Ω) (s := s) (p := p) u‖ +
      (boundaryEnergy Ω s p (toLp (Ω := Ω) (s := s) (p := p) u) ^
        (1 / p.toReal)).toReal := by
  rw [show toLp (Ω := Ω) (s := s) (p := p) u =
      FractionalSobolev.toLp ℝ ℝ (boundaryMeasure Ω) (s - 1 / p.toReal) p u from rfl,
    FractionalSobolev.norm_eq hp u]
  congr 2
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [boundaryEnergy_eq_slobodeckijEnergy (Ω := Ω) (s := s)
    (g := (FractionalSobolev.toLp ℝ ℝ (boundaryMeasure Ω) (s - 1 / p.toReal) p u : F → ℝ))
    hp0 hp
    (Lp.aestronglyMeasurable _)]

end BoundarySobolev

end BoundarySpace

end TauCeti
