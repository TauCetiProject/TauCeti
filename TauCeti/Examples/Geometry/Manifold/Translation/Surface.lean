/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Translation.Area
public import TauCeti.Geometry.Manifold.Translation.Covolume

/-!
# Checks for translation surfaces

The flat torus `ℂ / L` of a lattice `L`, for instance `L = ℤ + iℤ`, is a translation surface without
cone points. With one marked point it is a translation surface with one cone point, of cone
angle `2 * π`. In both cases the flat area is the covolume of `L`.

In a cone chart `φ` at the marked point onto a disc of radius `R`, the part `|φ| < r` has area
`π * r ^ 2` for `0 ≤ r ≤ R`, and area `π * R ^ 2` for `r ≥ R`. Translation charts do not see atoms
at the cone points, so the flat area is unique only among the measures for which the cone points
are null.
-/

public section

open MeasureTheory Set

namespace TauCeti.Examples.TranslationSurface

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The flat torus `ℂ / L`, as a translation surface without cone points. -/
noncomputable def torus : TranslationSurface (AddAction.orbitRel.Quotient L ℂ) :=
  .ofMarkedPoints ∅ Set.finite_empty

/-- The flat torus is `ℂ / L` with no marked points. -/
theorem torus_def : torus L = .ofMarkedPoints ∅ Set.finite_empty := (rfl)

/-- The flat torus has no cone points. -/
theorem conePoints_torus : (torus L).conePoints = ∅ := by
  simp [torus]

/-- The flat torus `ℂ / L` with one marked point. -/
noncomputable def markedTorus (p : AddAction.orbitRel.Quotient L ℂ) :
    TranslationSurface (AddAction.orbitRel.Quotient L ℂ) :=
  .ofMarkedPoints {p} (Set.finite_singleton p)

/-- The marked torus is `ℂ / L` with the marked point `p`. -/
theorem markedTorus_def (p : AddAction.orbitRel.Quotient L ℂ) :
    markedTorus L p = .ofMarkedPoints {p} (Set.finite_singleton p) := (rfl)

/-- The marked point is the only cone point of the marked torus. -/
theorem conePoints_markedTorus (p : AddAction.orbitRel.Quotient L ℂ) :
    (markedTorus L p).conePoints = {p} := by
  simp [markedTorus]

/-- The marked point of the marked torus has cone angle `2 * π`. -/
theorem coneAngle_markedTorus (p : AddAction.orbitRel.Quotient L ℂ)
    (q : (markedTorus L p).conePoints) : (markedTorus L p).coneAngle q = 2 * Real.pi :=
  TranslationSurface.coneAngle_ofMarkedPoints _ _ q

section Area

variable [MeasurableSpace (AddAction.orbitRel.Quotient L ℂ)]
  [BorelSpace (AddAction.orbitRel.Quotient L ℂ)]

/-- The flat torus `ℂ / L` has area the covolume of `L`. -/
theorem area_torus_univ :
    (torus L).area univ = ENNReal.ofReal (ZLattice.covolume L) := by
  rw [torus, TranslationSurface.area_ofMarkedPoints, smulGroupoidMeasure_quotient_univ]

/-- Marking a point does not change the area of the flat torus. -/
theorem area_markedTorus (p : AddAction.orbitRel.Quotient L ℂ) :
    (markedTorus L p).area = (torus L).area := by
  rw [markedTorus, torus, TranslationSurface.area_ofMarkedPoints,
    TranslationSurface.area_ofMarkedPoints]

/-- About the marked point of the marked torus, the part `|φ| < r` of a cone chart onto the disc
of radius `R` has area `π * r ^ 2` for `0 ≤ r ≤ R`. -/
theorem area_markedTorus_setOf_norm_lt (p : AddAction.orbitRel.Quotient L ℂ)
    {φ : OpenPartialHomeomorph (AddAction.orbitRel.Quotient L ℂ) ℂ}
    (hφ : IsConeChart (markedTorus L p).conePoints 1 p φ) {r R : ℝ}
    (hR : φ.target = Metric.ball 0 R) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (markedTorus L p).area {x ∈ φ.source | ‖φ x‖ < r} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  simpa using TranslationSurface.area_setOf_norm_lt_of_isConeChart hφ hR hr hrR

/-- For `r > R` the formula `π * r ^ 2` is wrong: the part `|φ| < r` of a cone chart onto the disc
of radius `R` is then the whole source, of area `π * R ^ 2`. -/
theorem area_markedTorus_setOf_norm_lt_of_ge (p : AddAction.orbitRel.Quotient L ℂ)
    {φ : OpenPartialHomeomorph (AddAction.orbitRel.Quotient L ℂ) ℂ}
    (hφ : IsConeChart (markedTorus L p).conePoints 1 p φ) {r R : ℝ}
    (hR : φ.target = Metric.ball 0 R) (hrR : R ≤ r) :
    (markedTorus L p).area {x ∈ φ.source | ‖φ x‖ < r} = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hR₀ : 0 < R := by simpa [hR, hφ.map_center] using φ.map_source hφ.mem_source
  rw [← area_markedTorus_setOf_norm_lt L p hφ hR hR₀.le le_rfl]
  congr 1
  ext x
  refine and_congr_right fun hx ↦ ?_
  have : ‖φ x‖ < R := by simpa [hR] using φ.map_source hx
  exact iff_of_true (this.trans_le hrR) this

/-- The condition that the cone points are null is needed for the uniqueness of the flat area: the
flat area with an atom added at a cone point is another finite measure that every translation chart
of the maximal atlas carries to Lebesgue measure. -/
theorem exists_ne_area_of_mem_conePoints {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (T : TranslationSurface X)
    {p : X} (hp : p ∈ T.conePoints) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν ≠ T.area ∧
      ∀ e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ,
        letI φ := e.liftOpenEmbedding T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal
        (ν.restrict φ.source).map φ = volume.restrict φ.target := by
  classical
  refine ⟨T.area + Measure.dirac p, inferInstance, fun h ↦ ?_, fun e he ↦ ?_⟩
  · simpa using congrArg (· {p}) h
  · have hpe : p ∉ (e.liftOpenEmbedding
        T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source := by
      rintro ⟨q, -, rfl⟩
      exact q.property hp
    rw [Measure.restrict_add, restrict_dirac' (OpenPartialHomeomorph.open_source _).measurableSet,
      ite_eq_right hpe, add_zero, T.map_restrict_area he]

end Area

end TauCeti.Examples.TranslationSurface
