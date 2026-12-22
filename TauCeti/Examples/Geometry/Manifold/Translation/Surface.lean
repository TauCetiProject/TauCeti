/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Translation.Surface

/-!
# Checks for translation surfaces

The flat torus `ℂ / L` of a lattice `L`, for instance `L = ℤ + iℤ`, is a translation surface without
cone points. With one marked point it is a translation surface with one cone point, of cone
angle `2 * π`.
-/

public section

namespace TauCeti.Examples.TranslationSurface

variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

/-- The charts of `ℂ / L` form a translation atlas. -/
instance hasGroupoid_torus :
    HasGroupoid (AddAction.orbitRel.Quotient L ℂ) (translationGroupoid ℂ) :=
  hasGroupoid_translationGroupoid_quotient L fun l ↦ ⟨l, fun _ ↦ rfl⟩

variable [IsZLattice ℝ L]

/-- The flat torus `ℂ / L`, as a translation surface without cone points. -/
noncomputable def torus : TranslationSurface (AddAction.orbitRel.Quotient L ℂ) :=
  .ofMarkedPoints ∅ Set.finite_empty

/-- The flat torus has no cone points. -/
theorem conePoints_torus : (torus L).conePoints = ∅ := by
  simp [torus]

/-- The flat torus `ℂ / L` with one marked point. -/
noncomputable def markedTorus (p : AddAction.orbitRel.Quotient L ℂ) :
    TranslationSurface (AddAction.orbitRel.Quotient L ℂ) :=
  .ofMarkedPoints {p} (Set.finite_singleton p)

/-- The marked point is the only cone point of the marked torus. -/
theorem conePoints_markedTorus (p : AddAction.orbitRel.Quotient L ℂ) :
    (markedTorus L p).conePoints = {p} := by
  simp [markedTorus]

/-- The marked point of the marked torus has cone angle `2 * π`. -/
theorem coneAngle_markedTorus (p : AddAction.orbitRel.Quotient L ℂ)
    (q : (markedTorus L p).conePoints) : (markedTorus L p).coneAngle q = 2 * Real.pi :=
  TranslationSurface.coneAngle_ofMarkedPoints _ _ q

end TauCeti.Examples.TranslationSurface
