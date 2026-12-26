/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.QuadraticForm.Isometry

/-!
# Quadratic maps on projective modules

A quadratic map on a projective module `M` is a retract, by isometries, of a quadratic map on the
free module `M →₀ R`. This reduces statements about quadratic maps on projective modules to free
modules, where every quadratic map comes from a bilinear map.

## Main results

* `QuadraticMap.exists_isometry_comp_eq_id_of_projective`: isometries `Q → Q' → Q` with composite
  the identity, for some quadratic map `Q'` on `M →₀ R`.
-/

public section

namespace QuadraticMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **A quadratic map on a projective module is a retract of a quadratic map on a free module**:
there are isometries `Q → Q' → Q` with composite the identity, for some quadratic map `Q'` on
`M →₀ R`. -/
theorem exists_isometry_comp_eq_id_of_projective [Module.Projective R M]
    (Q : QuadraticMap R M N) :
    ∃ (Q' : QuadraticMap R (M →₀ R) N) (i : Q →qᵢ Q') (s : Q' →qᵢ Q),
      s.comp i = Isometry.id Q := by
  -- `M` is a retract of `M →₀ R`; pulling `Q` back along the retraction makes both maps isometries.
  obtain ⟨g, hg⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  exact ⟨Q.comp (Finsupp.linearCombination R id),
    ⟨g, fun m ↦ congrArg Q (LinearMap.congr_fun hg m)⟩, ⟨_, fun _ ↦ rfl⟩,
    Isometry.ext (LinearMap.congr_fun hg)⟩

end QuadraticMap
