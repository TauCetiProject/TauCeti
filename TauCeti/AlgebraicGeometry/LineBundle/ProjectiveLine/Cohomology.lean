/-
Copyright (c) 2026 The Tau Ceti contributors and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors,
The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Cohomology of line bundles on the projective line

A line bundle of degree at least `-1` on a scheme isomorphic to the projective line has
vanishing first cohomology.

## References

* Adapted from
  [QPainleve's projective-line cohomology](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/Cohomology.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable {Y : Scheme.{u}} {κ : Type u} [Field κ]

/-- On a scheme identified with the projective line over `κ`, a line bundle of degree at
least `-1` has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : -1 ≤ ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ) :
    Subsingleton (Cohomology N.obj 1) := by
  have h :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      ((InvertibleSheaf.pullback e.hom).obj N) (k := κ) (by
        rw [← Scheme.genus_def, genus_eq_zero]
        omega)
  rw [InvertibleSheaf.pullback_obj_obj] at h
  let : Y.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 1).toEquiv.subsingleton_congr.mp h

end TauCeti.AlgebraicGeometry.projectiveLine
