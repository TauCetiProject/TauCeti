/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Cohomology of line bundles on the projective line

On a scheme isomorphic to the projective line, a line bundle of degree at least `-1` has
vanishing first cohomology, and a line bundle of negative degree has no nonzero global sections.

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
  let := overOfIso e
  have := isOver_hom_of_iso e
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 1).toEquiv.subsingleton_congr.mp h

/-- On a scheme identified with the projective line over `κ`, a line bundle of negative degree
has no nonzero global sections. -/
theorem subsingleton_sections_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ < 0) :
    Subsingleton Γ(N.obj, ⊤) := by
  let P := (InvertibleSheaf.pullback e.hom).obj N
  obtain ⟨t⟩ := (nonempty_iso_twistingSheaf_iff κ P (P.eulerDegree κ)).mpr rfl
  have h := (Scheme.Modules.subsingleton_cohomology_congr t 0).mpr
    (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hN
      (Pi.basisFun κ (Fin 2)))
  rw [InvertibleSheaf.pullback_obj_obj] at h
  let := overOfIso e
  have := isOver_hom_of_iso e
  let c := (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 0).toEquiv.trans
    (cohomologyZeroEquiv N.obj).toEquiv
  exact c.subsingleton_congr.mp h

end TauCeti.AlgebraicGeometry.projectiveLine
