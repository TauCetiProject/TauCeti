/-
Copyright (c) 2026 The Tau Ceti contributors and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors,
The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-!
# Restricting line bundles to copies of the projective line

The degree of a line bundle restricted to a closed subscheme identified with the projective line
is its intersection number with the composed inclusion. On any copy of the projective line,
degree at least `-1` gives vanishing first cohomology, and nonnegative degree gives global
generation.

## References

* The restriction criteria follow
  [QPainleve's projective-line cohomology](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/Cohomology.lean)
  and
  [global generation](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/ProjectiveLine/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {κ : Type u} [Field κ]

/-- The degree over `κ` of the restriction of a line bundle `M` to `E`, read on `ℙ¹_κ` through
`e`, is the intersection number of `M` with `ℙ¹_κ ⟶ E ⟶ X`. -/
lemma eulerDegree_pullback_pullback_subschemeι (I : X.IdealSheafData)
    (e : projectiveLine κ ≅ I.subscheme) (M : InvertibleSheaf X) :
    ((InvertibleSheaf.pullback e.hom).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj M)).eulerDegree κ =
      LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk M) := by
  rw [LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_comp,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {Y : Scheme.{u}} {κ : Type u} [Field κ]

/-- On a scheme identified with the projective line over `κ`, a line bundle of degree at
least `-1` has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : -1 ≤ ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ) :
    Subsingleton (Cohomology N.obj 1) := by
  have : GeometricallyConnected (projectiveLine κ ↘ Spec (.of κ)) := by
    constructor
    intro K _ y Z fst snd h
    have := GeometricallyIntegral.geometrically_isIntegral y fst snd h
    infer_instance
  have h :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      ((InvertibleSheaf.pullback e.hom).obj N) (k := κ) (by
        rw [← Scheme.genus_def, genus_eq_zero]
        omega)
  rw [InvertibleSheaf.pullback_obj_obj] at h
  let : Y.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 1).toEquiv.subsingleton_congr.mp h

/-- On a scheme identified with the projective line over `κ`, a line bundle of nonnegative
degree is globally generated. -/
theorem isGloballyGenerated_of_iso (e : projectiveLine κ ≅ Y) (N : InvertibleSheaf Y)
    (hN : 0 ≤ ((InvertibleSheaf.pullback e.hom).obj N).eulerDegree κ) :
    N.IsGloballyGenerated := by
  have h := (isGloballyGenerated_of_nonneg_eulerDegree κ _ hN).pullback e.inv
  apply (InvertibleSheaf.isGloballyGenerated_iff_of_iso
    ((SheafOfModules.isInvertible Y).ι.mapIso
      ((InvertibleSheaf.pullbackEquiv e).unitIso.app N).symm)).mp
  simpa only [CategoryTheory.Functor.comp_obj, InvertibleSheaf.pullbackEquiv_functor,
    InvertibleSheaf.pullbackEquiv_inverse] using h

end TauCeti.AlgebraicGeometry.projectiveLine
