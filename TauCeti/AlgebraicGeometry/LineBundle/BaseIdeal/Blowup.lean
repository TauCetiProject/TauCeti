/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Division

/-!
# Resolving section evaluation by blowing up the base ideal

Let `π` be the blowup of the base ideal of a family `s` of sections of a line bundle `L`, with
exceptional ideal `E`. The base ideal of the pulled-back family is `E`, an effective Cartier
ideal, so the pulled-back sections can be divided by the exceptional divisor. The quotients form
the family `InvertibleSheaf.resolvedSections` of sections of the line bundle
`InvertibleSheaf.resolvedLineBundle L s = E ⊗ π^* L`, and their nonvanishing loci cover the
blowup. These sections can therefore be used to construct a morphism to projective space.

## References

* The division by the exceptional ideal is adapted from
  `QPainleve/AlgebraicGeometry/CartierDivisor/SectionDivision.lean` and
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/Extension.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {ι : Type u} (s : ι → Γ(L.obj, ⊤))

/-- The line bundle of the resolved family on the blowup of the base ideal: the pullback of `L`
twisted by the exceptional ideal. -/
abbrev resolvedLineBundle : InvertibleSheaf (L.baseIdeal s).blowup :=
  (L.baseIdeal s).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L)

/-- The resolved family of sections of the resolved line bundle: the pulled-back sections
divided by the exceptional divisor. -/
def resolvedSections (i : ι) : Γ((L.resolvedLineBundle s).obj, ⊤) :=
  ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).divideSection
    (L.baseIdeal s).isEffectiveCartier_comap_blowupToBase
    ((L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i))
    ((baseIdeal_le_iff _ _ _).mp (L.baseIdeal_pullbackSections _ s).le i)

/-- The resolved sections map to the pulled-back sections under the inclusion of the resolved
line bundle into the pullback of `L`. -/
@[simp]
theorem idealTwistInclusion_app_resolvedSections (i : ι) :
    (((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).idealTwistInclusion
      (L.baseIdeal s).isEffectiveCartier_comap_blowupToBase).app ⊤ (L.resolvedSections s i) =
      (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i) :=
  idealTwistInclusion_app_divideSection _ _ _ _

/-- The evaluation of the resolved sections is an epimorphism onto the resolved line bundle. -/
instance epi_sectionEvaluation_resolvedSections :
    Epi ((L.resolvedLineBundle s).obj.sectionEvaluation (L.resolvedSections s)) :=
  epi_sectionEvaluation_divideSection _ _ _ (L.baseIdeal_pullbackSections _ s)

/-- The resolved sections generate the resolved line bundle everywhere. -/
theorem iSup_nonvanishingLocus_resolvedSections :
    ⨆ i, (L.resolvedLineBundle s).obj.nonvanishingLocus (L.resolvedSections s i) = ⊤ :=
  iSup_nonvanishingLocus_divideSection _ _ _ (L.baseIdeal_pullbackSections _ s)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
