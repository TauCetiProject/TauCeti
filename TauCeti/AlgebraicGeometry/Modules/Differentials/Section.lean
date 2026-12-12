/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

/-!
# The conormal sheaf of a section

Let `X` be a scheme over `Spec R` and let `e : Spec R ⟶ X` be a section of the structure
morphism which is a closed immersion, as every section of a separated morphism is. The conormal
sheaf of `e` is the pullback of the relative differentials along `e`:

`C_e ≅ e^* Ω_{X/R}`.

The statement is proved for any closed immersion `i : Y ⟶ X` whose composite with the structure
morphism is an isomorphism, so `Y` need not be literally `Spec R`.

For the identity section of a group scheme this identifies the conormal sheaf of the unit with
the cotangent space `e^* Ω_{G/R}` at the unit. Together with
`TauCeti.GroupScheme.conormalDiagonalIsoPullbackOne`, which identifies the conormal sheaf of the
diagonal of a flat group scheme with the pullback of the conormal sheaf of the unit, it shows that
the conormal sheaf of the diagonal is `π^* e^* Ω_{G/R}` for the structure morphism `π`. Since the
conormal sheaf of the diagonal is `Ω_{G/R}`, this is the description of the differentials of a
group scheme by invariant differentials; that last identification is not proved here.

The closed subscheme cut out by `e` maps isomorphically to `Spec R`, so it is smooth over `R`
with vanishing differentials. Its conormal sequence
`C_e ⟶ e^* Ω_{X/R} ⟶ Ω_{Spec R/R} ⟶ 0`
(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_conormalSequence`) is therefore short exact
with last term zero, so its first map is an isomorphism. The vanishing of the differentials holds
for every closed subscheme of `Spec R`
(`AlgebraicGeometry.Scheme.isZero_relativeDifferentials_of_isClosedImmersion`): its ring of
global functions is a quotient of `R`.

## Main declarations

* `AlgebraicGeometry.Scheme.isZero_relativeDifferentials_of_isClosedImmersion`: a closed
  subscheme of `Spec R` has no differentials over `R`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_conormalMap`: the conormal map of an ideal sheaf
  whose closed subscheme maps isomorphically to `Spec R` is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_conormalMap`: the conormal map `C_i ⟶ i^* Ω_{X/R}` of a
  closed immersion `i` (`AlgebraicGeometry.Scheme.Hom.conormalMap`) is an isomorphism for
  sections.

## References

* [The Stacks Project, Tag 0474](https://stacks.math.columbia.edu/tag/0474), Lemma 29.33.16: the
  conormal sequence of an immersion with a left inverse, and the conormal sheaf of a section.
* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I), invariant
  differentials of a group scheme.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- A closed subscheme of `Spec R` has no differentials over `R`: its global functions form a
quotient of `R`. -/
theorem isZero_relativeDifferentials_of_isClosedImmersion
    [IsClosedImmersion (X ↘ Spec (.of R))] : IsZero (X.relativeDifferentials R) := by
  obtain ⟨_, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (X ↘ Spec (.of R))
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  have hR : Function.Surjective (algebraMap R Γ(X, U)) := by
    rw [RingHom.algebraMap_toAlgebra, baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom]
    intro s
    obtain ⟨a, rfl⟩ := hsurj s
    obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of R)).inv).2 a
    exact ⟨r, Modules.baseRingToGlobalSections_apply R X r⟩
  have := KaehlerDifferential.subsingleton_of_surjective R Γ(X, U) hR
  have : Subsingleton Γ(X.relativeDifferentials R, ⊤) :=
    (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).symm.toEquiv.subsingleton
  exact Modules.isZero_of_subsingleton_sections_top _

namespace IdealSheafData

/-- **The conormal map of a section is an isomorphism.** If the closed subscheme cut out by an
ideal sheaf `I` on `X` maps isomorphically to `Spec R`, as for the ideal sheaf of a section of
`X ⟶ Spec R`, then the conormal map `I/I² ⟶ i^* Ω_{X/R}` is an isomorphism. -/
instance isIso_conormalMap (I : X.IdealSheafData) [IsIso (I.subscheme ↘ Spec (.of R))] :
    IsIso (I.conormalMap R) :=
  (I.shortExact_conormalSequence R).isIso_f_iff.mpr
    (isZero_relativeDifferentials_of_isClosedImmersion R (X := I.subscheme))

end IdealSheafData

namespace Hom

variable {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

/-- **The conormal sheaf of a section.** Let `i : Y ⟶ X` be a closed immersion such that
`Y ⟶ X ⟶ Spec R` is an isomorphism, for instance a section of `X ⟶ Spec R` which is a closed
immersion. Then the conormal map is an isomorphism `C_i ≅ i^* Ω_{X/R}`: the conormal sheaf of `i`
is the pullback of the relative differentials. -/
theorem isIso_conormalMap (h : IsIso (i ≫ X ↘ Spec (.of R))) : IsIso (i.conormalMap R) := by
  have : IsIso (i.ker.subscheme ↘ Spec (.of R)) := i.isIso_ker_subschemeι_comp_of_isIso h
  have := i.ker.isIso_conormalMap R
  rw [conormalMap_def]
  -- Every factor but the pulled-back conormal map of the ideal sheaf is an isomorphism; the
  -- factors are stated for sheaves of modules, so their instances are supplied explicitly.
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Iso.isIso_hom _)
    (IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)))))

end Hom

end AlgebraicGeometry.Scheme
