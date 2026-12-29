/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Translation
public import TauCeti.AlgebraicGeometry.PicardFunctor.Period
import TauCeti.CategoryTheory.Yoneda

/-!
# Trivialising the components of the Picard scheme

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves, for instance a smooth
projective geometrically connected curve over a field `k` with `S = Spec k`, possibly without a
rational point, and suppose that the degree-`d` component `Picᵈ_{X/S}` and the degree-zero component
`Pic⁰_{X/S}` of its relative Picard fppf sheaf are representable. Then `Picᵈ_{X/S}` is a
`Pic⁰_{X/S}`-torsor (`isTorsor_picardComponent`). This file constructs the trivialisation by a
section.

* **A section trivialises `Picᵈ_{X/S}`.** A section `x` of `Picᵈ_{X/S}` over `S`, an `S`-rational
  divisor class of degree `d`, gives the isomorphism `a ↦ a + x` from `Pic⁰_{X/S}` onto
  `Picᵈ_{X/S}` (`picardComponentTrivialization`), equivariant for the action of `Pic⁰_{X/S}`.
  Conversely an equivariant isomorphism `Pic⁰_{X/S} ≅ Picᵈ_{X/S}` sends the unit section to a
  section. So `Picᵈ_{X/S}` is the trivial torsor exactly when it has a section, that is, exactly
  when the period of `f` divides `d` (`exists_isModHom_iso_picardComponent_iff`); this is the
  geometric counterpart of the vanishing of its class in `Sheaf.NonabelianH1`
  (`mk_toTorsor_picardComponent_eq_one_iff`).
* **Translation to degree zero.** Composing the inverse `a ↦ a - x` with the comparison of
  representing objects identifies `Picᵈ_{X/S}` with any scheme representing the degree-zero Picard
  sheaf, such as the Jacobian (`picardComponentIsoOfSection`).

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentTrivialization`: the isomorphism
  `Pic⁰_{X/S} ≅ Picᵈ_{X/S}`, `a ↦ a + x`, of a section `x` of `Picᵈ_{X/S}`;
* `TauCeti.AlgebraicGeometry.picardComponentIsoOfSection`: the isomorphism `a ↦ a - x` from
  `Picᵈ_{X/S}` to a scheme representing the degree-zero Picard sheaf, described on points by
  `relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_picardComponentIsoOfSection_hom` and
  `picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val`;
* `TauCeti.AlgebraicGeometry.exists_isModHom_iso_picardComponent_iff`: `Picᵈ_{X/S}` is
  isomorphic to `Pic⁰_{X/S}` as a `Pic⁰_{X/S}`-torsor exactly when the period divides `d`.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2, for the torsors `Picᵈ_{X/k}` and their trivialisation by a point.
* J. S. Milne, *Abelian varieties*, Part III, Remark 1.11.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] [HasPicardComponent f 0] (d : ℤ) [HasPicardComponent f d]

/-! ### Trivialisation by a section -/

section Trivialization

variable {f d} (x : 𝟙_ (Over S) ⟶ picardComponent f d)

/-- The **trivialisation of `Picᵈ_{X/S}` by a section** `x` over `S`: the isomorphism
`a ↦ a + x` from `Pic⁰_{X/S}` onto `Picᵈ_{X/S}`, obtained by translating by the class of `x`. -/
def picardComponentTrivialization : picardComponent f 0 ≅ picardComponent f d :=
  picardComponentTranslateIso f 0 d (zero_add d) ((picardComponentRepresentableBy f d).homEquiv x)

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Picᵈ_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches.
/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` sends the class `a` of degree zero to
the class `a + x` of degree `d`. -/
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val
    {T : Over S} (a : T ⟶ picardComponent f 0) :
    ((picardComponentRepresentableBy f d).homEquiv
        (a ≫ (picardComponentTrivialization x).hom)).val =
      ((picardComponentRepresentableBy f 0).homEquiv a).val +
        ((picardComponentRepresentableBy f d).homEquiv (toUnit T ≫ x)).val := by
  rw [picardComponentTrivialization,
    picardComponentRepresentableBy_homEquiv_comp_picardComponentTranslateIso_hom,
    relativePicardDegreeTranslateIso_hom_app_val,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_val]

/-- Translation by `x` from the degree-zero component is the orbit morphism of `x`. -/
theorem picardComponentTrivialization_hom :
    (picardComponentTrivialization x).hom = orbitMap (picardComponent f 0) x := by
  apply (picardComponentRepresentableBy f d).homEquiv.injective
  apply Subtype.ext
  rw [← Category.id_comp (picardComponentTrivialization x).hom,
    picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val,
    ← Category.id_comp (orbitMap (picardComponent f 0) x), comp_orbitMap,
    picardComponentRepresentableBy_homEquiv_smul_val]

/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` is equivariant for the action of
`Pic⁰_{X/S}`. -/
instance isModHom_picardComponentTrivialization_hom :
    IsModHom (picardComponent f 0) (picardComponentTrivialization x).hom := by
  rw [picardComponentTrivialization_hom]
  exact isModHom_orbitMap _ (picardComponentSMul_zero f) x

/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` sends the unit section of `Pic⁰_{X/S}`
to `x`. Not `@[simp]`: `simp` unfolds the unit section `η` of `Pic⁰_{X/S}` through its
representation, after which the left-hand side no longer matches. -/
theorem one_comp_picardComponentTrivialization_hom :
    η[picardComponent f 0] ≫ (picardComponentTrivialization x).hom = x := by
  have hunit : η[picardComponent f 0] = (1 : 𝟙_ (Over S) ⟶ picardComponent f 0) := by
    simp only [Hom.one_def, toUnit_unit, Category.id_comp]
  simp only [picardComponentTrivialization_hom, comp_orbitMap, hunit, toUnit_unit,
    Category.id_comp, one_smul]

/-! ### Translation to degree zero by a section -/

variable {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- **Translation to degree zero by a section.** For a section `x` of `Picᵈ_{X/S}` over `S`, the
isomorphism `a ↦ a - x` from `Picᵈ_{X/S}` to a scheme `J` representing the degree-zero Picard
sheaf, such as the Jacobian. -/
def picardComponentIsoOfSection : picardComponent f d ≅ J :=
  (picardComponentTrivialization x).symm ≪≫
    (picardComponentZeroRepresentableBy f).uniqueUpToIso hPic

/-- On points, the inverse of `picardComponentIsoOfSection` adds the class of the section `x`. -/
-- The type of the first summand is given explicitly: the two classes are elements of
-- `(relativePicardFppfSheaf f).obj.obj (op T)` and of its image under `forget AddCommGrpCat`, which
-- instance search for `+` does not identify.
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val
    {T : Over S} (b : T ⟶ J) :
    ((picardComponentRepresentableBy f d).homEquiv
        (b ≫ (picardComponentIsoOfSection x hPic).inv)).val =
      HAdd.hAdd (α := ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj (op T))
        ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T) (hPic.homEquiv b))
        ((picardComponentRepresentableBy f d).homEquiv (toUnit T ≫ x)).val := by
  rw [picardComponentIsoOfSection, Iso.trans_inv, Iso.symm_inv, ← Category.assoc,
    picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val,
    ← relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv,
    Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv]

/-- On points, `picardComponentIsoOfSection` subtracts the class of the section `x`. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_picardComponentIsoOfSection_hom
    {T : Over S} (a : T ⟶ picardComponent f d) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        (hPic.homEquiv (a ≫ (picardComponentIsoOfSection x hPic).hom)) =
      ((picardComponentRepresentableBy f d).homEquiv a).val -
        ((picardComponentRepresentableBy f d).homEquiv (toUnit T ≫ x)).val := by
  have h := picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val x hPic
    (a ≫ (picardComponentIsoOfSection x hPic).hom)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact eq_sub_of_add_eq h.symm

end Trivialization

/-- **`Picᵈ_{X/S}` is the trivial `Pic⁰_{X/S}`-torsor exactly when the period divides `d`**
(Poonen–Stoll, Section 2): there is an isomorphism `Pic⁰_{X/S} ≅ Picᵈ_{X/S}` equivariant for the
action of `Pic⁰_{X/S}` if and only if the period of `f` divides `d`. A section `x` gives the
isomorphism `a ↦ a + x` (`picardComponentTrivialization`), and an equivariant isomorphism sends the
unit section to a section. -/
theorem exists_isModHom_iso_picardComponent_iff :
    (∃ e : picardComponent f 0 ≅ picardComponent f d, IsModHom (picardComponent f 0) e.hom) ↔
      (curvePeriod f : ℤ) ∣ d := by
  have hregular : (inferInstance : ModObj (picardComponent f 0) (picardComponent f 0)) =
      ModObj.regular (picardComponent f 0) :=
    ModObj.ext _ _ (picardComponentSMul_zero f)
  have h := (isTorsor_picardComponent f d).exists_iso_isModHom_iff
  rw [← hregular] at h
  rw [h, ← exists_section_picardComponent_iff]
  exact ⟨fun ⟨x⟩ ↦ ⟨x.left, Over.w x⟩, fun ⟨s, hs⟩ ↦ ⟨Over.homMk s hs⟩⟩

end

end TauCeti.AlgebraicGeometry
