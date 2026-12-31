/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Blowing up the singular subscheme of a relative curve

For a syntomic relative curve over an arbitrary commutative ring, blowing up the singular
subscheme is an isomorphism over the smooth locus. Thus modifications obtained by blowing up
the singular subscheme preserve the smooth part of the curve: two points of the blowup with the
same smooth image are equal, and exactly one point of the blowup lies over each smooth point.

An isomorphism `e : X ≅ Y` of relative curves over `Spec R` is étale, so it carries the singular
locus of `Y` back to that of `X`, and blowing up commutes with flat base change: `e` lifts to an
isomorphism of the blowups along the singular subschemes, the unique morphism lying over `e`.

## Main results

* `AlgebraicGeometry.Scheme.isIso_blowupToBase_singularLocus_restrict_smoothLocus`: the blowup is
  an isomorphism over the smooth locus.
* `AlgebraicGeometry.Scheme.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus` and
  `AlgebraicGeometry.Scheme.natCard_preimage_blowupToBase_singularLocus_eq_one_of_mem_smoothLocus`:
  one point of the blowup lies over each smooth point.
* `AlgebraicGeometry.Scheme.mem_support_comap_ι_comap_blowupToBase_iff`: the points of the blowup
  over the singular subscheme are those that do not map to the smooth locus.
* `AlgebraicGeometry.Scheme.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top`: for a smooth
  curve, the blowup along the singular subscheme is an isomorphism; so it is irreducible when the
  curve is (`AlgebraicGeometry.Scheme.irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top`).
* `AlgebraicGeometry.Scheme.singularLocusBlowupIso`: the isomorphism of the blowups of two
  isomorphic relative curves along their singular subschemes, lying over the isomorphism of curves
  (`AlgebraicGeometry.Scheme.singularLocusBlowupIso_hom_blowupToBase`) and the unique such
  morphism (`AlgebraicGeometry.Scheme.eq_singularLocusBlowupIso_hom`).

## References

* The Stacks Project, Lemma 31.32.4, Tag 02OG (blowups away from their centre).
* The lift `singularLocusBlowupIso` of an isomorphism of curves to the blowups follows mo271's
  `blowupSingularLocusMap` in https://github.com/TauCetiProject/TauCeti/pull/42297 and
  https://github.com/TauCetiProject/TauCeti/pull/42356.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- Blowing up the singular subscheme of a syntomic relative curve changes nothing over its
smooth locus. -/
theorem isIso_blowupToBase_singularLocus_restrict_smoothLocus
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    IsIso ((X.singularLocus R).blowupToBase ∣_ (X ↘ Spec (.of R)).smoothLocus) := by
  apply IdealSheafData.isIso_blowupToBase_restrict_of_disjoint_support
  rw [X.support_singularLocus_eq_compl_smoothLocus]
  exact disjoint_compl_right

/-- The smooth locus of a syntomic relative curve lies in the iso locus of the blowup along its
singular subscheme. -/
theorem range_smoothLocus_ι_subset_isoLocus_blowupToBase
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    Set.range (X ↘ Spec (.of R)).smoothLocus.ι ⊆ (X.singularLocus R).blowupToBase.isoLocus := by
  rw [Opens.range_ι]
  exact (X.singularLocus R).blowupToBase.le_isoLocus_iff.mpr
    X.isIso_blowupToBase_singularLocus_restrict_smoothLocus

/-- **Blowing up the singular subscheme is injective over the smooth locus.** Two points of the
blowup of a syntomic relative curve along its singular subscheme with the same smooth image are
equal. -/
theorem eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] {b b' : (X.singularLocus R).blowup}
    (h : (X.singularLocus R).blowupToBase b = (X.singularLocus R).blowupToBase b')
    (hb : (X.singularLocus R).blowupToBase b ∈ (X ↘ Spec (.of R)).smoothLocus) : b = b' := by
  let U := (X ↘ Spec (.of R)).smoothLocus
  let f := (X.singularLocus R).blowupToBase
  have : IsIso (f ∣_ U) := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
  exact (f.existsUnique_apply_eq_of_isIso_morphismRestrict U hb).unique rfl h.symm

/-- **One point of the blowup lies over each smooth point.** Blowing up the singular subscheme of
a syntomic relative curve changes nothing over its smooth locus. -/
theorem natCard_preimage_blowupToBase_singularLocus_eq_one_of_mem_smoothLocus
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] {x : X}
    (hx : x ∈ (X ↘ Spec (.of R)).smoothLocus) :
    Nat.card ((X.singularLocus R).blowupToBase ⁻¹' {x}) = 1 := by
  let f := (X.singularLocus R).blowupToBase
  have := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := R)
  obtain ⟨⟨b, hb⟩, hbx⟩ := (f ∣_ (X ↘ Spec (.of R)).smoothLocus).homeomorph.surjective ⟨x, hx⟩
  have hbx : f b = x := (morphismRestrict_base_coe f _ ⟨b, hb⟩).symm.trans congr(($hbx).val)
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨b, hbx⟩, fun b' ↦ Subtype.ext ?_⟩
  have hb' : f b'.val = x := b'.property
  exact X.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus (hb'.trans hbx.symm)
    (by rwa [hb'])

/-- A point of an open subscheme of the blowup of a syntomic relative curve along its singular
subscheme lies over the singular subscheme exactly when it does not map to the smooth locus. -/
theorem mem_support_comap_ι_comap_blowupToBase_iff
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))]
    (C : (X.singularLocus R).blowup.Opens) (z : C.toScheme) :
    z ∈ (((X.singularLocus R).comap (X.singularLocus R).blowupToBase).comap C.ι).support ↔
      (X.singularLocus R).blowupToBase (C.ι z) ∉ (X ↘ Spec (.of R)).smoothLocus := by
  rw [← X.mem_support_singularLocus_iff_notMem_smoothLocus]
  simp only [← SetLike.mem_coe, IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage]

/-- **Blowing up the singular subscheme of a smooth curve changes nothing.** If the smooth locus
of a syntomic relative curve is all of it, the blowup along its singular subscheme is an
isomorphism. -/
theorem isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))]
    (hs : (X ↘ Spec (.of R)).smoothLocus = ⊤) : IsIso (X.singularLocus R).blowupToBase := by
  have := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := R)
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun _ : Unit ↦ (X ↘ Spec (.of R)).smoothLocus) (by simp [hs])).2 fun _ ↦ this

/-- The blowup of a smooth irreducible syntomic relative curve along its singular subscheme is
irreducible. -/
theorem irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top
    {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))] [IrreducibleSpace X]
    (hs : (X ↘ Spec (.of R)).smoothLocus = ⊤) :
    IrreducibleSpace (X.singularLocus R).blowup := by
  have := X.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top hs
  exact (X.singularLocus R).blowupToBase.homeomorph.irreducibleSpace_iff.2 ‹_›

/-! ### Isomorphisms of relative curves -/

noncomputable section Iso

variable {R : Type u} [CommRing R] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
  [Flat (X ↘ Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
  [PureRelativeDimension 1 (X ↘ Spec (.of R))]
  [Flat (Y ↘ Spec (.of R))] [LocallyOfFinitePresentation (Y ↘ Spec (.of R))]
  [PureRelativeDimension 1 (Y ↘ Spec (.of R))]
  (e : X ≅ Y) (he : e.hom ≫ Y ↘ Spec (.of R) = X ↘ Spec (.of R))

include he in
/-- An isomorphism of relative curves over `Spec R` carries the singular locus of the target back
to that of the source: an isomorphism is étale. -/
private theorem singularLocus_eq_comap_of_iso :
    X.singularLocus R = (Y.singularLocus R).comap e.hom :=
  have : e.hom.IsOver (Spec (.of R)) := ⟨he⟩
  singularLocus_eq_comap_of_etale e.hom

/-- An isomorphism `e : X ≅ Y` of relative curves over `Spec R` lifts to an isomorphism of the
blowups of `X` and `Y` along their singular subschemes: the singular locus of `X` is the inverse
image of that of `Y`, as `e` is étale, so this is `IdealSheafData.blowupIso`. It lies over `e`
(`singularLocusBlowupIso_hom_blowupToBase`), and is the unique morphism doing so
(`eq_singularLocusBlowupIso_hom`). This follows mo271's `blowupSingularLocusMap`
(https://github.com/TauCetiProject/TauCeti/pull/42297). -/
def singularLocusBlowupIso : (X.singularLocus R).blowup ≅ (Y.singularLocus R).blowup :=
  IdealSheafData.blowupIso e (singularLocus_eq_comap_of_iso e he)

/-- The isomorphism of blowups lies over the isomorphism of curves. -/
@[reassoc (attr := simp)]
theorem singularLocusBlowupIso_hom_blowupToBase :
    (singularLocusBlowupIso e he).hom ≫ (Y.singularLocus R).blowupToBase =
      (X.singularLocus R).blowupToBase ≫ e.hom :=
  IdealSheafData.blowupIso_hom_blowupToBase _ _

/-- The inverse of the isomorphism of blowups lies over the inverse of the isomorphism of curves.
-/
@[reassoc (attr := simp)]
theorem singularLocusBlowupIso_inv_blowupToBase :
    (singularLocusBlowupIso e he).inv ≫ (X.singularLocus R).blowupToBase =
      (Y.singularLocus R).blowupToBase ≫ e.inv :=
  IdealSheafData.blowupIso_inv_blowupToBase _ _

/-- The isomorphism of blowups lies over the isomorphism of curves, on points. -/
@[simp]
theorem blowupToBase_singularLocusBlowupIso_hom_apply (b : (X.singularLocus R).blowup) :
    (Y.singularLocus R).blowupToBase ((singularLocusBlowupIso e he).hom b) =
      e.hom ((X.singularLocus R).blowupToBase b) := by
  rw [← Scheme.Hom.comp_apply, singularLocusBlowupIso_hom_blowupToBase, Scheme.Hom.comp_apply]

/-- The inverse of the isomorphism of blowups lies over the inverse of the isomorphism of curves,
on points. -/
@[simp]
theorem blowupToBase_singularLocusBlowupIso_inv_apply (b : (Y.singularLocus R).blowup) :
    (X.singularLocus R).blowupToBase ((singularLocusBlowupIso e he).inv b) =
      e.inv ((Y.singularLocus R).blowupToBase b) := by
  rw [← Scheme.Hom.comp_apply, singularLocusBlowupIso_inv_blowupToBase, Scheme.Hom.comp_apply]

/-- **Uniqueness of the isomorphism of blowups.** Every morphism of the blowups along the singular
subschemes lying over `e` is `singularLocusBlowupIso e he` (`IdealSheafData.eq_blowupIso_hom`). -/
theorem eq_singularLocusBlowupIso_hom {h : (X.singularLocus R).blowup ⟶ (Y.singularLocus R).blowup}
    (hh : h ≫ (Y.singularLocus R).blowupToBase = (X.singularLocus R).blowupToBase ≫ e.hom) :
    h = (singularLocusBlowupIso e he).hom :=
  IdealSheafData.eq_blowupIso_hom _ _ hh

/-- The isomorphism of blowups induced by the identity is the identity. -/
@[simp]
theorem singularLocusBlowupIso_refl :
    singularLocusBlowupIso (R := R) (Iso.refl X) (Category.id_comp _) = Iso.refl _ :=
  IdealSheafData.blowupIso_refl _

/-- The isomorphism of blowups induced by the inverse isomorphism is the inverse. The
compatibility of `e.symm` with the structure morphisms is derived from `he`. -/
theorem singularLocusBlowupIso_symm :
    singularLocusBlowupIso e.symm (by rw [Iso.symm_hom, Iso.inv_comp_eq, he]) =
      (singularLocusBlowupIso e he).symm :=
  IdealSheafData.blowupIso_symm e _

variable [Flat (Z ↘ Spec (.of R))] [LocallyOfFinitePresentation (Z ↘ Spec (.of R))]
  [PureRelativeDimension 1 (Z ↘ Spec (.of R))] in
/-- The isomorphism of blowups induced by a composite of isomorphisms is the composite. The
compatibility of `e ≪≫ e'` with the structure morphisms is derived from `he` and `he'`. -/
theorem singularLocusBlowupIso_trans (e' : Y ≅ Z)
    (he' : e'.hom ≫ Z ↘ Spec (.of R) = Y ↘ Spec (.of R)) :
    singularLocusBlowupIso (e ≪≫ e') (by rw [Iso.trans_hom, Category.assoc, he', he]) =
      singularLocusBlowupIso e he ≪≫ singularLocusBlowupIso e' he' :=
  IdealSheafData.blowupIso_trans e _ e' _

end Iso

end AlgebraicGeometry.Scheme
