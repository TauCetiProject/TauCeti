/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.AffineSpace.BaseChange
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Polynomial coordinates on the affine line

For a commutative ring `R`, we compare the polynomial spectrum model `Spec R[X] → Spec R`,
the spectrum of the algebra map `R → R[X]`, with Mathlib's relative affine space
`𝔸(ULift Unit; Spec R)`. This file records that the polynomial model is smooth of relative dimension
one, and that the origin, the spectrum of `Polynomial.constantCoeff`, is a section of it. These are
the facts needed to regard a scheme étale over `Spec k[T]` as a smooth curve over a field `k` with
the origin as a rational point.

The coordinate map `AlgebraicGeometry.AffineSpace.linePolynomialMap` evaluates a polynomial
on a base-changed relative affine line. Over an affine test scheme,
`AlgebraicGeometry.AffineSpace.affineLineBaseChangeIsoSpec` identifies that line with the spectrum
of the polynomial ring on global sections. The comparisons over `Spec R` and after changing
base to `Spec A` identify the relative line and its pullback with `Spec R[X]` and `Spec A[X]`.
The line `Spec R[X]` is also the product of `Spec R` with the affine line over `ℤ`
(`AlgebraicGeometry.AffineSpace.affineLineIsoProd`).
-/

public section

open CategoryTheory
open scoped Polynomial

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

open Polynomial

/-- A morphism to the relative affine line is determined by its base map and coordinate. -/
theorem ext_toSpecPolynomial {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f g : S ⟶ Spec (.of R[X])}
    (hC : f ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])) =
      g ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])))
    (hX : f.appTop ((Scheme.ΓSpecIso (.of R[X])).inv X) =
      g.appTop ((Scheme.ΓSpecIso (.of R[X])).inv X)) : f = g := by
  apply ext_of_specHomRingHom_eq
  apply Polynomial.ringHom_ext'
  · rw [← comp_SpecMap_specHomRingHom, ← comp_SpecMap_specHomRingHom, hC]
  · simpa only [specHomRingHom_def, CommRingCat.hom_comp, RingHom.comp_apply] using hX

end Scheme.Hom

variable (R : Type u) [CommRing R]

/-- The affine line `Spec R[X] → Spec R` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_SpecMap_algebraMap_polynomial :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact .of_algEquiv (n := 1) (e := MvPolynomial.uniqueAlgEquiv R (Fin 1))

/-- The origin `Spec R → Spec R[X]`, the spectrum of `Polynomial.constantCoeff`, is a section of
the affine line `Spec R[X] → Spec R`. -/
@[reassoc]
theorem SpecMap_constantCoeff_comp_SpecMap_algebraMap :
    Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := R))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) = 𝟙 _ := by
  have : (Polynomial.constantCoeff (R := R)).comp (algebraMap R (Polynomial R)) = RingHom.id R :=
    RingHom.ext fun _ ↦ Polynomial.coeff_C_zero
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, this, CommRingCat.ofHom_id, Spec.map_id]

end AlgebraicGeometry

namespace AlgebraicGeometry.AffineSpace

open CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

section Relative

variable {S : Scheme.{u}}

local notation "𝔸¹" => 𝔸(ULift Unit; S)

noncomputable section

/-- Evaluate a polynomial on the base-changed affine line. -/
def linePolynomialMap (T : Over S) :
    Γ(T.left, ⊤)[X] →+* Γ(pullback T.hom (𝔸¹ ↘ S), ⊤) :=
  Polynomial.eval₂RingHom (pullback.fst T.hom (𝔸¹ ↘ S)).appTop.hom
    ((pullback.snd T.hom (𝔸¹ ↘ S)).appTop (coord S (ULift.up ())))

/-- The line map is the base-change coordinate map with its variable reindexed. -/
lemma linePolynomialMap_eq_comp (T : Over S) :
    linePolynomialMap T = (toΓBaseChange (ULift.{u} Unit) T.hom).comp
      (MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm.toRingHom := by
  apply Polynomial.ringHom_ext <;>
    simp [linePolynomialMap, toΓBaseChange_C, toΓBaseChange_X, RingHom.coe_coe]

/-- Restriction on the test scheme maps the coefficients of a polynomial. -/
lemma linePolynomialMap_naturality {T W : Over S} (a : W ⟶ T)
    (p : Γ(T.left, ⊤)[X]) :
    ((Over.pullback (𝔸¹ ↘ S)).map a).left.appTop (linePolynomialMap T p) =
      linePolynomialMap W (p.map a.left.appTop.hom) := by
  rw [linePolynomialMap_eq_comp, linePolynomialMap_eq_comp]
  simp only [RingHom.comp_apply]
  have h := appTop_pullbackMap_toΓBaseChange (ULift.{u} Unit) T.hom W.hom a.left (Over.w a)
    ((MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm p)
  have hmap :
      MvPolynomial.map a.left.appTop.hom
          ((MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm p) =
        (MvPolynomial.uniqueAlgEquiv Γ(W.left, ⊤) (ULift.{u} Unit)).symm
          (p.map a.left.appTop.hom) := by
    simp only [MvPolynomial.uniqueAlgEquiv_symm_apply, MvPolynomial.map_polynomial_eval₂_C_X]
  rw [hmap] at h
  rw [Over.pullback_map_left_eq_pullback_map]
  exact h

/-- Constants pull back from the test scheme. -/
@[simp]
lemma linePolynomialMap_C (T : Over S) (a : Γ(T.left, ⊤)) :
    linePolynomialMap T (Polynomial.C a) = (pullback.fst T.hom (𝔸¹ ↘ S)).appTop a :=
  Polynomial.eval₂_C _ _

/-- The variable pulls back from the affine-line coordinate. -/
@[simp]
lemma linePolynomialMap_X (T : Over S) :
    linePolynomialMap T Polynomial.X =
      (pullback.snd T.hom (𝔸¹ ↘ S)).appTop (coord S (ULift.up ())) :=
  Polynomial.eval₂_X _ _

/-- Over an affine test scheme, the base-changed line is the spectrum of the polynomial
ring over its global sections. -/
def affineLineBaseChangeIsoSpec (T : Over S) [IsAffine T.left] :
    pullback T.hom (𝔸¹ ↘ S) ≅ Spec (.of Γ(T.left, ⊤)[X]) :=
  (pullback T.hom (𝔸¹ ↘ S)).isoSpec ≪≫
    Scheme.Spec.mapIso
      ((MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm.toRingEquiv.trans
        (toΓBaseChangeEquiv (ULift.{u} Unit) T.hom)).toCommRingCatIso.op

/-- The polynomial comparison is induced by the coordinate and coefficient maps on sections. -/
theorem affineLineBaseChangeIsoSpec_hom (T : Over S) [IsAffine T.left] :
    (affineLineBaseChangeIsoSpec T).hom =
      (pullback T.hom (𝔸¹ ↘ S)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom ((toΓBaseChange (ULift.{u} Unit) T.hom).comp
          (MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm.toRingHom)) := by
  simp only [affineLineBaseChangeIsoSpec, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, RingEquiv.toCommRingCatIso_hom]
  refine congrArg (fun m ↦ (pullback T.hom (𝔸¹ ↘ S)).toSpecΓ ≫ Spec.map m) ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext fun p ↦ toΓBaseChangeEquiv_apply _ _ _

/-- The polynomial comparison intertwines the coefficient map and the test-scheme projection. -/
@[reassoc (attr := simp)]
theorem affineLineBaseChangeIsoSpec_hom_comp_algebraMap (T : Over S) [IsAffine T.left] :
    (affineLineBaseChangeIsoSpec T).hom ≫ Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X] =
      pullback.fst T.hom (𝔸¹ ↘ S) ≫ T.left.isoSpec.hom := by
  have h : (linePolynomialMap T).comp Polynomial.C =
      (pullback.fst T.hom (𝔸¹ ↘ S)).appTop.hom :=
    RingHom.ext (linePolynomialMap_C T)
  calc
    _ = (pullback T.hom (𝔸¹ ↘ S)).toSpecΓ ≫
        Spec.map (pullback.fst T.hom (𝔸¹ ↘ S)).appTop := by
      rw [affineLineBaseChangeIsoSpec_hom, ← linePolynomialMap_eq_comp, Category.assoc]
      simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Polynomial.algebraMap_eq, h, CommRingCat.ofHom_hom]
    _ = _ := (Scheme.toSpecΓ_naturality _).symm

/-- On global sections, the affine-line comparison pulls polynomials back by evaluation in
the base-changed coordinate, with coefficients pulled back from the test scheme. -/
theorem ΓSpecIso_inv_comp_affineLineBaseChangeIsoSpec_hom_appTop (T : Over S) [IsAffine T.left] :
    (Scheme.ΓSpecIso _).inv ≫ (affineLineBaseChangeIsoSpec T).hom.appTop =
      CommRingCat.ofHom (linePolynomialMap T) := by
  rw [affineLineBaseChangeIsoSpec_hom, ← linePolynomialMap_eq_comp, Scheme.Hom.comp_appTop]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp

/-- Pointwise form of the polynomial pullback along the affine-line comparison. -/
@[simp↓]
theorem affineLineBaseChangeIsoSpec_hom_appTop_ΓSpecIso_inv (T : Over S) [IsAffine T.left]
    (p : Γ(T.left, ⊤)[X]) :
    (affineLineBaseChangeIsoSpec T).hom.appTop
      ((Scheme.ΓSpecIso (.of Γ(T.left, ⊤)[X])).inv p) = linePolynomialMap T p := by
  have h := congrArg (fun (f : .of Γ(T.left, ⊤)[X] ⟶ Γ(pullback T.hom _, ⊤)) ↦ f p)
    (ΓSpecIso_inv_comp_affineLineBaseChangeIsoSpec_hom_appTop T)
  dsimp only at h
  rwa [CommRingCat.comp_apply] at h

end

end Relative

section Affine

noncomputable section

variable (ι : Type) [Unique ι] (R : Type u) [CommRing R]

/-- Over an affine base, the relative affine line, on any index type `ι` with one element, is the
spectrum of the polynomial ring. -/
def affineLineOverSpecIso :
    𝔸(ULift.{u} ι; Spec (.of R)).asOver (Spec (.of R)) ≅
      Over.mk (Spec.algebraMap R R[X]) :=
  (specMvPolynomialIsoAffineSpaceULift R ι).symm ≪≫
    overSpecIsoOfAlgEquiv (MvPolynomial.uniqueAlgEquiv R ι)

/-- The forward comparison uses the spectrum map of the inverse polynomial equivalence. -/
theorem affineLineOverSpecIso_hom_left :
    (affineLineOverSpecIso ι R).hom.left =
      (SpecIso (ULift.{u} ι) (.of R)).hom ≫ Spec.map
        (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv R (ULift.{u} ι)).symm.toRingHom) := by
  simp only [affineLineOverSpecIso, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
    specMvPolynomialIsoAffineSpaceULift_inv_left,
    overSpecIsoOfAlgEquiv_hom_left, Over.mk_left]
  -- Compose the underlying scheme maps on the spectra, before returning to the slice.
  change ((SpecIso (ULift.{u} ι) (.of R)).hom ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.renameEquiv R (Equiv.ulift.symm : ι ≃ ULift.{u} ι)).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R ι).symm.toRingHom) = _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← MvPolynomial.renameEquiv_trans_uniqueAlgEquiv (R := R) (Equiv.ulift : ULift.{u} ι ≃ ι)]
  refine congrArg (fun f ↦ (SpecIso (ULift.{u} ι) (.of R)).hom ≫
    Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun p ↦ ?_)
  rw [RingHom.comp_apply]
  exact (AlgEquiv.symm_trans_apply
    (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι))
    (MvPolynomial.uniqueAlgEquiv R ι) p).symm

/-- The inverse comparison uses the spectrum map of the polynomial equivalence. -/
theorem affineLineOverSpecIso_inv_left :
    (affineLineOverSpecIso ι R).inv.left =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (ULift.{u} ι)).toRingHom) ≫
        (SpecIso (ULift.{u} ι) (.of R)).inv := by
  simp only [affineLineOverSpecIso, Iso.trans_inv, Iso.symm_inv, Over.comp_left,
    specMvPolynomialIsoAffineSpaceULift_hom_left,
    overSpecIsoOfAlgEquiv_inv_left, Over.mk_left]
  -- Expose the spectrum maps so their ring maps can be composed.
  change Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R ι).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.renameEquiv R
      (Equiv.ulift : ULift.{u} ι ≃ ι)).toRingHom) ≫ (SpecIso (ULift.{u} ι) (.of R)).inv = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← MvPolynomial.renameEquiv_trans_uniqueAlgEquiv (R := R) (Equiv.ulift : ULift.{u} ι ≃ ι)]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫
    (SpecIso (ULift.{u} ι) (.of R)).inv)
    (AlgEquiv.toRingHom_trans (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι))
      (MvPolynomial.uniqueAlgEquiv R ι)).symm

/-- The affine-line coordinate pulls back to the polynomial variable in the spectrum model. -/
@[simp↓]
theorem affineLineOverSpecIso_inv_left_appTop_coord (i : ι) :
    (affineLineOverSpecIso ι R).inv.left.appTop (coord (Spec (.of R)) (ULift.up i)) =
      (Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X := by
  obtain rfl := Unique.eq_default i
  let f : Spec (.of R[X]) ⟶ 𝔸(ULift.{u} ι; Spec (.of R)) := (affineLineOverSpecIso ι R).inv.left
  have hf : f = Spec.map
      (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (ULift.{u} ι)).toRingHom) ≫
        (SpecIso (ULift.{u} ι) (.of R)).inv := affineLineOverSpecIso_inv_left ι R
  -- The codomain in `hf` is the ambient scheme underlying the slice object.
  change f.appTop _ = _
  rw [hf, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, SpecIso_inv_appTop_coord,
    Spec.map_appTop_ΓSpecIso_inv]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The polynomial model of the base-changed line is the canonical pullback comparison. -/
def affineLinePolynomialIso :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≅ Spec (.of A[X]) :=
  (isPullback_SpecMap_polynomial R A).flip.isoPullback.symm

/-- The comparison over an affine algebra respects the projection to its spectrum. -/
@[reassoc (attr := simp)]
theorem affineLinePolynomialIso_hom_comp_algebraMap :
    (affineLinePolynomialIso R A).hom ≫ Spec.algebraMap A A[X] =
      pullback.fst (Spec.algebraMap R A) (Spec.algebraMap R R[X]) :=
  (isPullback_SpecMap_polynomial R A).flip.isoPullback_inv_fst

/-- The polynomial comparison respects the projection to the original polynomial spectrum. -/
@[reassoc (attr := simp)]
theorem affineLinePolynomialIso_hom_comp_mapRingHom :
    (affineLinePolynomialIso R A).hom ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (algebraMap R A))) =
        pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) :=
  (isPullback_SpecMap_polynomial R A).flip.isoPullback_inv_snd

/-- The inverse comparison pulls back the first projection to the coefficient spectrum. -/
@[reassoc (attr := simp)]
theorem affineLinePolynomialIso_inv_fst :
    (affineLinePolynomialIso R A).inv ≫
      pullback.fst (Spec.algebraMap R A) (Spec.algebraMap R R[X]) =
        Spec.algebraMap A A[X] :=
  (isPullback_SpecMap_polynomial R A).flip.isoPullback_hom_fst

/-- The inverse comparison pulls back the second projection to the original spectrum. -/
@[reassoc (attr := simp)]
theorem affineLinePolynomialIso_inv_snd :
    (affineLinePolynomialIso R A).inv ≫
      pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R A))) :=
  (isPullback_SpecMap_polynomial R A).flip.isoPullback_hom_snd

/-- The polynomial variable pulls back from the original polynomial spectrum. -/
@[simp↓]
theorem affineLinePolynomialIso_hom_appTop_X :
    (affineLinePolynomialIso R A).hom.appTop ((Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X) =
      (pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X])).appTop
        ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X) := by
  rw [← affineLinePolynomialIso_hom_comp_mapRingHom R A,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv]
  simp

private abbrev ambientComparison :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ⟶
      pullback (Spec.algebraMap R A) (𝔸(ULift Unit; Spec (.of R)) ↘ Spec (.of R)) :=
  (Over.pullbackLeftMapIso (affineLineOverSpecIso Unit R).symm (Over.mk (Spec.algebraMap R A))).hom

private abbrev ambientComparisonToSpec :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ⟶ Spec (.of Γ(Spec (.of A), ⊤)[X]) :=
  ambientComparison R A ≫ (affineLineBaseChangeIsoSpec (Over.mk (Spec.algebraMap R A))).hom

private abbrev affineLineViaSections :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ⟶ Spec (.of A[X]) :=
  ambientComparisonToSpec R A ≫
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom))

private theorem ambientComparison_comp_snd :
    ambientComparison R A ≫ pullback.snd (Spec.algebraMap R A)
      (𝔸(ULift Unit; Spec (.of R)) ↘ Spec (.of R)) =
      pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≫
        -- Use the explicit scheme endpoints so the coordinate rewrite applies to the composite.
        (show Spec (.of R[X]) ⟶ 𝔸(ULift Unit; Spec (.of R)) from
          (affineLineOverSpecIso Unit R).inv.left) :=
  Over.pullbackLeftMapIso_hom_snd (affineLineOverSpecIso Unit R).symm
    (Over.mk (Spec.algebraMap R A))

private theorem affineLinePolynomialComposite_comp_algebraMap :
    affineLineViaSections R A ≫ Spec.algebraMap A A[X] =
    pullback.fst (Spec.algebraMap R A) (Spec.algebraMap R R[X]) := by
  let T := Over.mk (Spec.algebraMap R A)
  have hcancel : T.left.isoSpec.hom ≫ (Spec (.of A)).isoSpec.inv = 𝟙 T.left :=
    (Spec (.of A)).isoSpec.hom_inv_id
  simp only [affineLineViaSections, ambientComparisonToSpec, Category.assoc]
  rw [SpecMap_polynomial_comp_algebraMap, CommRingCat.ofHom_hom, ← Scheme.isoSpec_Spec_inv,
    affineLineBaseChangeIsoSpec_hom_comp_algebraMap_assoc, hcancel, Category.comp_id]
  exact Over.pullbackLeftMapIso_hom_fst (affineLineOverSpecIso Unit R).symm T

private theorem affineLinePolynomialComposite_appTop_X :
    (affineLineViaSections R A).appTop ((Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X) =
    (pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X])).appTop
      ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X) := by
  let f : Spec (.of R[X]) ⟶ 𝔸(ULift.{u} Unit; Spec (.of R)) :=
    (affineLineOverSpecIso Unit R).inv.left
  trans (pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≫ f).appTop
    (coord (Spec (.of R)) (ULift.up ()))
  swap
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact congrArg (fun z ↦ (pullback.snd (Spec.algebraMap R A)
      (Spec.algebraMap R R[X])).appTop z) (affineLineOverSpecIso_inv_left_appTop_coord Unit R ())
  rw [← ambientComparison_comp_snd R A]
  let T := Over.mk (Spec.algebraMap R A)
  simp only [affineLineViaSections, ambientComparisonToSpec]
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv]
  simp only [CommRingCat.hom_ofHom, Polynomial.coe_mapRingHom, Polynomial.map_X,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h := affineLineBaseChangeIsoSpec_hom_appTop_ΓSpecIso_inv T (Polynomial.X : Γ(T.left, ⊤)[X])
  rw [linePolynomialMap_X] at h
  exact congrArg (fun x ↦ (ambientComparison R A).appTop x) h

/-- The comparison first changes the ambient line, then identifies its coordinate ring
and transports coefficients along the affine section isomorphism. -/
theorem affineLinePolynomialIso_hom_eq :
    (affineLinePolynomialIso R A).hom =
      ((Over.pullbackLeftMapIso (affineLineOverSpecIso Unit R).symm
        (Over.mk (Spec.algebraMap R A))).hom ≫
        (affineLineBaseChangeIsoSpec (Over.mk (Spec.algebraMap R A))).hom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom)) := by
  suffices h : (affineLinePolynomialIso R A).hom = affineLineViaSections R A from h
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of A[X])).inv]
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext ?_ ?_)
  · intro a
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, ← Polynomial.algebraMap_eq,
      Scheme.Hom.appTop_ΓSpecIso_inv_algebraMap, Scheme.Hom.appTop_ΓSpecIso_inv_algebraMap,
      affineLinePolynomialIso_hom_comp_algebraMap, affineLinePolynomialComposite_comp_algebraMap]
  · rw [CommRingCat.comp_apply, CommRingCat.comp_apply,
      affineLinePolynomialIso_hom_appTop_X, affineLinePolynomialComposite_appTop_X]

end

end Affine

section Integral

open Polynomial

noncomputable section

variable (R : Type u) [CommRing R]

/-- The morphism `Spec R[X] ⟶ Spec ℤ[X]` from the affine line over `R` to the affine line over `ℤ`,
given by the coordinate `X`. Here `ℤ[X]` is `MvPolynomial PUnit (ULift ℤ)`, as in
`AffineSpace.toSpecMvPolyIntEquiv`. -/
abbrev affineLineToInt :
    Spec (.of R[X]) ⟶ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    ((Int.castRingHom R[X]).comp ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift ℤ →+* ℤ))
    (fun _ : PUnit.{u + 1} ↦ X)))

/-- The square of affine lines over `R` and over `ℤ` is cartesian. -/
theorem isPullback_affineLineToInt : IsPullback (affineLineToInt R)
    (Spec.map (CommRingCat.ofHom (C : R →+* R[X])))
    (specULiftZIsTerminal.from _) (specULiftZIsTerminal.from _) := by
  let := ((Int.castRingHom R).comp
    ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift ℤ →+* ℤ)).toAlgebra
  let e := (MvPolynomial.uniqueAlgEquiv (ULift.{u} ℤ) PUnit.{u + 1}).toRingEquiv.toCommRingCatIso
  refine (isPullback_SpecMap_polynomial (ULift.{u} ℤ) R).of_iso (.refl _)
    (Scheme.Spec.mapIso e.op) (.refl _) (.refl _) ?_ (by simp [Polynomial.algebraMap_eq])
    (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
  simp only [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun n ↦ ?_) fun i ↦ ?_))
  · simp [e, MvPolynomial.uniqueAlgEquiv_apply, RingHom.algebraMap_toAlgebra]
  · simp [e, MvPolynomial.uniqueAlgEquiv_apply]

/-- The affine line `Spec R[X]` over `R` is the product `Spec ℤ[X] × Spec R`. -/
def affineLineIsoProd :
    Spec (.of R[X]) ≅ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) ⨯ Spec (.of R) :=
  (isProductOfIsTerminalIsPullback _ _ _ _ specULiftZIsTerminal
    (isPullback_affineLineToInt R).isLimit).conePointUniqueUpToIso (limit.isLimit _)

/-- The first projection of `Spec R[X] ≅ Spec ℤ[X] × Spec R` is given by the coordinate `X`. -/
@[reassoc (attr := simp)]
theorem affineLineIsoProd_hom_fst : (affineLineIsoProd R).hom ≫ prod.fst = affineLineToInt R :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) (Discrete.mk WalkingPair.left)

/-- The isomorphism `Spec R[X] ≅ Spec ℤ[X] × Spec R` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem affineLineIsoProd_hom_snd :
    (affineLineIsoProd R).hom ≫ prod.snd = Spec.map (CommRingCat.ofHom C) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) (Discrete.mk WalkingPair.right)

/-- The first projection of `Spec ℤ[X] × Spec R`, in terms of the coordinate `X` of `Spec R[X]`. -/
@[reassoc (attr := simp)]
theorem affineLineIsoProd_inv_affineLineToInt :
    (affineLineIsoProd R).inv ≫ affineLineToInt R = prod.fst := by
  rw [Iso.inv_comp_eq, affineLineIsoProd_hom_fst]

/-- The isomorphism `Spec ℤ[X] × Spec R ≅ Spec R[X]` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem affineLineIsoProd_inv_SpecMap_C :
    (affineLineIsoProd R).inv ≫ Spec.map (CommRingCat.ofHom C) = prod.snd := by
  rw [Iso.inv_comp_eq, affineLineIsoProd_hom_snd]

/-- The two models `Spec ℤ[X]` of the affine line over `ℤ`, by polynomials in one variable and by
`MvPolynomial PUnit`, are isomorphic. -/
def affineLineIntIso : Spec (.of (ULift.{u} ℤ)[X]) ≅
    Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
  have := (isPullback_affineLineToInt (ULift.{u} ℤ)).isIso_fst_of_isIso
    (isIso_of_isTerminal specULiftZIsTerminal specULiftZIsTerminal _)
  asIso (affineLineToInt (ULift.{u} ℤ))

/-- The isomorphism `affineLineIntIso` is given by the coordinate `X`. -/
@[simp]
theorem affineLineIntIso_hom : affineLineIntIso.hom = affineLineToInt (ULift.{u} ℤ) :=
  (rfl)

end

end Integral

end AlgebraicGeometry.AffineSpace
