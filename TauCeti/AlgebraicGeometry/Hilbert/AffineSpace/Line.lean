/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineLine
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.AffineSpace.BaseChange
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Lift
import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Hilbert.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Sites.Big.LocallyBijective
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Hilbert families on the affine line

Over an affine parameter scheme, a closed subscheme of the affine line finite locally
free of constant rank `d` has a unique monic equation. Its lower coefficients determine
the family by `TauCeti.Polynomial.coeffEquivAffineLineDivisor`.
The relative affine space of these coefficients represents the functor over any base scheme.
The affine calculation extends by `isSheaf_zariskiTopology_hilbertFunctor`.

## References

* The Stacks Project, [Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A).
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped Polynomial

namespace TauCeti.AlgebraicGeometry.Hilbert

section Relative

open AffineSpace

variable {S : Scheme.{u}}

local notation "𝔸¹" => 𝔸(ULift Unit; S)

private def linePolynomialMap (T : Over S) :
    Γ(T.left, ⊤)[X] →+* Γ(pullback T.hom (𝔸¹ ↘ S), ⊤) :=
  Polynomial.eval₂RingHom (pullback.fst T.hom (𝔸¹ ↘ S)).appTop.hom
    ((pullback.snd T.hom (𝔸¹ ↘ S)).appTop (coord S (ULift.up ())))

private lemma linePolynomialMap_eq_comp (T : Over S) :
    linePolynomialMap T = (toΓBaseChange (ULift.{u} Unit) T.hom).comp
      (MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm.toRingHom := by
  apply Polynomial.ringHom_ext <;>
    simp [linePolynomialMap, toΓBaseChange_C, toΓBaseChange_X, RingHom.coe_coe]

private lemma linePolynomialMap_naturality {T W : Over S} (a : W ⟶ T)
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
    simp only [MvPolynomial.uniqueAlgEquiv_symm_apply, MvPolynomial.map_eval₂_C_X]
  rw [hmap] at h
  exact h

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
  ext p
  all_goals exact toΓBaseChangeEquiv_apply _ _ _

/-- The polynomial comparison intertwines the coefficient map and the test-scheme projection. -/
@[reassoc]
theorem affineLineBaseChangeIsoSpec_hom_comp_algebraMap (T : Over S) [IsAffine T.left] :
    (affineLineBaseChangeIsoSpec T).hom ≫ Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X] =
      pullback.fst T.hom (𝔸¹ ↘ S) ≫ T.left.isoSpec.hom := by
  have h : (linePolynomialMap T).comp Polynomial.C =
      (pullback.fst T.hom (𝔸¹ ↘ S)).appTop.hom :=
    RingHom.ext fun _ ↦ Polynomial.eval₂_C _ _
  rw [affineLineBaseChangeIsoSpec_hom, ← linePolynomialMap_eq_comp,
    Category.assoc, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, Polynomial.algebraMap_eq, h]
  exact (Scheme.toSpecΓ_naturality _).symm

private lemma appTop_affineLineBaseChangeIsoSpec_hom (T : Over S) [IsAffine T.left] :
    (Scheme.ΓSpecIso _).inv ≫ (affineLineBaseChangeIsoSpec T).hom.appTop =
      CommRingCat.ofHom (linePolynomialMap T) := by
  rw [affineLineBaseChangeIsoSpec_hom, ← linePolynomialMap_eq_comp, Scheme.Hom.comp_appTop]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp

private lemma appTop_affineLineBaseChangeIsoSpec_hom_X (T : Over S) [IsAffine T.left] :
    (affineLineBaseChangeIsoSpec T).hom.appTop
      ((Scheme.ΓSpecIso (.of Γ(T.left, ⊤)[X])).inv Polynomial.X) =
      (pullback.snd T.hom (𝔸¹ ↘ S)).appTop (coord S (ULift.up ())) := by
  have h := congrArg (fun (f : .of Γ(T.left, ⊤)[X] ⟶ Γ(pullback T.hom _, ⊤)) ↦ f Polynomial.X)
    (appTop_affineLineBaseChangeIsoSpec_hom T)
  dsimp only at h
  rw [CommRingCat.comp_apply] at h
  exact h.trans (Polynomial.eval₂_X _ _)

private def lineMonicIdeal (T : Over S) {d : ℕ} (c : Fin d → Γ(T.left, ⊤)) :
    (pullback T.hom (𝔸¹ ↘ S)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {linePolynomialMap T (TauCeti.Polynomial.monicOfCoeff c)})

private lemma lineMonicIdeal_comap {T W : Over S} (a : W ⟶ T) {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (lineMonicIdeal T c).comap ((Over.pullback (𝔸¹ ↘ S)).map a).left =
      lineMonicIdeal W (fun i ↦ a.left.appTop (c i)) := by
  simp only [lineMonicIdeal, Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span,
    Set.image_singleton]
  exact congrArg (fun r ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.span {r}))
    ((linePolynomialMap_naturality a _).trans
      (congrArg (linePolynomialMap W) (TauCeti.Polynomial.map_monicOfCoeff a.left.appTop.hom c)))

private lemma lineMonicIdeal_eq_comap (T : Over S) [IsAffine T.left] {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    lineMonicIdeal T c = (TauCeti.Polynomial.monicOfCoeff c).zeroIdealSheaf.comap
      (affineLineBaseChangeIsoSpec T).hom := by
  simp only [lineMonicIdeal, Polynomial.zeroIdealSheaf_eq_ofIdealTop,
    Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  apply congrArg (fun r ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.span {r}))
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (appTop_affineLineBaseChangeIsoSpec_hom T))
    (TauCeti.Polynomial.monicOfCoeff c)).symm

private def lineAffineFamilyEquiv (T : Over S) [IsAffine T.left] (d : ℕ) :
    (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) ≃
      {I : (Spec (.of Γ(T.left, ⊤)[X])).IdealSheafData //
        I.IsFiniteLocallyFreeOfDegree (Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X]) d} :=
  let w : CommSq (affineLineBaseChangeIsoSpec T).hom (pullback.fst T.hom (𝔸¹ ↘ S))
      (Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X]) T.left.isoSpec.hom :=
    ⟨affineLineBaseChangeIsoSpec_hom_comp_algebraMap T⟩
  hilbertFunctorObjEquivOfIso (𝔸¹ ↘ S) d (affineLineBaseChangeIsoSpec T).symm
    T.left.isoSpec.symm w.horiz_inv

/-- Over an affine test scheme, degree-`d` Hilbert families are classified by the
lower coefficients of their monic equation on the base-changed line. -/
def affineLineSectionsEquiv (T : Over S) [IsAffine T.left] (d : ℕ) :
    (Fin d → Γ(T.left, ⊤)) ≃ (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) :=
  (TauCeti.Polynomial.coeffEquivAffineLineDivisor Γ(T.left, ⊤) d).trans
    ((relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree
      (Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X]) d).trans (lineAffineFamilyEquiv T d).symm)

private lemma affineLineSectionsEquiv_val (T : Over S) [IsAffine T.left] {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineSectionsEquiv T d c).val = lineMonicIdeal T c := by
  rw [lineMonicIdeal_eq_comap, ← TauCeti.Polynomial.coeffEquivAffineLineDivisor_apply]
  simp only [affineLineSectionsEquiv, Equiv.trans_apply, lineAffineFamilyEquiv,
    hilbertFunctorObjEquivOfIso_symm_apply_val, Iso.symm_inv,
    relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree_apply_val]

/-- The family cut out by the monic polynomial with lower coefficients `c` on the
base-changed affine line over the test scheme. -/
def affineLineFamilyOfSections (T : Over S) {d : ℕ} (c : Fin d → Γ(T.left, ⊤)) :
    (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) := by
  refine ⟨lineMonicIdeal T c, (mem_hilbertSubfunctor_obj_iff _ _).mpr ?_⟩
  let U := T.left.affineCover
  apply Scheme.IdealSheafData.IsFiniteLocallyFreeOfDegree.of_openCover (𝔸¹ ↘ S) d
    (Scheme.overAffineCoverHom T) (fun t ↦
      ⟨U.idx t, (U.covers t).choose, by simpa using (U.covers t).choose_spec⟩)
  intro i
  rw [lineMonicIdeal_comap, ← affineLineSectionsEquiv_val]
  exact (mem_hilbertSubfunctor_obj_iff _ _).mp
    (affineLineSectionsEquiv (Scheme.overAffineCoverObj T i) d
      (fun j ↦ (Scheme.overAffineCoverHom T i).left.appTop (c j))).property

private theorem affineLineFamilyOfSections_val_eq_lineMonicIdeal (T : Over S) {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineFamilyOfSections T c).val = lineMonicIdeal T c :=
  rfl

/-- The affine coefficient equivalence sends sections to their monic family. -/
@[simp↓]
theorem affineLineSectionsEquiv_apply (T : Over S) [IsAffine T.left] {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    affineLineSectionsEquiv T d c = affineLineFamilyOfSections T c :=
  Subtype.ext (affineLineSectionsEquiv_val T c)

/-- A family has lower coefficients `c` exactly when it is the monic family cut out by `c`. -/
theorem affineLineSectionsEquiv_symm_apply_eq_iff (T : Over S) [IsAffine T.left] {d : ℕ}
    (I : (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T)) (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineSectionsEquiv T d).symm I = c ↔ I = affineLineFamilyOfSections T c := by
  rw [Equiv.symm_apply_eq, affineLineSectionsEquiv_apply]

/-- The ideal sheaf of a monic family is generated by the monic equation in the
base-changed affine-line coordinate. -/
@[simp]
theorem affineLineFamilyOfSections_val (T : Over S) {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineFamilyOfSections T c).val = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(toΓBaseChange (ULift.{u} Unit) T.hom
        ((MvPolynomial.uniqueAlgEquiv Γ(T.left, ⊤) (ULift.{u} Unit)).symm
          (TauCeti.Polynomial.monicOfCoeff c)))}) := by
  rw [affineLineFamilyOfSections_val_eq_lineMonicIdeal, lineMonicIdeal,
    linePolynomialMap_eq_comp]
  rfl

/-- Pulling a monic family back applies the pullback map on global sections to each
of its coefficients. -/
@[simp↓]
theorem map_affineLineFamilyOfSections {T W : Over S} {d : ℕ}
    (a : W ⟶ T) (c : Fin d → Γ(T.left, ⊤)) :
    (hilbertFunctor (𝔸¹ ↘ S) d).map a.op (affineLineFamilyOfSections T c) =
      affineLineFamilyOfSections W (fun i ↦ a.left.appTop (c i)) := by
  apply Subtype.ext
  rw [hilbertFunctor_map_val]
  exact lineMonicIdeal_comap a c

variable (S) in
/-- The universal monic family has the coordinate sections as lower coefficients. -/
def affineLineUniversalFamilyOver (d : ℕ) :
    (hilbertFunctor (𝔸¹ ↘ S) d).obj (op (𝔸(ULift (Fin d); S).asOver S)) :=
  affineLineFamilyOfSections _ (fun i ↦ coord S (ULift.up i))

/-- The universal family is given by the monic equation with the coordinate sections
as its lower coefficients. -/
theorem affineLineUniversalFamilyOver_def (S : Scheme.{u}) (d : ℕ) :
    affineLineUniversalFamilyOver S d =
      affineLineFamilyOfSections _ (fun i ↦ coord S (ULift.up i)) :=
  (rfl)

private def affineLineClassifyingMapOver (d : ℕ) :
    yoneda.obj (𝔸(ULift (Fin d); S).asOver S) ⟶ hilbertFunctor (𝔸¹ ↘ S) d :=
  yonedaEquiv.symm (affineLineUniversalFamilyOver S d)

private def affineLineCoefficientSections (T : Over S) (d : ℕ) :
    (T ⟶ 𝔸(ULift (Fin d); S).asOver S) ≃ (Fin d → Γ(T.left, ⊤)) :=
  (homAsOverEquiv T).trans (Equiv.arrowCongr Equiv.ulift (Equiv.refl _))

private theorem affineLineClassifyingMapOver_app (T : Over S) (d : ℕ)
    (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
    (affineLineClassifyingMapOver d).app (op T) a =
      affineLineFamilyOfSections T (fun i ↦ a.left.appTop (coord S (ULift.up i))) := by
  exact (yonedaEquiv_symm_app_apply (affineLineUniversalFamilyOver S d) (op T) a).trans
    (map_affineLineFamilyOfSections a (fun i ↦ coord S (ULift.up i)))

private theorem isIso_affineLineClassifyingMapOver (d : ℕ) :
    IsIso (affineLineClassifyingMapOver (S := S) d) := by
  let J := Scheme.zariskiTopology.over S
  exact Scheme.isIso_of_isSheaf_of_bijective_app_of_isAffine
    (isSheaf_zariskiTopology_hilbertFunctor _ d) (affineLineClassifyingMapOver d)
    (J.yoneda.obj _).property fun T _ ↦ by
      have h (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
          (affineLineClassifyingMapOver d).app (op T) a =
            affineLineSectionsEquiv T d (affineLineCoefficientSections T d a) := by
        rw [affineLineClassifyingMapOver_app, affineLineSectionsEquiv_apply]
        congr 1
        funext i
        exact (homAsOverEquiv_apply T a (ULift.up i)).symm
      rw [funext h]
      exact ((affineLineCoefficientSections T d).trans (affineLineSectionsEquiv T d)).bijective

variable (S) in
/-- The degree-`d` Hilbert functor of the relative affine line is represented by
the relative affine space of its lower coefficients over any base scheme. -/
def affineLineRepresentableByOver (d : ℕ) :
    (hilbertFunctor (𝔸¹ ↘ S) d).RepresentableBy (𝔸(ULift (Fin d); S).asOver S) :=
  letI := isIso_affineLineClassifyingMapOver (S := S) d
  Functor.representableByEquiv.symm (asIso (affineLineClassifyingMapOver d))

/-- The classifying equivalence pulls back the universal family, so its coefficients are
the pullbacks of the coordinate sections. -/
@[simp↓]
theorem affineLineRepresentableByOver_homEquiv_apply {T : Over S} {d : ℕ}
    (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
    (affineLineRepresentableByOver S d).homEquiv a =
      affineLineFamilyOfSections T (fun i ↦ a.left.appTop (coord S (ULift.up i))) :=
  affineLineClassifyingMapOver_app T d a

/-- The identity of the coefficient space classifies the universal family. -/
theorem affineLineRepresentableByOver_homEquiv_id (S : Scheme.{u}) (d : ℕ) :
    (affineLineRepresentableByOver S d).homEquiv (𝟙 _) = affineLineUniversalFamilyOver S d := by
  rw [affineLineRepresentableByOver_homEquiv_apply, affineLineUniversalFamilyOver_def]
  simp only [Over.id_left, Scheme.Hom.id_appTop]
  exact congrArg (affineLineFamilyOfSections (𝔸(ULift (Fin d); S).asOver S))
    (funext fun i ↦ CommRingCat.id_apply _ (coord S (ULift.up i)))

end Relative

section Affine

open AffineSpace

variable (R : Type u) [CommRing R]

/-- Over an affine base, the relative affine line is the spectrum of the polynomial ring. -/
def affineLineOverSpecIso :
    𝔸(ULift.{u} Unit; Spec (.of R)).asOver (Spec (.of R)) ≅
      Over.mk (Spec.algebraMap R R[X]) :=
  TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec R (ULift.{u} Unit) ≪≫
    algSpecObjIsoOverMk (R := CommRingCat.of R) (.of R (MvPolynomial (ULift.{u} Unit) R)) ≪≫
    overSpecIsoOfAlgEquiv (MvPolynomial.uniqueAlgEquiv R (ULift.{u} Unit))

/-- The forward comparison uses the spectrum map of the inverse polynomial equivalence. -/
@[simp]
theorem affineLineOverSpecIso_hom_left :
    (affineLineOverSpecIso R).hom.left =
      (SpecIso (ULift.{u} Unit) (.of R)).hom ≫ Spec.map
        (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv R (ULift.{u} Unit)).symm.toRingHom) := by
  simp only [affineLineOverSpecIso, Iso.trans_hom, Over.comp_left,
    TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec_hom_left,
    algSpecObjIsoOverMk_hom_left, overSpecIsoOfAlgEquiv_hom_left, Over.mk_left]
  -- Type the identity at the spectrum before composing through `algSpec`.
  exact congrArg ((SpecIso (ULift.{u} Unit) (.of R)).hom ≫ ·) (Category.id_comp _)

/-- The inverse comparison uses the spectrum map of the polynomial equivalence. -/
@[simp]
theorem affineLineOverSpecIso_inv_left :
    (affineLineOverSpecIso R).inv.left =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (ULift.{u} Unit)).toRingHom) ≫
        (SpecIso (ULift.{u} Unit) (.of R)).inv := by
  simp only [affineLineOverSpecIso, Iso.trans_inv, Over.comp_left, Category.assoc,
    TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec_inv_left,
    algSpecObjIsoOverMk_inv_left, overSpecIsoOfAlgEquiv_inv_left, Over.mk_left]
  exact congrArg (_ ≫ ·) (Category.id_comp (SpecIso (ULift.{u} Unit) (.of R)).inv)

private def coefficientSpaceOverSpecIso (d : ℕ) :
    Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R)) ≅
      𝔸(ULift.{u} (Fin d); Spec (.of R)).asOver (Spec (.of R)) :=
  overSpecIsoOfAlgEquiv (MvPolynomial.renameEquiv R Equiv.ulift.symm) ≪≫
    (algSpecObjIsoOverMk (R := CommRingCat.of R)
      (.of R (MvPolynomial (ULift.{u} (Fin d)) R))).symm ≪≫
    (TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec R (ULift.{u} (Fin d))).symm

/-- Over `Spec R`, the degree-`d` Hilbert functor of `Spec R[X]` is represented by the spectrum
of the polynomial algebra on its `d` lower coefficients. -/
def affineLineRepresentableBy (d : ℕ) :
    (hilbertFunctor (Spec.algebraMap R R[X]) d).RepresentableBy
      (Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R))) :=
  ((affineLineRepresentableByOver (Spec (.of R)) d).ofIso
    (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso R) d)).ofIsoObj
      (coefficientSpaceOverSpecIso R d)

variable (A : Type u) [CommRing A] [Algebra R A]

local instance : IsAffine (Over.mk (Spec.algebraMap R A)).left :=
  inferInstanceAs (IsAffine (Spec (.of A)))

/-- The lower coefficients of a monic equation classify its degree-`d` Hilbert family
over the spectrum of an algebra. -/
def affineLineCoefficientsEquiv (d : ℕ) :
    (Fin d → A) ≃
      (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op (Over.mk (Spec.algebraMap R A))) :=
  let T := Over.mk (Spec.algebraMap R A)
  (Equiv.arrowCongr (Equiv.refl _) (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.toEquiv)
    |>.trans (affineLineSectionsEquiv T d)
    |>.trans (ambientFamilyEquiv (affineLineOverSpecIso R) d T)

/-- The coefficient equivalence transports the monic family over the affine test scheme. -/
theorem affineLineCoefficientsEquiv_apply (d : ℕ) (c : Fin d → A) :
    affineLineCoefficientsEquiv R A d c =
      (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso R) d).hom.app
        (op (Over.mk (Spec.algebraMap R A)))
        (affineLineFamilyOfSections _ (fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i))) := by
  let T := Over.mk (Spec.algebraMap R A)
  let cΓ : Fin d → Γ(T.left, ⊤) := fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i)
  calc
    affineLineCoefficientsEquiv R A d c =
        ambientFamilyEquiv (affineLineOverSpecIso R) d T (affineLineSectionsEquiv T d cΓ) :=
      -- The inverse section-ring equivalence in `arrowCongr` is induced by `ΓSpecIso.inv`.
      rfl
    _ = ambientFamilyEquiv (affineLineOverSpecIso R) d T (affineLineFamilyOfSections T cΓ) :=
      congrArg _ (affineLineSectionsEquiv_apply T cΓ)
    _ = _ := (hilbertFunctorIsoOfOverIso_hom_app (affineLineOverSpecIso R) d T _).symm

/-- The polynomial model of the base-changed line, through the affine test scheme's
global sections and the spectrum of the coefficient algebra. -/
def affineLinePolynomialIso :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≅ Spec (.of A[X]) :=
  let T := Over.mk (Spec.algebraMap R A)
  let e := Polynomial.mapEquiv (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  (Over.pullbackIsoOfRightIso (affineLineOverSpecIso R).symm T ≪≫
    affineLineBaseChangeIsoSpec T) ≪≫ Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- The forward map to the polynomial model of the base-changed line. -/
def affineLinePolynomialComparison :
    pullback (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ⟶ Spec (.of A[X]) :=
  (affineLinePolynomialIso R A).hom

instance instIsIsoAffineLinePolynomialComparison : IsIso (affineLinePolynomialComparison R A) :=
  (affineLinePolynomialIso R A).isIso_hom

/-- The comparison first changes the ambient line, then identifies its coordinate ring
and transports coefficients along the affine section isomorphism. -/
theorem affineLinePolynomialComparison_eq :
    affineLinePolynomialComparison R A =
      ((Over.pullbackIsoOfRightIso (affineLineOverSpecIso R).symm
        (Over.mk (Spec.algebraMap R A))).hom ≫
        (affineLineBaseChangeIsoSpec (Over.mk (Spec.algebraMap R A))).hom) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom)) :=
  (rfl)

/-- The comparison over an affine algebra respects the projection to its spectrum. -/
@[reassoc]
theorem affineLinePolynomialComparison_comp_algebraMap :
    affineLinePolynomialComparison R A ≫ Spec.algebraMap A A[X] =
      pullback.fst (Spec.algebraMap R A) (Spec.algebraMap R R[X]) := by
  let T := Over.mk (Spec.algebraMap R A)
  have h :
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom)) ≫
        Spec.algebraMap A A[X] =
      Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X] ≫ (Spec (.of A)).isoSpec.inv := by
    rw [Spec.algebraMap, Spec.algebraMap, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    simp [Polynomial.algebraMap_eq]
  have hproj := affineLineBaseChangeIsoSpec_hom_comp_algebraMap_assoc T
    (Spec (.of A)).isoSpec.inv
  have hcancel : T.left.isoSpec.hom ≫ (Spec (.of A)).isoSpec.inv = 𝟙 (Spec (.of A)) :=
    (Spec (.of A)).isoSpec.hom_inv_id
  rw [hcancel] at hproj
  have hproj' := hproj.trans (Category.comp_id _)
  let i : pullback T.hom (Spec.algebraMap R R[X]) ⟶
      pullback T.hom (𝔸(ULift Unit; Spec (.of R)) ↘ Spec (.of R)) :=
    (Over.pullbackIsoOfRightIso (affineLineOverSpecIso R).symm T).hom
  let j := (affineLineBaseChangeIsoSpec T).hom
  rw [affineLinePolynomialComparison_eq]
  exact (Category.assoc (i ≫ j) _ _).trans
    ((congrArg ((i ≫ j) ≫ ·) h).trans
      ((Category.assoc i j _).trans ((congrArg (i ≫ ·) hproj').trans
        (Over.pullbackIsoOfRightIso_hom_fst (affineLineOverSpecIso R).symm T))))

private lemma appTop_specMap_polynomialΓSpecIso_inv_X :
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom))).appTop
      ((Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X) =
      (Scheme.ΓSpecIso (.of Γ(Spec (.of A), ⊤)[X])).inv Polynomial.X := by
  let m := CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom)
  have h := congrArg (fun (f : .of A[X] ⟶ Γ(Spec (.of Γ(Spec (.of A), ⊤)[X]), ⊤)) ↦ f Polynomial.X)
    (Scheme.ΓSpecIso_inv_naturality m)
  dsimp only at h
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
  have hmX : m Polynomial.X = (Polynomial.X : Γ(Spec (.of A), ⊤)[X]) := Polynomial.map_X _
  rw [hmX] at h
  exact h.symm

/-- The polynomial variable pulls back from the affine-line coordinate on the ambient scheme. -/
theorem affineLinePolynomialComparison_appTop_X :
    (affineLinePolynomialComparison R A).appTop ((Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X) =
      (pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≫
        (affineLineOverSpecIso R).inv.left).appTop (coord (Spec (.of R)) (ULift.up ())) := by
  let T := Over.mk (Spec.algebraMap R A)
  let c := coord (Spec (.of R)) (ULift.up ())
  let i : pullback T.hom (Spec.algebraMap R R[X]) ⟶
      pullback T.hom (𝔸(ULift Unit; Spec (.of R)) ↘ Spec (.of R)) :=
    (Over.pullbackIsoOfRightIso (affineLineOverSpecIso R).symm T).hom
  let p := pullback.snd T.hom (𝔸(ULift Unit; Spec (.of R)) ↘ Spec (.of R))
  let j := (affineLineBaseChangeIsoSpec T).hom
  let k := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Scheme.ΓSpecIso (.of A)).inv.hom))
  let x := (Scheme.ΓSpecIso (.of A[X])).inv Polynomial.X
  have hproj : i ≫ p = pullback.snd (Spec.algebraMap R A) (Spec.algebraMap R R[X]) ≫
      (affineLineOverSpecIso R).inv.left :=
    Over.pullbackIsoOfRightIso_hom_snd (affineLineOverSpecIso R).symm T
  have hcalc : ((i ≫ j) ≫ k).appTop x = (i ≫ p).appTop c := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact congrArg i.appTop
      ((congrArg j.appTop (appTop_specMap_polynomialΓSpecIso_inv_X A)).trans
        (appTop_affineLineBaseChangeIsoSpec_hom_X T))
  exact (congrArg (fun f ↦ f.appTop x) (affineLinePolynomialComparison_eq R A)).trans
    (hcalc.trans (congrArg (fun f ↦ f.appTop c) hproj))

/-- The classified family's ideal is the pullback of the ideal generated by its monic
equation in the polynomial model. -/
@[simp↓]
theorem affineLineCoefficientsEquiv_val (d : ℕ) (c : Fin d → A) :
    (affineLineCoefficientsEquiv R A d c).val =
      (Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {TauCeti.Polynomial.monicOfCoeff c}).map
          (Scheme.ΓSpecIso (.of A[X])).inv.hom)).comap (affineLinePolynomialComparison R A) := by
  let T := Over.mk (Spec.algebraMap R A)
  let cΓ : Fin d → Γ(T.left, ⊤) := fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i)
  rw [affineLineCoefficientsEquiv_apply]
  refine (hilbertFunctorIsoOfOverIso_hom_app_val (affineLineOverSpecIso R) d T
    (affineLineFamilyOfSections T cΓ)).trans ?_
  rw [affineLineFamilyOfSections_val_eq_lineMonicIdeal, lineMonicIdeal_eq_comap,
    ← Polynomial.zeroIdealSheaf_eq_ofIdealTop]
  simp only [affineLinePolynomialComparison_eq, Scheme.IdealSheafData.comap_comp,
    Polynomial.zeroIdealSheaf_map, TauCeti.Polynomial.map_monicOfCoeff]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

/-- The inverse equivalence recovers the lower coefficients of the ideal's monic
equation in the polynomial model. -/
theorem affineLineCoefficientsEquiv_symm_apply_eq_iff (d : ℕ)
    (I : (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op (Over.mk (Spec.algebraMap R A))))
    (c : Fin d → A) :
    (affineLineCoefficientsEquiv R A d).symm I = c ↔
      I.val = (Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {TauCeti.Polynomial.monicOfCoeff c}).map
          (Scheme.ΓSpecIso (.of A[X])).inv.hom)).comap (affineLinePolynomialComparison R A) := by
  rw [Equiv.symm_apply_eq, ← affineLineCoefficientsEquiv_val]
  exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩

private theorem specOverMap_comp_coefficientSpaceOverSpecIso_appTop_coord (d : ℕ)
    (c : Fin d → A) (i : Fin d) :
    ((specOverMap (MvPolynomial.aeval c : MvPolynomial (Fin d) R →ₐ[R] A) ≫
      (coefficientSpaceOverSpecIso R d).hom).left).appTop (coord (Spec (.of R)) (ULift.up i)) =
      (Scheme.ΓSpecIso (.of A)).inv (c i) := by
  let φ : MvPolynomial (Fin d) R →ₐ[R] A := MvPolynomial.aeval c
  let ρ := (MvPolynomial.renameEquiv R
    (Equiv.ulift.symm : Fin d ≃ ULift.{u} (Fin d))).symm
  let f := CommRingCat.ofHom (φ.toRingHom.comp ρ.toRingEquiv.toRingHom)
  let x : MvPolynomial (ULift.{u} (Fin d)) R := MvPolynomial.X (ULift.up i)
  let z := coord (Spec (.of R)) (ULift.up i)
  have hleft : ((specOverMap φ) ≫ (coefficientSpaceOverSpecIso R d).hom).left =
      Spec.map f ≫ (SpecIso (ULift.{u} (Fin d)) (.of R)).inv := by
    simp only [Over.comp_left, coefficientSpaceOverSpecIso, Iso.trans_hom, Iso.symm_hom,
      specOverMap_left, overSpecIsoOfAlgEquiv_hom_left,
      algSpecObjIsoOverMk_inv_left, TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec_inv_left]
    simp only [Over.mk_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    -- The ring hom underlying the algebra equivalence is the ring hom in `f`.
    exact congrArg (Spec.map f ≫ ·) (Category.id_comp (SpecIso (ULift.{u} (Fin d)) (.of R)).inv)
  have hΓ :=
    congrArg (fun (g : .of (MvPolynomial (ULift.{u} (Fin d)) R) ⟶ Γ(Spec (.of A), ⊤)) ↦ g x)
      (Scheme.ΓSpecIso_inv_naturality f)
  calc
    _ = (Spec.map f ≫ (SpecIso (ULift.{u} (Fin d)) (.of R)).inv).appTop z :=
      congrArg (fun (g : Spec (.of A) ⟶ 𝔸(ULift (Fin d); Spec (.of R))) ↦ g.appTop z) hleft
    _ = (Spec.map f).appTop ((SpecIso (ULift.{u} (Fin d)) (.of R)).inv.appTop z) :=
      by rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    _ = (Spec.map f).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin d)) R))).inv x) :=
      congrArg (fun t ↦ (Spec.map f).appTop t) (SpecIso_inv_appTop_coord (.of R) (ULift.up i))
    _ = (Scheme.ΓSpecIso (.of A)).inv (f x) := hΓ.symm
    _ = _ := by simp [f, x, φ, ρ, MvPolynomial.renameEquiv_apply]

/-- Evaluating the coefficient variables gives the monic family with those coefficients. -/
@[simp↓]
theorem affineLineRepresentableBy_homEquiv_aeval (d : ℕ) (c : Fin d → A) :
    (affineLineRepresentableBy R d).homEquiv (specOverMap (MvPolynomial.aeval c)) =
      affineLineCoefficientsEquiv R A d c := by
  rw [affineLineCoefficientsEquiv_apply, affineLineRepresentableBy]
  simp only [Functor.RepresentableBy.ofIsoObj_homEquiv, Equiv.trans_apply, Iso.homToEquiv_apply]
  refine (Functor.RepresentableBy.ofIso_homEquiv_apply
    (affineLineRepresentableByOver (Spec (.of R)) d)
    (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso R) d) _).trans ?_
  refine congrArg _ ((affineLineRepresentableByOver_homEquiv_apply _).trans ?_)
  exact congrArg (affineLineFamilyOfSections (Over.mk (Spec.algebraMap R A)))
    (funext (specOverMap_comp_coefficientSpaceOverSpecIso_appTop_coord R A d c))

/-- Pullback of a monic family along an affine algebra map applies that map to its coefficients. -/
@[simp↓]
theorem map_affineLineCoefficientsEquiv {B : Type u} [CommRing B] [Algebra R B]
    (d : ℕ) (φ : A →ₐ[R] B) (c : Fin d → A) :
    (hilbertFunctor (Spec.algebraMap R R[X]) d).map
      (specOverMap φ).op (affineLineCoefficientsEquiv R A d c) =
        affineLineCoefficientsEquiv R B d (fun i ↦ φ (c i)) := by
  rw [← affineLineRepresentableBy_homEquiv_aeval R A d c,
    ← affineLineRepresentableBy_homEquiv_aeval R B d (fun i ↦ φ (c i)),
    ← (affineLineRepresentableBy R d).homEquiv_comp]
  apply congrArg (affineLineRepresentableBy R d).homEquiv
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, specOverMap_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun ψ : MvPolynomial (Fin d) R →ₐ[R] B ↦
    Spec.map (CommRingCat.ofHom ψ.toRingHom)) (MvPolynomial.comp_aeval c φ)

end Affine

end TauCeti.AlgebraicGeometry.Hilbert
