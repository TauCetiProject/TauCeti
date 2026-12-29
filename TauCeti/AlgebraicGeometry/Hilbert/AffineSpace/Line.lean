/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineLine
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import Mathlib.Algebra.DualNumber
import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Hilbert.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.LocallyBijective
import TauCeti.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Hilbert families on the affine line

Over any parameter scheme, a closed subscheme of the affine line finite locally free of
constant rank `d` has a unique monic equation. Its lower coefficients determine the family.
`TauCeti.AlgebraicGeometry.Hilbert.affineLineSectionsEquiv` identifies such families with
tuples of global sections, and `TauCeti.AlgebraicGeometry.Hilbert.affineLineRepresentableByOver`
identifies the relative affine space of coefficients as a representing object over any base.

Over `Spec R`, `TauCeti.AlgebraicGeometry.Hilbert.affineLineCoefficientsEquiv` identifies
families on affine tests with their lower polynomial coefficients, and
`TauCeti.AlgebraicGeometry.Hilbert.affineLineRepresentableBy` represents the degree-`d` Hilbert
functor of `Spec R[X] → Spec R` by the spectrum of the polynomial ring in `d` variables.
The theorem `TauCeti.AlgebraicGeometry.Hilbert.exists_dualNumber_doubleOrigin` constructs
the family `X² - ε` over the dual numbers. It specializes to the doubled origin `X²`, and its
classifying point has coefficients `(-ε, 0)`.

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
  exact (affineLineBaseChangeIsoSpec_hom_appTop_ΓSpecIso_inv T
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

private def affineLineSectionsEquivOfIsAffine (T : Over S) [IsAffine T.left] (d : ℕ) :
    (Fin d → Γ(T.left, ⊤)) ≃ (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) :=
  (TauCeti.Polynomial.coeffEquivAffineLineDivisor Γ(T.left, ⊤) d).trans
    ((relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree
      (Spec.algebraMap Γ(T.left, ⊤) Γ(T.left, ⊤)[X]) d).trans (lineAffineFamilyEquiv T d).symm)

private lemma affineLineSectionsEquivOfIsAffine_val (T : Over S) [IsAffine T.left] {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineSectionsEquivOfIsAffine T d c).val = lineMonicIdeal T c := by
  rw [lineMonicIdeal_eq_comap, ← TauCeti.Polynomial.coeffEquivAffineLineDivisor_apply]
  simp only [affineLineSectionsEquivOfIsAffine, Equiv.trans_apply, lineAffineFamilyEquiv,
    hilbertFunctorObjEquivOfIso_symm_apply_val, Iso.symm_inv,
    relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree_apply_val]

/-- The family cut out by the monic polynomial with lower coefficients `c` on the
base-changed affine line over the test scheme. -/
def affineLineFamilyOfSections (T : Over S) {d : ℕ} (c : Fin d → Γ(T.left, ⊤)) :
    (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) := by
  refine ⟨lineMonicIdeal T c, (mem_hilbertSubfunctor_obj_iff _ _).mpr ?_⟩
  let U := T.left.affineCover
  let E := T.left.affineOneHypercover.over T
  have (i : E.I₀) : IsOpenImmersion (E.f i).left :=
    T.left.affineCover.map_prop i
  apply Scheme.IdealSheafData.IsFiniteLocallyFreeOfDegree.of_openCover (𝔸¹ ↘ S) d
    E.f (fun t ↦
      ⟨U.idx t, (U.covers t).choose, (U.covers t).choose_spec⟩)
  intro i
  have : IsAffine (E.X i).left := T.left.isAffine_affineCover i
  rw [lineMonicIdeal_comap, ← affineLineSectionsEquivOfIsAffine_val]
  exact (mem_hilbertSubfunctor_obj_iff _ _).mp
    (affineLineSectionsEquivOfIsAffine (E.X i) d (fun j ↦ (E.f i).left.appTop (c j))).property

/-- The ideal sheaf of a monic family is generated by the monic equation in the
base-changed affine-line coordinate. -/
@[simp]
theorem affineLineFamilyOfSections_val (T : Over S) {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineFamilyOfSections T c).val = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {linePolynomialMap T (TauCeti.Polynomial.monicOfCoeff c)}) :=
  (rfl)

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

private theorem affineLineClassifyingMapOver_app (T : Over S) (d : ℕ)
    (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
    (affineLineClassifyingMapOver d).app (op T) a =
      affineLineFamilyOfSections T (fun i ↦ a.left.appTop (coord S (ULift.up i))) := by
  exact (yonedaEquiv_symm_app_apply (affineLineUniversalFamilyOver S d) (op T) a).trans
    (map_affineLineFamilyOfSections a (fun i ↦ coord S (ULift.up i)))

private theorem isIso_affineLineClassifyingMapOver (d : ℕ) :
    IsIso (affineLineClassifyingMapOver (S := S) d) := by
  let J := Scheme.zariskiTopology.over S
  exact TauCeti.AlgebraicGeometry.isIso_of_isSheaf_of_bijective_app_of_isAffine
    (isSheaf_zariskiTopology_hilbertFunctor _ d) (affineLineClassifyingMapOver d)
    (J.yoneda.obj _).property fun T _ ↦ by
      have h (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
          (affineLineClassifyingMapOver d).app (op T) a =
            affineLineSectionsEquivOfIsAffine T d (homAsOverULiftEquiv T a) := by
        rw [affineLineClassifyingMapOver_app]
        apply Subtype.ext
        rw [affineLineSectionsEquivOfIsAffine_val, affineLineFamilyOfSections_val, ← lineMonicIdeal]
        congr 1
        funext i
        exact (homAsOverULiftEquiv_apply T a i).symm
      rw [funext h]
      exact ((homAsOverULiftEquiv T).trans (affineLineSectionsEquivOfIsAffine T d)).bijective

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

/-- Degree-`d` Hilbert families are classified by the lower coefficients of their monic equation,
over any test scheme. -/
def affineLineSectionsEquiv (T : Over S) (d : ℕ) :
    (Fin d → Γ(T.left, ⊤)) ≃ (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T) :=
  (homAsOverULiftEquiv T).symm.trans (affineLineRepresentableByOver S d).homEquiv

/-- The coefficient equivalence sends sections to their monic family. -/
@[simp↓]
theorem affineLineSectionsEquiv_apply (T : Over S) {d : ℕ}
    (c : Fin d → Γ(T.left, ⊤)) :
    affineLineSectionsEquiv T d c = affineLineFamilyOfSections T c := by
  rw [affineLineSectionsEquiv, Equiv.trans_apply, affineLineRepresentableByOver_homEquiv_apply]
  apply congrArg (affineLineFamilyOfSections T)
  funext i
  rw [← homAsOverULiftEquiv_apply, Equiv.apply_symm_apply]

/-- Taking coefficients of a monic family recovers the defining sections. -/
@[simp]
theorem affineLineSectionsEquiv_symm_apply_affineLineFamilyOfSections (T : Over S)
    {d : ℕ} (c : Fin d → Γ(T.left, ⊤)) :
    -- Match after simplification of the dependent Hilbert functor object type.
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Equiv.symm (α := no_index _) (β := no_index _) (affineLineSectionsEquiv T d))
      (affineLineFamilyOfSections T c) = c := by
  rw [← affineLineSectionsEquiv_apply, Equiv.symm_apply_apply]

/-- The coefficients of a pulled-back family are the pullbacks of its coefficients. -/
@[simp↓]
theorem affineLineSectionsEquiv_symm_apply_map {T W : Over S} {d : ℕ}
    (a : W ⟶ T) (I : (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T)) :
    (affineLineSectionsEquiv W d).symm ((hilbertFunctor (𝔸¹ ↘ S) d).map a.op I) =
      fun i ↦ a.left.appTop ((affineLineSectionsEquiv T d).symm I i) := by
  obtain ⟨c, rfl⟩ := (affineLineSectionsEquiv T d).surjective I
  rw [affineLineSectionsEquiv_apply, map_affineLineFamilyOfSections,
    affineLineSectionsEquiv_symm_apply_affineLineFamilyOfSections,
    affineLineSectionsEquiv_symm_apply_affineLineFamilyOfSections]

/-- The monic family defined by a family's coefficients is the original family. -/
@[simp↓]
theorem affineLineFamilyOfSections_affineLineSectionsEquiv_symm_apply (T : Over S)
    {d : ℕ} (I : (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T)) :
    affineLineFamilyOfSections T ((affineLineSectionsEquiv T d).symm I) = I := by
  rw [← affineLineSectionsEquiv_apply, Equiv.apply_symm_apply]

/-- A family has lower coefficients `c` exactly when it is the monic family cut out by `c`. -/
theorem affineLineSectionsEquiv_symm_apply_eq_iff (T : Over S) {d : ℕ}
    (I : (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T)) (c : Fin d → Γ(T.left, ⊤)) :
    (affineLineSectionsEquiv T d).symm I = c ↔ I = affineLineFamilyOfSections T c := by
  rw [Equiv.symm_apply_eq, affineLineSectionsEquiv_apply]

/-- The monic family with the pulled-back coordinates is classified by the original map. -/
@[simp]
theorem affineLineRepresentableByOver_homEquiv_symm_apply_affineLineFamilyOfSections
    {T : Over S} {d : ℕ} (a : T ⟶ 𝔸(ULift (Fin d); S).asOver S) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Equiv.symm (α := no_index _) (β := no_index _)
        (affineLineRepresentableByOver S d).homEquiv)
      (affineLineFamilyOfSections T (fun i ↦ a.left.appTop (coord S (ULift.up i)))) = a := by
  rw [← affineLineRepresentableByOver_homEquiv_apply, Equiv.symm_apply_apply]

/-- A monic family is recovered from the coordinates of its classifying map. -/
@[simp↓]
theorem affineLineFamilyOfSections_homEquiv_symm_apply {T : Over S} {d : ℕ}
    (I : (hilbertFunctor (𝔸¹ ↘ S) d).obj (op T)) :
    affineLineFamilyOfSections T (fun i ↦
      ((affineLineRepresentableByOver S d).homEquiv.symm I).left.appTop (coord S (ULift.up i))) =
      I := by
  rw [← affineLineRepresentableByOver_homEquiv_apply, Equiv.apply_symm_apply]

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

/-- Over `Spec R`, the degree-`d` Hilbert functor of `Spec R[X]` is represented by the spectrum
of the polynomial algebra on its `d` lower coefficients. -/
def affineLineRepresentableBy (d : ℕ) :
    (hilbertFunctor (Spec.algebraMap R R[X]) d).RepresentableBy
      (Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R))) :=
  ((affineLineRepresentableByOver (Spec (.of R)) d).ofIso
    (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso Unit R) d)).ofIsoObj
      (specMvPolynomialIsoAffineSpaceULift R (Fin d))

/-- The representing map classifies the monic family whose coefficients pull back the polynomial
variables along `a`, transported to `Spec R[X]` along `affineLineOverSpecIso Unit R`. -/
theorem affineLineRepresentableBy_homEquiv_apply {T : Over (Spec (.of R))} (d : ℕ)
    (a : T ⟶ Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R))) :
    (affineLineRepresentableBy R d).homEquiv a =
      (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso Unit R) d).hom.app (op T)
        (affineLineFamilyOfSections T (fun i ↦ a.left.appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) R))).inv (MvPolynomial.X i)))) := by
  rw [affineLineRepresentableBy]
  simp only [Functor.RepresentableBy.ofIsoObj_homEquiv, Equiv.trans_apply, Iso.homToEquiv_apply]
  refine (Functor.RepresentableBy.ofIso_homEquiv_apply
    (affineLineRepresentableByOver (Spec (.of R)) d)
    (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso Unit R) d) _).trans ?_
  refine congrArg _ ((affineLineRepresentableByOver_homEquiv_apply _).trans ?_)
  apply congrArg (affineLineFamilyOfSections T)
  funext i
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  refine (CommRingCat.comp_apply _ _ _).trans ?_
  exact congrArg (fun z : Γ((Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R))).left, ⊤) ↦
    a.left.appTop z) (specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord R (Fin d) i)

/-- The identity classifies the monic family whose coefficients are the polynomial variables. -/
theorem affineLineRepresentableBy_homEquiv_id (d : ℕ) :
    (affineLineRepresentableBy R d).homEquiv (𝟙 _) =
      (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso Unit R) d).hom.app
        (op (Over.mk (Spec.algebraMap R (MvPolynomial (Fin d) R))))
        (affineLineFamilyOfSections _ (fun i ↦
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) R))).inv (MvPolynomial.X i))) := by
  rw [affineLineRepresentableBy_homEquiv_apply]
  simp only [Over.id_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The lower coefficients of a monic equation classify its degree-`d` Hilbert family
over the spectrum of an algebra. -/
def affineLineCoefficientsEquiv (d : ℕ) :
    (Fin d → A) ≃
      (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op (Over.mk (Spec.algebraMap R A))) :=
  let T := Over.mk (Spec.algebraMap R A)
  (Equiv.arrowCongr (Equiv.refl _) (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.toEquiv)
    |>.trans (affineLineSectionsEquiv T d)
    |>.trans (hilbertFunctorObjEquivOfOverIso (affineLineOverSpecIso Unit R) d T)

/-- The coefficient equivalence transports the monic family over the affine test scheme. -/
theorem affineLineCoefficientsEquiv_apply (d : ℕ) (c : Fin d → A) :
    affineLineCoefficientsEquiv R A d c =
      (hilbertFunctorIsoOfOverIso (affineLineOverSpecIso Unit R) d).hom.app
        (op (Over.mk (Spec.algebraMap R A)))
        (affineLineFamilyOfSections _ (fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i))) := by
  let T := Over.mk (Spec.algebraMap R A)
  let sections := affineLineSectionsEquiv T d
  let transport : (hilbertFunctor (𝔸(ULift.{u} Unit; Spec (.of R)) ↘ Spec (.of R)) d).obj (op T) ≃
      (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op T) :=
    hilbertFunctorObjEquivOfOverIso (affineLineOverSpecIso Unit R) d T
  let coefficients : (Fin d → A) ≃ (Fin d → Γ(T.left, ⊤)) :=
    Equiv.arrowCongr (Equiv.refl _) (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.toEquiv
  -- Naming the factors gives the equivalence applications their common slice object.
  change ((coefficients.trans sections).trans transport) c = _
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have hc : coefficients c = fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i) :=
    funext fun i ↦ by simp [coefficients, Iso.commRingCatIsoToRingEquiv]
  rw [hc]
  exact (congrArg transport (affineLineSectionsEquiv_apply T _)).trans
    (hilbertFunctorIsoOfOverIso_hom_app (affineLineOverSpecIso Unit R) d T _).symm

/-- The classified family's ideal is the pullback of the ideal generated by its monic
equation in the polynomial model. -/
@[simp↓]
theorem affineLineCoefficientsEquiv_apply_val (d : ℕ) (c : Fin d → A) :
    (affineLineCoefficientsEquiv R A d c).val =
      (TauCeti.Polynomial.monicOfCoeff c).zeroIdealSheaf.comap
        (affineLinePolynomialIso R A).hom := by
  let T := Over.mk (Spec.algebraMap R A)
  let cΓ : Fin d → Γ(T.left, ⊤) := fun i ↦ (Scheme.ΓSpecIso (.of A)).inv (c i)
  rw [affineLineCoefficientsEquiv_apply]
  refine (congrArg Subtype.val (hilbertFunctorIsoOfOverIso_hom_app
    (affineLineOverSpecIso Unit R) d T (affineLineFamilyOfSections T cΓ))).trans ?_
  refine (hilbertFunctorObjEquivOfOverIso_apply_val (affineLineOverSpecIso Unit R) d T
    (affineLineFamilyOfSections T cΓ)).trans ?_
  rw [affineLineFamilyOfSections_val, ← lineMonicIdeal, lineMonicIdeal_eq_comap]
  simp only [affineLinePolynomialIso_hom_eq, T, cΓ, Over.mk_left]
  rw [Scheme.IdealSheafData.comap_comp, Polynomial.zeroIdealSheaf_map,
    TauCeti.Polynomial.map_monicOfCoeff]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

/-- The inverse equivalence recovers the lower coefficients of the ideal's monic
equation in the polynomial model. -/
theorem affineLineCoefficientsEquiv_symm_apply_eq_iff (d : ℕ)
    (I : (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op (Over.mk (Spec.algebraMap R A))))
    (c : Fin d → A) :
    (affineLineCoefficientsEquiv R A d).symm I = c ↔
      I.val = (TauCeti.Polynomial.monicOfCoeff c).zeroIdealSheaf.comap
        (affineLinePolynomialIso R A).hom := by
  rw [Equiv.symm_apply_eq, ← affineLineCoefficientsEquiv_apply_val]
  exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩

/-- Evaluating the coefficient variables gives the monic family with those coefficients. -/
@[simp]
theorem affineLineRepresentableBy_homEquiv_aeval (d : ℕ) (c : Fin d → A) :
    DFunLike.coe (F := no_index _) (α := no_index _) (affineLineRepresentableBy R d).homEquiv
      (specOverMap (MvPolynomial.aeval c)) =
      affineLineCoefficientsEquiv R A d c := by
  rw [affineLineRepresentableBy_homEquiv_apply, affineLineCoefficientsEquiv_apply]
  congr 2
  funext i
  rw [specOverMap_left, Spec.map_appTop_ΓSpecIso_inv]
  exact congrArg ((Scheme.ΓSpecIso (.of A)).inv) (MvPolynomial.aeval_X c i)

/-- The classifying map of the monic family evaluates the coefficient variables. -/
@[simp]
theorem affineLineRepresentableBy_homEquiv_symm_apply_affineLineCoefficientsEquiv
    (d : ℕ) (c : Fin d → A) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (Equiv.symm (α := no_index _) (β := no_index _) (affineLineRepresentableBy R d).homEquiv)
      (DFunLike.coe (F := no_index _) (α := no_index _) (affineLineCoefficientsEquiv R A d) c) =
      specOverMap (MvPolynomial.aeval c) := by
  rw [← affineLineRepresentableBy_homEquiv_aeval, Equiv.symm_apply_apply]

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

/-- Pullback along an algebra map applies that map to the coefficients recovered from a family. -/
@[simp↓]
theorem affineLineCoefficientsEquiv_symm_apply_map {B : Type u} [CommRing B] [Algebra R B]
    (d : ℕ) (φ : A →ₐ[R] B)
    (I : (hilbertFunctor (Spec.algebraMap R R[X]) d).obj (op (Over.mk (Spec.algebraMap R A)))) :
    (affineLineCoefficientsEquiv R B d).symm
      ((hilbertFunctor (Spec.algebraMap R R[X]) d).map (specOverMap φ).op I) =
        fun i ↦ φ ((affineLineCoefficientsEquiv R A d).symm I i) := by
  obtain ⟨c, rfl⟩ := (affineLineCoefficientsEquiv R A d).surjective I
  rw [map_affineLineCoefficientsEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Affine

section DualNumber

open AffineSpace DualNumber

variable (R : Type u) [CommRing R]

/-- The first-order family cut out by `X² - ε` on the affine line over the dual numbers is a
relative effective Cartier divisor of degree two. It specializes to the double origin and is
classified by the coefficient point `(-ε, 0)`. The specialization is pullback along the
augmentation of the dual numbers. -/
theorem exists_dualNumber_doubleOrigin :
    ∃ I : (hilbertFunctor (Spec.algebraMap R R[X]) 2).obj
        (op (Over.mk (Spec.algebraMap R (DualNumber R)))),
      I.val = (Polynomial.X ^ 2 - Polynomial.C (ε : DualNumber R)).zeroIdealSheaf.comap
          (affineLinePolynomialIso R (DualNumber R)).hom ∧
      I.val.IsRelativeEffectiveCartier
        (pullback.fst (Spec.algebraMap R (DualNumber R)) (Spec.algebraMap R R[X])) ∧
      ((hilbertFunctor (Spec.algebraMap R R[X]) 2).map
        (specOverMap (TrivSqZeroExt.fstHom R R R)).op I).val =
        (Polynomial.X ^ 2 : R[X]).zeroIdealSheaf.comap (affineLinePolynomialIso R R).hom ∧
      (affineLineRepresentableBy R 2).homEquiv.symm I =
        specOverMap (MvPolynomial.aeval (![-ε, 0] : Fin 2 → DualNumber R)) := by
  let c : Fin 2 → DualNumber R := ![-ε, 0]
  let I := affineLineCoefficientsEquiv R (DualNumber R) 2 c
  refine ⟨I, ?_, ?_, ?_,
    affineLineRepresentableBy_homEquiv_symm_apply_affineLineCoefficientsEquiv R (DualNumber R) 2 c⟩
  · dsimp only [I]
    rw [affineLineCoefficientsEquiv_apply_val]
    have h : TauCeti.Polynomial.monicOfCoeff c = Polynomial.X ^ 2 - Polynomial.C ε := by
      simp [TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add, Polynomial.coe_degreeLTEquiv_symm_apply,
        c, Fin.sum_univ_two, Polynomial.monomial_zero_left,
        sub_eq_add_neg]
    rw [h]
  · have hI := (mem_hilbertSubfunctor_obj_iff (Spec.algebraMap R R[X]) 2).mp I.property
    simpa only [relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree_symm_apply_val] using
      ((relativeEffectiveCartierIdealEquivFiniteLocallyFreeOfDegree
      (pullback.fst (Spec.algebraMap R (DualNumber R)) (Spec.algebraMap R R[X])) 2).symm
      ⟨I.val, hI⟩).property.1
  · dsimp only [I]
    rw [map_affineLineCoefficientsEquiv, affineLineCoefficientsEquiv_apply_val]
    have h : TauCeti.Polynomial.monicOfCoeff (fun i ↦ TrivSqZeroExt.fstHom R R R (c i)) =
        (Polynomial.X ^ 2 : R[X]) := by
      simp [TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add, Polynomial.coe_degreeLTEquiv_symm_apply,
        c, Fin.sum_univ_two]
    rw [h]

end DualNumber

end TauCeti.AlgebraicGeometry.Hilbert
