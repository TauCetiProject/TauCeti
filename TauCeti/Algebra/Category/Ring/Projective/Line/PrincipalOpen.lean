/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.Ring.Projective.Line.MultiHomogeneousIdeal
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily

/-!
# Principal opens of affine space inside products of the projective line

This file constructs the functor-level geometry connecting principal opens `Spec T[1/a]` of affine
space `Spec T` (for `e : MvPolynomial ι A ≃ₐ[A] T`) with products `(ℙ¹)^ι` of the projective line
and their multihomogeneous ideal families:

* `TauCeti.projLinePow`: the functor `CommRingCat.{u} ⥤ Type (max u v)` sending `B` to
  `ι → projLine.obj B`.
* `TauCeti.projLine.unitLocus`, `TauCeti.projLine.unitLocus_mul`,
  `TauCeti.projLine.unitLocusIsoAway`: the subfunctor of `A`-algebra points `T →ₐ[A] g.obj c`
  inverting `a : T`, its multiplicativity, and its natural isomorphism with points of
  `IsLocalization.Away a L`.
* `TauCeti.projLine.affineToProjLinePow`, `TauCeti.projLine.mono_affineToProjLinePow`: the
  monomorphic embedding of affine `ι`-space into `(ℙ¹)^ι` via `projLine.affinePt`.
* `TauCeti.projLine.multiHomogeneousIdealFamily`,
  `TauCeti.projLine.multiHomogeneousIdealFamily_bot_eq_top_iff`: the `IdealFamily` on `(ℙ¹)^ι`
  associated to `Φ : MvPolynomial ι A` and `J : Ideal A`, and the identification of its unit-ideal
  locus (for `J = ⊥`, `Φ = e.symm a`) with the image of `unitLocus g a` under
  `affineToProjLinePow g e`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`New.Variety.testUnitLocus`,
`New.Variety.testUnitLocus_mul`, `New.Variety.testUnitLocus.nonempty_iso_away`,
`New.Variety.affineToLines`, `New.Variety.multihomFamily`,
`New.Variety.multihomogeneousIdeal_eq_top_iff`), generalized from `Fin d` on `TestOver A` to an
arbitrary index type `ι` and functor `g : C ⥤ CommAlgCat A`.
-/

public section

open CategoryTheory

universe w u' v' u v

namespace TauCeti

/-- The product functor `(ℙ¹)^ι : CommRingCat.{u} ⥤ Type (max u v)` sending a commutative ring
`B` to `ι → projLine.obj B`. -/
@[expose]
def projLinePow (ι : Type v) : CommRingCat.{u} ⥤ Type (max u v) where
  obj B := ι → projLine.obj B
  map f := TypeCat.ofHom fun q i ↦ projLine.map f (q i)

@[simp]
theorem projLinePow_map_apply (ι : Type v) {B B' : CommRingCat.{u}} (f : B ⟶ B')
    (q : ι → projLine.obj B) (i : ι) :
    (projLinePow ι).map f q i = projLine.map f (q i) :=
  (rfl)

namespace projLine

section UnitLocus

variable {C : Type u'} [Category.{v'} C] {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
  (g : C ⥤ CommAlgCat.{u} A)

/-- For `a : T`, the subfunctor of `A`-algebra points `ψ : T →ₐ[A] g.obj c` at which `ψ a` is a
unit. -/
def unitLocus (a : T) :
    Subfunctor (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A T))) where
  obj _ := {ψ | IsUnit (ψ.down.hom a)}
  map f _ h := h.map (g.map f).hom

@[simp]
theorem mem_unitLocus_iff (a : T) {c : C}
    (ψ : (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A T))).obj c) :
    ψ ∈ (unitLocus.{w} g a).obj c ↔ IsUnit (ψ.down.hom a) :=
  Iff.rfl

/-- The unit locus of a product is the intersection of the unit loci of its factors. -/
theorem unitLocus_mul (a b : T) :
    unitLocus.{w} g (a * b) = unitLocus.{w} g a ⊓ unitLocus.{w} g b := by
  ext c ψ
  exact (mem_unitLocus_iff g (a * b) ψ).trans
    ((congrArg IsUnit (map_mul ψ.down.hom a b)).to_iff.trans IsUnit.mul_iff)

/-- If `L` is a localization of `T` away from `a`, the functor of `A`-algebra points of `L` along
`g` is naturally isomorphic to `(unitLocus g a).toFunctor`. -/
noncomputable def unitLocusIsoAway (a : T) (L : Type u) [CommRing L] [Algebra A L] [Algebra T L]
    [IsScalarTower A T L] [IsLocalization.Away a L] :
    (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A L))) ≅
      (unitLocus.{w} g a).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun φ := ⟨⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom A T L) ≫ φ.down⟩,
        (IsLocalization.Away.algebraMap_isUnit a).map φ.down.hom⟩
      invFun ψ := ⟨CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom a ψ.property)⟩
      left_inv _ := ULift.down_injective <| CommAlgCat.hom_ext <|
        IsLocalization.algHom_ext (.powers a) <|
          AlgHom.ext fun t ↦ IsLocalization.lift_eq (M := Submonoid.powers a) _ t
      right_inv _ := Subtype.ext <| ULift.down_injective <| CommAlgCat.hom_ext <|
        AlgHom.ext fun t ↦ IsLocalization.lift_eq (M := Submonoid.powers a) _ t })
    fun _ ↦ rfl

/-- Evaluating `(unitLocusIsoAway g a L).hom` on a point `φ` precomposes `φ` with `T →ₐ[A] L`. -/
theorem unitLocusIsoAway_hom_app_apply_val (a : T) (L : Type u) [CommRing L] [Algebra A L]
    [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] (c : C)
    (φ : (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A L))).obj c) :
    ((unitLocusIsoAway.{w} g a L).hom.app c φ).val =
      ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom A T L) ≫ φ.down⟩ :=
  (rfl)

/-- Evaluating `(unitLocusIsoAway g a L).inv` on a point `ψ` lifts `ψ` along `T →ₐ[A] L`. -/
theorem unitLocusIsoAway_inv_app_apply_down (a : T) (L : Type u) [CommRing L] [Algebra A L]
    [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] (c : C)
    (ψ : (unitLocus.{w} g a).obj c) :
    ((unitLocusIsoAway.{w} g a L).inv.app c ψ).down =
      CommAlgCat.ofHom
        (IsLocalization.Away.liftAlgHom a ((mem_unitLocus_iff g a ψ.val).mp ψ.property)) :=
  (rfl)

end UnitLocus

section Embedding

variable {C : Type u'} [Category.{v'} C] {ι : Type v} {A T : Type u} [CommRing A] [CommRing T]
  [Algebra A T] (g : C ⥤ CommAlgCat.{u} A)

/-- For an `A`-algebra equivalence `e : MvPolynomial ι A ≃ₐ[A] T`, the natural embedding of
`Spec T` into `(ℙ¹)^ι` along `g`, sending `ψ : T →ₐ[A] g.obj c` to
`fun i ↦ affinePt (ψ (e (X i)))`. -/
noncomputable def affineToProjLinePow (e : MvPolynomial ι A ≃ₐ[A] T) :
    (g ⋙ uliftCoyoneda.{v}.obj (Opposite.op (CommAlgCat.of A T))) ⟶
      (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι) where
  app _ := TypeCat.ofHom fun ψ i ↦ affinePt (ψ.down.hom (e (.X i)))
  naturality _ _ f := by
    ext ψ
    funext i
    exact (map_affinePt ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f)
      (ψ.down.hom (e (.X i)))).symm

/-- Evaluating `affineToProjLinePow g e` at a point `ψ` gives `affinePt (ψ (e (X i)))` in
coordinate `i`. -/
theorem affineToProjLinePow_app_apply (e : MvPolynomial ι A ≃ₐ[A] T) (c : C)
    (ψ : (g ⋙ uliftCoyoneda.{v}.obj (Opposite.op (CommAlgCat.of A T))).obj c) (i : ι) :
    (affineToProjLinePow g e).app c ψ i = affinePt (ψ.down.hom (e (.X i))) :=
  (rfl)

/-- `affineToProjLinePow g e` is a monomorphism: an `A`-algebra map out of `T ≃ₐ[A] A[X_i]` is
determined by its values on the generators `e (X i)`. -/
instance mono_affineToProjLinePow (e : MvPolynomial ι A ≃ₐ[A] T) :
    Mono (affineToProjLinePow g e) := by
  have (c : C) : Mono ((affineToProjLinePow g e).app c) :=
    (CategoryTheory.mono_iff_injective _).mpr fun ψ χ h ↦ by
      refine ULift.down_injective <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦ ?_
      obtain ⟨p, rfl⟩ := e.surjective t
      have hcomp : ψ.down.hom.comp e.toAlgHom = χ.down.hom.comp e.toAlgHom := by
        ext i
        exact affinePt_injective (congrFun h i)
      exact AlgHom.congr_fun hcomp p
  exact NatTrans.mono_of_mono_app (affineToProjLinePow g e)

/-- The compatible family of multihomogeneous ideals on `(ℙ¹)^ι` along `g` associated to
`Φ : MvPolynomial ι A` and `J : Ideal A`. -/
noncomputable def multiHomogeneousIdealFamily [Fintype ι] (Φ : MvPolynomial ι A) (J : Ideal A) :
    IdealFamily
      (Functor.Elements.π (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι) ⋙
        g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) where
  ideal x := Φ.multiHomogeneousIdeal J (algebraMap A (g.obj x.obj))
    (fun i ↦ (unimodularRow (x.val i)).swap)
  map_eq {x y} f := by
    rw [← f.map_val]
    have h := map_multiHomogeneousIdeal_unimodularRow Φ J (algebraMap A (g.obj x.obj))
      ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f.hom) x.val
    have hcomp : ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f.hom).hom.comp
        (algebraMap A (g.obj x.obj)) = algebraMap A (g.obj y.obj) :=
      (g.map f.hom).hom.comp_algebraMap
    rw [hcomp] at h
    exact h

@[simp]
theorem multiHomogeneousIdealFamily_ideal [Fintype ι] (Φ : MvPolynomial ι A) (J : Ideal A)
    (c : C) (q : (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι).obj c) :
    (multiHomogeneousIdealFamily g Φ J).ideal (Functor.elementsMk _ c q) =
      Φ.multiHomogeneousIdeal J (algebraMap A (g.obj c)) (fun i ↦ (unimodularRow (q i)).swap) :=
  (rfl)

/-- For `J = ⊥` and `a : T`, the multihomogeneous ideal of `e.symm a` at a point `q` of `(ℙ¹)^ι`
is the unit ideal if and only if `q` lies in the image of `unitLocus g a` under
`affineToProjLinePow g e`. -/
theorem multiHomogeneousIdealFamily_bot_eq_top_iff [Fintype ι] (e : MvPolynomial ι A ≃ₐ[A] T)
    (a : T) (c : C)
    (q : (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι).obj c) :
    (multiHomogeneousIdealFamily g (e.symm a) ⊥).ideal (Functor.elementsMk _ c q) = ⊤ ↔
      q ∈ (Subfunctor.range ((unitLocus.{v} g a).ι ≫ affineToProjLinePow g e)).obj c := by
  rw [multiHomogeneousIdealFamily_ideal]
  refine (multiHomogeneousIdeal_bot_unimodularRow_eq_top_iff
    (B := (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).obj c)
    (e.symm a) (algebraMap A (g.obj c)) q).trans ?_
  constructor
  · rintro ⟨x, hx, hunit⟩
    let ψ : (g ⋙ uliftCoyoneda.{v}.obj (Opposite.op (CommAlgCat.of A T))).obj c :=
      ULift.up (CommAlgCat.ofHom ((MvPolynomial.aeval (R := A) (S₁ := g.obj c) x).comp e.symm))
    refine ⟨⟨ψ, (mem_unitLocus_iff g a ψ).mpr ?_⟩, funext fun i ↦ ?_⟩
    · simpa [ψ, MvPolynomial.aeval_def] using hunit
    · exact (affineToProjLinePow_app_apply g e c ψ i).trans (by simpa [ψ] using hx i)
  · rintro ⟨⟨⟨ψ⟩, hψ⟩, rfl⟩
    refine ⟨fun i ↦ ψ.hom (e (.X i)), fun _ ↦ rfl, ?_⟩
    have hcomp : (MvPolynomial.aeval fun i ↦ ψ.hom (e (.X i))) = ψ.hom.comp e.toAlgHom := by
      ext i
      simp
    have heval : MvPolynomial.eval₂ (algebraMap A (g.obj c)) (fun i ↦ ψ.hom (e (.X i)))
        (e.symm a) = ψ.hom a := by
      rw [← MvPolynomial.aeval_def, hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.apply_symm_apply]
    simpa [heval] using (mem_unitLocus_iff.{v} g a ⟨ψ⟩).mp hψ

end Embedding

end projLine

end TauCeti
