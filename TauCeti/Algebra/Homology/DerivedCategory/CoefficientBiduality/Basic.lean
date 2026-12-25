/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.Injective
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.MorphismProperty.Basic
import TauCeti.Algebra.Homology.LinearHomComplex.Biduality
import TauCeti.Algebra.Homology.LinearHomComplex.KInjective

/-!
# Derived biduality over self-injective coefficients

The coefficient dual of an object of the derived category of modules is its derived Hom into
the coefficient ring in degree zero. The dual of a K-projective complex is computed by its linear
dual complex, naturally in the complex (`derivedCoefficientDualQObjIso`,
`derivedCoefficientDualQObjIso_hom_naturality`). When the ring is self-injective, the coefficient
complex is K-injective. The dual of a cochain model is then computed by its linear dual complex.
The isomorphism `derivedCoefficientDualQhObjIso` intertwines duality on cochain maps with
precomposition, as expressed by `derivedCoefficientDualQhObjIso_hom_naturality`.

The signed bidual map of cochain complexes descends to a natural map from a derived object to
its double coefficient dual. This map is invertible exactly when the cohomology modules are
reflexive, with no boundedness hypothesis. The cohomology calculation is provided by
`CochainComplex.quasiIso_bidualHom_iff`. On a cochain model,
`isIso_derivedCoefficientBidual_app_Qh_iff` gives the criterion in terms of signed evaluation.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma B.1.2(1).
-/

public section

open CategoryTheory DerivedCategory Opposite

noncomputable section

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]

local notation "C" => ModuleCat R
local notation "D" => DerivedCategory C
local notation "H" => HomotopyCategory C (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
private abbrev coefficientComplex (R : Type u) [CommRing R] : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R)

local notation "S" => coefficientComplex R

/-- Derived Hom into the coefficient ring in degree zero, as a contravariant functor on the
derived category of modules. -/
def derivedCoefficientDual : Dᵒᵖ ⥤ D :=
  (derivedHom R C).flip.obj ((DerivedCategory.singleFunctor C 0).obj (ModuleCat.of R R))

/-- The coefficient dual is the specialization of derived Hom at the coefficient complex. -/
theorem derivedCoefficientDual_def :
    derivedCoefficientDual R =
      (derivedHom R C).flip.obj ((DerivedCategory.singleFunctor C 0).obj (ModuleCat.of R R)) :=
  (rfl)

/-- The derived coefficient dual of a K-projective complex, such as a bounded above complex of
projective modules, is represented by its linear dual complex. The ring is arbitrary; compare
`TauCeti.derivedCoefficientDualQhObjIso` for all complexes over a self-injective ring. -/
def derivedCoefficientDualQObjIso (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKProjective] :
    (derivedCoefficientDual R).obj (op (Q.obj K)) ≅ Q.obj (CochainComplex.linearDual R K) :=
  ((derivedHom R C).obj (op (Q.obj K))).mapIso
      ((singleFunctorIsoCompQ C 0).app (ModuleCat.of R R)) ≪≫
    derivedHomQObjIsoOfIsKProjective R K _

/-- The comparison `derivedCoefficientDualQObjIso` is the identification of the coefficient dual
with derived Hom into the coefficient ring (`derivedCoefficientDual_def`), then that of the
coefficient ring in degree zero with the class of a complex, and then the comparison of the derived
Hom out of a K-projective complex with the linear Hom complex. -/
theorem derivedCoefficientDualQObjIso_hom (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [K.IsKProjective] :
    (derivedCoefficientDualQObjIso R K).hom =
      (eqToHom (derivedCoefficientDual_def R)).app (op (Q.obj K)) ≫
        ((derivedHom R C).obj (op (Q.obj K))).map
            ((singleFunctorIsoCompQ C 0).hom.app (ModuleCat.of R R)) ≫
          (derivedHomQObjIsoOfIsKProjective R K _).hom := by
  rw [eqToHom_app]
  -- `derivedCoefficientDual_def` holds by definition, so the transport along it is an identity.
  exact (Category.id_comp _).symm

/-- Under the comparison with linear dual complexes, the derived dual of a map of K-projective
complexes is induced by precomposition. -/
@[reassoc]
theorem derivedCoefficientDualQObjIso_hom_naturality {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [K.IsKProjective] [L.IsKProjective] (φ : K ⟶ L) :
    (derivedCoefficientDual R).map (Q.map φ).op ≫ (derivedCoefficientDualQObjIso R K).hom =
      (derivedCoefficientDualQObjIso R L).hom ≫ Q.map (linearHomComplexPrecomp R φ _) :=
  -- The coefficient dual is the flipped derived Hom at the coefficient complex by definition.
  ((CommSq.mk (((derivedHom R C).map (Q.map φ).op).naturality
      ((singleFunctorIsoCompQ C 0).hom.app (ModuleCat.of R R)))).horiz_comp
    (CommSq.mk (derivedHomQObjIsoOfIsKProjective_hom_naturality_left R φ _).symm)).w.symm

variable [Module.Injective R R]

private abbrev homotopyDual : Hᵒᵖ ⥤ H :=
  (linearHomComplexHomotopyFunctor R C).flip.obj ((q).obj S)

local notation "F" => homotopyDual R
local notation "G" => derivedCoefficientDual R
local notation "I" => kInjectiveReplacement C
local notation "a" => kInjectiveReplacementAdjunction C

private instance coefficientIsKInjective : (S).IsKInjective := by
  let : Injective (ModuleCat.of R R) := Module.injective_object_of_injective_module R R
  exact CochainComplex.isKInjective_of_injective _ 0

/-- The coefficient complex already is K-injective, so its replacement unit is invertible. -/
private def coefficientReplacementIso :
    (q).obj S ≅ (I).obj ((DerivedCategory.singleFunctor C 0).obj (ModuleCat.of R R)) :=
  have : CochainComplex.IsKInjective ((q).obj S).as := coefficientIsKInjective R
  asIso ((a).unit.app ((q).obj S)) ≪≫ (I).mapIso
    ((DerivedCategory.quotientCompQhIso C).app S ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app (ModuleCat.of R R)).symm)

private theorem isIso_homotopyDual_map_unit (K : H) :
    IsIso (Qh.map ((F).map ((a).unit.app K).op)) := by
  obtain ⟨f, hf⟩ := (q).map_surjective ((a).unit.app K)
  have := quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app f hf
  have h := (isIso_Qh_map_quotient_map_iff_quasiIso _).2
    (quasiIso_linearHomComplexPrecomp R f S)
  rw [← hf]
  -- The homotopy dual on a chain map is precomposition into the coefficient complex.
  change IsIso (Qh.map
    (((linearHomComplexHomotopyFunctor R C).map ((q).map f).op).app ((q).obj S)))
  rw [← linearHomComplexHomotopyFunctor_map_app] at h
  exact h

private def replacementDualComparison : G ≅ (I).op ⋙ (F ⋙ Qh) :=
  -- Evaluating the flipped derived Hom at the coefficient object fixes its second
  -- K-injective replacement. The first replacement and the final localization stay functorial.
  Functor.isoWhiskerLeft (I).op (Functor.isoWhiskerRight
    ((linearHomComplexHomotopyFunctor R C).flip.mapIso (coefficientReplacementIso R).symm) Qh)

private def homotopyDualComparison : (Qh : H ⥤ D).op ⋙ G ≅ F ⋙ Qh := by
  let pre : (((Qh : H ⥤ D).op ⋙ (I).op) ⋙ (F ⋙ Qh)) ⟶ (𝟭 Hᵒᵖ) ⋙ (F ⋙ Qh) :=
    Functor.whiskerRight (NatTrans.op (a).unit) (F ⋙ Qh)
  have : IsIso pre := (NatTrans.isIso_iff_isIso_app pre).2 fun K ↦
    isIso_homotopyDual_map_unit R K.unop
  exact Functor.isoWhiskerLeft (Qh : H ⥤ D).op (replacementDualComparison R) ≪≫
    (Functor.associator _ _ _).symm ≪≫ asIso pre ≪≫ Functor.leftUnitor _

/-- The derived coefficient dual of the image of a cochain complex is represented by its
linear dual complex. The comparison uses the localization from the homotopy category. -/
def derivedCoefficientDualQhObjIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (G).obj (op (Qh.obj ((q).obj K))) ≅ Qh.obj ((q).obj (CochainComplex.linearDual R K)) :=
  (homotopyDualComparison R).app (op ((q).obj K))

/-- Under the comparison with linear dual complexes, the derived dual of a cochain map
is induced by precomposition. -/
@[reassoc]
theorem derivedCoefficientDualQhObjIso_hom_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) :
    (G).map (Qh.map ((q).map f)).op ≫ (derivedCoefficientDualQhObjIso R K).hom =
      (derivedCoefficientDualQhObjIso R L).hom ≫
        Qh.map ((q).map (linearHomComplexPrecomp R f
          ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R)))) := by
  -- The homotopy dual of a quotient object reduces to the quotient of its linear dual.
  simpa only [derivedCoefficientDualQhObjIso, Iso.app_hom, Functor.comp_map, Functor.op_map,
    Quiver.Hom.unop_op, homotopyDual, Functor.flip_obj_map,
    linearHomComplexHomotopyFunctor_map_app] using!
    (homotopyDualComparison R).hom.naturality ((q).map f).op

private def homotopyBidualComparison : Qh ⋙ ((G).rightOp ⋙ G) ≅ (F).rightOp ⋙ (F ⋙ Qh) :=
  let e : Qh ⋙ (G).rightOp ≅ (F).rightOp ⋙ (Qh : H ⥤ D).op :=
    Functor.isoWhiskerLeft (opOp H) (NatIso.op (homotopyDualComparison R).symm)
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (F).rightOp (homotopyDualComparison R)

@[simp]
private theorem homotopyBidualComparison_hom_app (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (homotopyBidualComparison R).hom.app ((q).obj K) =
      (G).map (derivedCoefficientDualQhObjIso R K).inv.op ≫
        (derivedCoefficientDualQhObjIso R (CochainComplex.linearDual R K)).hom := by
  -- The associators have identity components, and the homotopy dual of the quotient
  -- of K is definitionally the quotient of its linear dual.
  change 𝟙 _ ≫ (G).map (derivedCoefficientDualQhObjIso R K).inv.op ≫ 𝟙 _ ≫
    (derivedCoefficientDualQhObjIso R (CochainComplex.linearDual R K)).hom = _
  simp only [Category.id_comp]

private def homotopyBidual : Qh ⟶ (F).rightOp ⋙ (F ⋙ Qh) where
  app K := Qh.map ((q).map (CochainComplex.bidualHom K.as))
  naturality {K L} f := by
    obtain ⟨g, rfl⟩ := (q).map_surjective f
    -- After evaluating the two Hom functors, this square is the chain-level naturality square.
    have h := congrArg (fun g ↦ Qh.map ((q).map g)) (CochainComplex.bidualHom_naturality _ g)
    simp only [Functor.map_comp] at h
    rw [← linearHomComplexHomotopyFunctor_map_app R (linearHomComplexPrecomp R g S) S] at h
    simp only [Functor.comp_obj, Functor.comp_map, Functor.rightOp_map, homotopyDual,
      Functor.flip_obj_map, linearHomComplexHomotopyFunctor_map_app]
    exact h

private instance bidualLifting :
    Localization.Lifting Qh (HomotopyCategory.quasiIso C _)
      ((F).rightOp ⋙ (F ⋙ Qh)) ((G).rightOp ⋙ G) :=
  ⟨homotopyBidualComparison R⟩

/-- The natural derived biduality map over self-injective coefficients. It descends signed
evaluation on cochain complexes to the existing derived Hom into the coefficient ring. -/
def derivedCoefficientBidual : 𝟭 D ⟶ (G).rightOp ⋙ G :=
  Localization.liftNatTrans Qh (HomotopyCategory.quasiIso C _) Qh
    ((F).rightOp ⋙ (F ⋙ Qh)) (𝟭 D) ((G).rightOp ⋙ G) (homotopyBidual R)

private theorem derivedCoefficientBidual_app_Qh_comp (K : H) :
    (derivedCoefficientBidual R).app (Qh.obj K) ≫ (homotopyBidualComparison R).hom.app K =
      Qh.map ((q).map (CochainComplex.bidualHom K.as)) := by
  let e := (homotopyBidualComparison R).app K
  have h (f : Qh.obj K ⟶ ((F).rightOp ⋙ (F ⋙ Qh)).obj K) :
      (Qh.rightUnitor.hom.app K ≫ f ≫ e.inv) ≫ e.hom = f := by
    simp only [Functor.rightUnitor_hom_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp f
  rw [derivedCoefficientBidual, Localization.liftNatTrans_app]
  exact h ((homotopyBidual R).app K)

/-- On a cochain model, the derived biduality map is the image of the signed evaluation map.
The target comparison applies the two linear-dual identifications in succession. -/
@[reassoc]
theorem derivedCoefficientBidual_app_Qh (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedCoefficientBidual R).app (Qh.obj ((q).obj K)) ≫
      (G).map (derivedCoefficientDualQhObjIso R K).inv.op ≫
      (derivedCoefficientDualQhObjIso R (CochainComplex.linearDual R K)).hom =
      Qh.map ((q).map (CochainComplex.bidualHom K)) := by
  -- The homotopy double dual on a quotient model has the cochain double dual as representative.
  simpa only [homotopyBidualComparison_hom_app, HomotopyCategory.quotient_obj_as] using!
    derivedCoefficientBidual_app_Qh_comp R ((q).obj K)

/-- On a cochain model, the derived biduality map is invertible exactly when the signed
evaluation map of cochain complexes is a quasi-isomorphism. -/
theorem isIso_derivedCoefficientBidual_app_Qh_iff (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso ((derivedCoefficientBidual R).app (Qh.obj ((q).obj K))) ↔
      QuasiIso (CochainComplex.bidualHom K) := by
  rw [← isIso_comp_right_iff _ ((homotopyBidualComparison R).hom.app ((q).obj K)),
    derivedCoefficientBidual_app_Qh_comp]
  exact isIso_Qh_map_quotient_map_iff_quasiIso _

/-- Over self-injective coefficients, the derived biduality map is invertible exactly when
every cohomology module is reflexive. -/
theorem isIso_derivedCoefficientBidual_app_iff (X : D) :
    IsIso ((derivedCoefficientBidual R).app X) ↔
      ∀ n : ℤ, Module.IsReflexive R ((DerivedCategory.homologyFunctor C n).obj X) := by
  let K := (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ D).objPreimage X
  let e := (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ D).objObjPreimageIso X
  let eh : Qh.obj ((q).obj K) ≅ X := (DerivedCategory.quotientCompQhIso C).app K ≪≫ e
  rw [NatTrans.isIso_app_iff_of_iso (derivedCoefficientBidual R) eh.symm,
    isIso_derivedCoefficientBidual_app_Qh_iff, CochainComplex.quasiIso_bidualHom_iff]
  apply forall_congr'
  intro n
  let Hn := DerivedCategory.homologyFunctor C n
  let e' : Hn.obj X ≅ K.homology n :=
    Hn.mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors C n).app K
  exact ⟨fun _ ↦ Module.equiv e'.toLinearEquiv.symm,
    fun _ ↦ Module.equiv e'.toLinearEquiv⟩

end TauCeti
