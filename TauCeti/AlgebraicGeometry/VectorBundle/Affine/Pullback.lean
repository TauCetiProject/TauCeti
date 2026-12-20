/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Base change of finite locally free sheaves on affine schemes

Global sections of a pulled-back bundle identify with extension of scalars of its global
sections.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

/-- The affine base-change comparison for the global sections of finite locally free sheaves. -/
def moduleSpecΓPullbackFiniteLocallyFreeIso {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor) ⋙
        ModuleCat.extendScalars f.hom ≅
      (FiniteLocallyFreeSheaf.pullback (Spec.map f) ⋙
        (Scheme.Modules.isFiniteLocallyFree (Spec S)).ι) ⋙ moduleSpecΓFunctor :=
  (NatIso.ofComponents
    (G := ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙
      Scheme.Modules.pullback (Spec.map f)) ⋙ moduleSpecΓFunctor)
    (fun E ↦ f.moduleSpecΓPullbackIso E.obj) fun {E F} g ↦ by
      simpa only [Functor.comp_map, ObjectProperty.ι_map,
        CommRingCat.Hom.moduleSpecΓPullbackIso_hom] using f.moduleSpecΓPullback.naturality g.hom) ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso (Spec.map f)).symm moduleSpecΓFunctor

/-- The component is the affine section comparison followed by the underlying pullback
identification. -/
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).app E =
      f.moduleSpecΓPullbackIso E.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj (Spec.map f) E).symm) := by
  ext1
  simp only [moduleSpecΓPullbackFiniteLocallyFreeIso, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, pullbackCompιIso_inv_app,
    Functor.mapIso_hom, eqToIso.hom]

/-- The forward map uses the affine section comparison and transports to the bundle pullback. -/
@[simp]
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_hom_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).hom.app E =
      (f.moduleSpecΓPullbackIso E.obj).hom ≫
        moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map f) E).symm) := by
  rw [← Iso.app_hom, moduleSpecΓPullbackFiniteLocallyFreeIso_app, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom]

/-- The inverse transports to the module pullback before undoing the affine section comparison. -/
@[simp]
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_inv_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).inv.app E =
      moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map f) E)) ≫
        (f.moduleSpecΓPullbackIso E.obj).inv := by
  rw [← Iso.app_inv, moduleSpecΓPullbackFiniteLocallyFreeIso_app, Iso.trans_inv,
    Functor.mapIso_inv, eqToIso.inv]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
