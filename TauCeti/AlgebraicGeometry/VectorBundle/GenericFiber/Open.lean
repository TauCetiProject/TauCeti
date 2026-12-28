/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

/-!
# Generic fibers of vector bundles on nonempty opens

For a nonempty open `U` of an integral scheme `X`, the generic point of `X` factors
through `U`. Evaluating bundles on `U` there keeps the coefficient field `k(X)` fixed.
This evaluation is faithful and compatible with restriction to smaller nonempty opens.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

namespace FiniteLocallyFreeSheaf

variable (U : X.Opens) [Nonempty U]

/-- Evaluate bundles on a nonempty open at the generic point of the ambient scheme.
The resulting vector spaces are over `k(X)`. -/
def genericFiberOnOpen :
    FiniteLocallyFreeSheaf U ⥤ (finiteProjectiveModules X.functionField).FullSubcategory :=
  pullback (U.fromSpecStalkOfMem (genericPoint X) (Scheme.genericPoint_mem U)) ⋙
    (finiteProjectiveEquiv X.functionField).inverse

theorem genericFiberOnOpen_def :
    genericFiberOnOpen U =
      pullback (U.fromSpecStalkOfMem (genericPoint X) (Scheme.genericPoint_mem U)) ⋙
        (finiteProjectiveEquiv X.functionField).inverse := (rfl)

instance : (genericFiberOnOpen U).Faithful := by
  let j := U.fromSpecStalkOfMem (genericPoint X) (Scheme.genericPoint_mem U)
  have hj : j ≫ U.ι = X.fromSpecStalk (genericPoint X) := U.fromSpecStalkOfMem_ι _ _
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have : QuasiCompact (j ≫ U.ι) := by rw [hj]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp _ U.ι
  unfold genericFiberOnOpen
  infer_instance

/-- Restricting to a nonempty open preserves the generic fiber over `k(X)`. -/
def genericFiberOnOpenIso :
    pullback U.ι ⋙ genericFiberOnOpen U ≅ genericFiber X :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι _ (Scheme.genericPoint_mem U)))
    (finiteProjectiveEquiv X.functionField).inverse ≪≫ eqToIso (genericFiber_def X).symm

theorem genericFiberOnOpenIso_hom_app (E : FiniteLocallyFreeSheaf X) :
    (genericFiberOnOpenIso U).hom.app E =
      eqToHom (congrArg (fun G ↦ Functor.obj G ((pullback U.ι).obj E))
        (genericFiberOnOpen_def U)) ≫
      (finiteProjectiveEquiv X.functionField).inverse.map
        ((pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι _ (Scheme.genericPoint_mem U))).hom.app E) ≫
      eqToHom (congrArg (fun G ↦ Functor.obj G E) (genericFiber_def X).symm) := by
  simp only [genericFiberOnOpenIso, genericFiberOnOpen, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, eqToIso.hom, eqToHom_app]
  -- The left transport along genericFiberOnOpen_def is the identity.
  exact (Category.id_comp _).symm

theorem genericFiberOnOpenIso_inv_app (E : FiniteLocallyFreeSheaf X) :
    (genericFiberOnOpenIso U).inv.app E =
      eqToHom (congrArg (fun G ↦ Functor.obj G E) (genericFiber_def X)) ≫
      (finiteProjectiveEquiv X.functionField).inverse.map
        ((pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι _ (Scheme.genericPoint_mem U))).inv.app E) ≫
      eqToHom (congrArg (fun G ↦ Functor.obj G ((pullback U.ι).obj E))
        (genericFiberOnOpen_def U).symm) := by
  simp [genericFiberOnOpenIso, genericFiberOnOpen, eqToHom_app]

section Restriction

variable {U V : X.Opens} [Nonempty U] [Nonempty V] {E F : FiniteLocallyFreeSheaf X}

/-- A bundle map on an open gives the same generic map after restriction to a smaller
nonempty open. Both maps are compared over the ambient function field. -/
@[simp] theorem genericFiberOnOpen_restrictOpenHom (h : V ≤ U)
    (f : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F) :
    (genericFiberOnOpenIso V).inv.app E ≫
      (genericFiberOnOpen V).map (restrictOpenHom h f) ≫
      (genericFiberOnOpenIso V).hom.app F =
    (genericFiberOnOpenIso U).inv.app E ≫ (genericFiberOnOpen U).map f ≫
      (genericFiberOnOpenIso U).hom.app F := by
  let j := V.fromSpecStalkOfMem (genericPoint X) (Scheme.genericPoint_mem V)
  let k := U.fromSpecStalkOfMem (genericPoint X) (Scheme.genericPoint_mem U)
  have hj : j ≫ V.ι = X.fromSpecStalk (genericPoint X) := V.fromSpecStalkOfMem_ι _ _
  have hk : k ≫ U.ι = X.fromSpecStalk (genericPoint X) := U.fromSpecStalkOfMem_ι _ _
  have he : j ≫ X.homOfLE h = k := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, hj, hk]
  have hw :
      (pullbackCompIsoOfEq hj).inv.app E ≫ (pullback j).map (restrictOpenHom h f) ≫
        (pullbackCompIsoOfEq hj).hom.app F =
      (pullbackCompIsoOfEq hk).inv.app E ≫ (pullback k).map f ≫
        (pullbackCompIsoOfEq hk).hom.app F := by
    apply hom_ext_of_toModuleHom_eq
    have H := Scheme.Modules.pullbackComp_conjugate_comp U.ι V.ι
      (X.fromSpecStalk (genericPoint X)) (X.homOfLE h) j k (X.homOfLE_ι h) hj he hk
      (toModuleHom f)
    simp only [← toModuleHom_restrictOpenHom] at H
    simpa [toModuleHom_def, pullback_map_hom, eqToHom_map, pullbackComp_app_hom_hom,
      pullbackComp_inv_app_hom] using H
  simp only [genericFiberOnOpenIso, genericFiberOnOpen, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_map, Category.id_comp, Category.comp_id,
    Category.assoc, cancel_epi]
  simp only [← Category.assoc, cancel_mono]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (finiteProjectiveEquiv X.functionField).inverse.map hw

end Restriction

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
