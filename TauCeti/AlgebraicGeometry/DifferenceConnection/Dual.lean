/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Dual
public import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# Dual rational difference connections

Realize the dual of the generic difference module on the dual bundle. Under the
identification of its generic fiber with linear forms, evaluation satisfies
`Φᵛ(φ)(Φ(v)) = σ(φ(v))`. The transpose of a rational horizontal map is horizontal,
and the transpose of a regular map is induced by the dual bundle map.
The functor `WithRationalHom.dualFunctor` corresponds under the generic fiber
equivalence to the categorical right dual, via `WithRationalHom.dualNatIso`.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 for the q-connection convention.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X} (A : RationalDifferenceConnection σ)

/-- The connection on the dual bundle with contragredient generic action. -/
-- Expose the dual bundle for dependent evaluation formulas. Use dualFunctor.obj here
-- and in dualFrobeniusIso so the endpoints of dualFunctor.map in the regular dualHom
-- agree directly. Using dual A.bundle here exhausts the elaboration budget at homMk.
-- The two bundle descriptions agree by FiniteLocallyFreeSheaf.dualFunctor_obj.
@[expose]
def dual : RationalDifferenceConnection σ :=
  ofGenericFiberIso (FiniteLocallyFreeSheaf.dualFunctor.obj (Opposite.op A.bundle))
    A.toFrobeniusModule.obj.dual A.bundle.dualGenericFiberEquiv.toModuleIso

/-- The dual connection is the model of the dual module on the dual bundle. -/
theorem dual_eq_ofGenericFiberIso :
    A.dual = ofGenericFiberIso (FiniteLocallyFreeSheaf.dual A.bundle)
      A.toFrobeniusModule.obj.dual A.bundle.dualGenericFiberEquiv.toModuleIso := (rfl)

@[simp] theorem dual_bundle : A.dual.bundle = FiniteLocallyFreeSheaf.dual A.bundle := rfl

/-- The dual connection arrow transports the inverse linearization of the dual module. -/
theorem dual_connectionIso_hom_hom :
    A.dual.connectionIso.hom.hom =
      A.bundle.dualGenericFiberEquiv.toModuleIso.hom ≫
        A.toFrobeniusModule.obj.dual.linearization.inv ≫
        (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map
          A.bundle.dualGenericFiberEquiv.toModuleIso.inv ≫
        (genericFiberPullbackIso σ.hom (FiniteLocallyFreeSheaf.dual A.bundle)).hom := by
  exact ofGenericFiberIso_connectionIso_hom_hom (FiniteLocallyFreeSheaf.dual A.bundle)
    A.toFrobeniusModule.obj.dual A.bundle.dualGenericFiberEquiv.toModuleIso

/-- On the generic fiber, the dual linearization is conjugated by the dual bundle comparison. -/
@[simp] theorem dual_genericLinearization_hom :
    A.dual.genericLinearization.hom =
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map
          A.bundle.dualGenericFiberEquiv.toModuleIso.hom ≫
        A.toFrobeniusModule.obj.dual.linearization.hom ≫
          A.bundle.dualGenericFiberEquiv.toModuleIso.inv := by
  exact ofGenericFiberIso_genericLinearization_hom (FiniteLocallyFreeSheaf.dual A.bundle)
    A.toFrobeniusModule.obj.dual A.bundle.dualGenericFiberEquiv.toModuleIso

/-- Generic fiber identifies the dual connection with the dual difference module. -/
def dualFrobeniusIso : A.dual.toFrobeniusModule.obj ≅ A.toFrobeniusModule.obj.dual :=
  toFrobeniusModuleOfGenericFiberIso (FiniteLocallyFreeSheaf.dualFunctor.obj (Opposite.op A.bundle))
    A.toFrobeniusModule.obj.dual A.bundle.dualGenericFiberEquiv.toModuleIso

@[simp] theorem dualFrobeniusIso_hom_hom_f :
    A.dualFrobeniusIso.hom.hom.f = A.bundle.dualGenericFiberEquiv.toModuleIso.hom := by
  exact toFrobeniusModuleOfGenericFiberIso_hom_hom_f _ _ _

@[simp] theorem dualFrobeniusIso_inv_hom_f :
    A.dualFrobeniusIso.inv.hom.f = A.bundle.dualGenericFiberEquiv.toModuleIso.inv := by
  exact toFrobeniusModuleOfGenericFiberIso_inv_hom_f _ _ _

/-- The generic fiber comparison sends the Frobenius on the dual bundle to the
dual Frobenius on all linear forms. -/
@[simp↓] theorem dualGenericFiberEquiv_dual_frobenius
    (φ : ((genericFiber X).obj (FiniteLocallyFreeSheaf.dual A.bundle)).obj) :
    A.bundle.dualGenericFiberEquiv (A.dual.toFrobeniusModule.obj.frobenius φ) =
      A.toFrobeniusModule.obj.dualFrobenius (A.bundle.dualGenericFiberEquiv φ) := by
  have h := FrobeniusModuleCat.map_frobenius A.dualFrobeniusIso.hom φ
  rw [A.toFrobeniusModule.obj.frobenius_dual] at h
  -- The dual carrier is Module.Dual, and toModuleIso.hom acts by dualGenericFiberEquiv.
  erw [dualFrobeniusIso_hom_hom_f] at h
  exact h

/-- The generic evaluation pairing is compatible with the two Frobenius operators. -/
@[simp↓] theorem dual_frobenius_apply_frobenius
    (φ : ((genericFiber X).obj (FiniteLocallyFreeSheaf.dual A.bundle)).obj)
    (v : ((genericFiber X).obj A.bundle).obj) :
    A.bundle.dualGenericFiberEquiv (A.dual.toFrobeniusModule.obj.frobenius φ)
      (A.toFrobeniusModule.obj.frobenius v) =
    σ.hom.functionFieldMap.hom (A.bundle.dualGenericFiberEquiv φ v) := by
  rw [dualGenericFiberEquiv_dual_frobenius, FrobeniusModuleCat.dualFrobenius_apply_frobenius]

variable {A} {B : RationalDifferenceConnection σ}

namespace WithRationalHom

variable {E F : WithRationalHom σ}

/-- The canonical isomorphism from the generic difference module of `E.dual` to the right
dual of the generic difference module of `E` in finite projective difference modules. -/
def dualComparison (E : WithRationalHom σ) :
    (genericFiberFunctor σ).obj ((toWithRationalHom σ).obj E.dual) ≅
      ((genericFiberFunctor σ).obj E)ᘁ :=
  (FrobeniusModuleCat.isFiniteProjective _).isoMk E.dualFrobeniusIso

/-- Transpose rational horizontal maps via the categorical right mate. -/
def dualHom (f : E ⟶ F) :
    (toWithRationalHom σ).obj F.dual ⟶ (toWithRationalHom σ).obj E.dual :=
  InducedCategory.homMk ((F.dualComparison).hom ≫ (f.hom)ᘁ ≫ (E.dualComparison).inv)

@[simp] theorem dualHom_hom (f : E ⟶ F) :
    (dualHom f).hom = F.dualComparison.hom ≫ (f.hom)ᘁ ≫ E.dualComparison.inv := (rfl)

variable (σ) in
/-- The categorical dual of the generic difference module, contravariant in the connection. -/
-- The components of dualNatIso are typed by the categorical right dual.
@[expose]
def genericDualFunctor : (WithRationalHom σ)ᵒᵖ ⥤
    (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  (genericFiberFunctor σ).op ⋙
    (rightDualFunctor _ ⋙ unmopFunctor _).leftOp

@[simp] theorem genericDualFunctor_obj (E : (WithRationalHom σ)ᵒᵖ) :
    (genericDualFunctor σ).obj E = ((genericFiberFunctor σ).obj E.unop)ᘁ := (rfl)

@[simp] theorem genericDualFunctor_map {E F : (WithRationalHom σ)ᵒᵖ} (f : E ⟶ F) :
    (genericDualFunctor σ).map f = ((genericFiberFunctor σ).map f.unop)ᘁ := (rfl)

variable (σ) in
/-- Dualize rational horizontal maps by taking the right mate in difference modules. -/
-- Expose the object projection for the map formula on dual connections.
@[expose]
def dualFunctor : (WithRationalHom σ)ᵒᵖ ⥤ WithRationalHom σ :=
  Functor.liftOfFaithful (genericDualFunctor σ) (genericFiberFunctor σ)
    (fun E ↦ (toWithRationalHom σ).obj E.unop.dual) (fun E ↦ E.unop.dualComparison)
    (fun _ _ f ↦ ⟨dualHom f.unop, dualHom_hom f.unop⟩)

variable (σ) in
/-- Generic fiber commutes with the dual functor. -/
def dualNatIso : dualFunctor σ ⋙ genericFiberFunctor σ ≅ genericDualFunctor σ :=
  Functor.liftOfFaithfulCompIso (genericDualFunctor σ) (genericFiberFunctor σ)
    (fun E ↦ (toWithRationalHom σ).obj E.unop.dual) (fun E ↦ E.unop.dualComparison)
    (fun _ _ f ↦ ⟨dualHom f.unop, dualHom_hom f.unop⟩)

@[simp] theorem dualFunctor_obj (E : (WithRationalHom σ)ᵒᵖ) :
    (dualFunctor σ).obj E = (toWithRationalHom σ).obj E.unop.dual := rfl

@[simp] theorem dualFunctor_map {E F : (WithRationalHom σ)ᵒᵖ} (f : E ⟶ F) :
    (dualFunctor σ).map f = dualHom f.unop := by
  unfold dualFunctor
  apply Functor.liftOfFaithful_map_eq
  exact dualHom_hom f.unop

@[simp] theorem dualHom_id (E : WithRationalHom σ) : dualHom (𝟙 E) = 𝟙 _ := by
  have h := (dualFunctor σ).map_id (Opposite.op E)
  rw [dualFunctor_map] at h
  exact h

@[simp] theorem dualHom_comp {G : WithRationalHom σ} (f : E ⟶ F) (g : F ⟶ G) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f := by
  have h := (dualFunctor σ).map_comp g.op f.op
  rw [dualFunctor_map, dualFunctor_map, dualFunctor_map] at h
  exact h

@[simp] theorem dualNatIso_hom_app (E : (WithRationalHom σ)ᵒᵖ) :
    (dualNatIso σ).hom.app E = E.unop.dualComparison.hom := by
  unfold dualNatIso
  exact Functor.liftOfFaithfulCompIso_hom_app _ _ _ _ _ E

@[simp] theorem dualNatIso_inv_app (E : (WithRationalHom σ)ᵒᵖ) :
    (dualNatIso σ).inv.app E = E.unop.dualComparison.inv := by
  unfold dualNatIso
  exact Functor.liftOfFaithfulCompIso_inv_app _ _ _ _ _ E

/-- The comparison is natural in rational horizontal maps. -/
@[reassoc] theorem dualComparison_naturality (f : E ⟶ F) :
    (genericFiberFunctor σ).map (dualHom f) ≫ E.dualComparison.hom =
      F.dualComparison.hom ≫ ((genericFiberFunctor σ).map f)ᘁ := by
  have h := (dualNatIso σ).hom.naturality f.op
  rw [Functor.comp_map, dualFunctor_map, dualNatIso_hom_app, dualNatIso_hom_app,
    genericDualFunctor_map] at h
  exact h

@[simp] theorem dualComparison_hom_hom_hom_f (E : WithRationalHom σ) :
    E.dualComparison.hom.hom.hom.f = E.bundle.dualGenericFiberEquiv.toModuleIso.hom := by
  unfold dualComparison
  -- Forget the full subcategory and identify the right dual with the dual module.
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, dualFrobeniusIso_hom_hom_f]

@[simp] theorem dualComparison_inv_hom_hom_f (E : WithRationalHom σ) :
    E.dualComparison.inv.hom.hom.f = E.bundle.dualGenericFiberEquiv.toModuleIso.inv := by
  unfold dualComparison
  -- The inverse in the full subcategory projects to the inverse Frobenius comparison.
  erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, dualFrobeniusIso_inv_hom_f]

/-- The categorical dual of a horizontal map acts on the generic fiber by precomposition. -/
@[simp↓] theorem dualGenericFiberEquiv_fiberMap_dualHom (f : E ⟶ F)
    (φ : ((genericFiber X).obj (FiniteLocallyFreeSheaf.dual F.bundle)).obj) :
    E.bundle.dualGenericFiberEquiv ((fiberMap (dualHom f)).hom φ) =
      (fiberMap f).hom.hom.dualMap (F.bundle.dualGenericFiberEquiv φ) := by
  have h := congrArg (fun u ↦ u.hom.hom.f) (dualComparison_naturality f)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.comp_hom_f,
    dualComparison_hom_hom_hom_f, dualComparison_hom_hom_hom_f] at h
  rw [ObjectProperty.FullSubcategory.rightAdjointMate_hom_hom_f,
    genericFiberFunctor_map, genericFiberFunctor_map] at h
  rw [fiberMap_hom, fiberMap_hom]
  -- The two comparison maps evaluate by the dual generic-fiber equivalences.
  exact congrArg (fun u ↦ u.hom φ) h

end WithRationalHom

/-- Dual bundle maps induce the transpose on rational horizontal maps. -/
theorem genericFiber_map_dual (f : A ⟶ B) :
    (genericFiber X).map (FiniteLocallyFreeSheaf.dualFunctor.map f.hom.hom.op) =
      WithRationalHom.fiberMap (WithRationalHom.dualHom ((toWithRationalHom σ).map f)) := by
  apply ObjectProperty.hom_ext
  ext φ
  apply A.bundle.dualGenericFiberEquiv.injective
  -- Both maps use the same dual bundle after reducing the object of toWithRationalHom.
  erw [dualGenericFiberEquiv_naturality, WithRationalHom.dualGenericFiberEquiv_fiberMap_dualHom,
    toWithRationalHom_map_fiberMap]
  rfl

/-- The regular horizontal map `B.dual ⟶ A.dual` given by the dual bundle map of `f`. -/
def dualHom (f : A ⟶ B) : B.dual ⟶ A.dual :=
  homMk (E := B.dual) (F := A.dual) (FiniteLocallyFreeSheaf.dualFunctor.map f.hom.hom.op)
    (comm_of_genericFiber_map_eq (E := B.dual) (F := A.dual)
      (WithRationalHom.dualHom ((toWithRationalHom σ).map f))
      (genericFiber_map_dual f))

@[simp] theorem dualHom_hom_hom (f : A ⟶ B) :
    (dualHom f).hom.hom = FiniteLocallyFreeSheaf.dualFunctor.map f.hom.hom.op := by
  unfold dualHom
  exact homMk_hom_hom _ _

@[simp] theorem toWithRationalHom_map_dualHom (f : A ⟶ B) :
    (toWithRationalHom σ).map (dualHom f) =
      WithRationalHom.dualHom ((toWithRationalHom σ).map f) := by
  apply (toWithRationalHom_map_eq_iff (E := B.dual) (F := A.dual) _ _).mpr
  rw [dualHom_hom_hom]
  exact genericFiber_map_dual f

variable (σ) in
/-- Dualize a regular horizontal morphism by the dual bundle map. -/
-- Expose the object projection for the map formula on dual connections.
@[expose]
def dualFunctor : (RationalDifferenceConnection σ)ᵒᵖ ⥤ RationalDifferenceConnection σ :=
  Functor.Faithful.div ((toWithRationalHom σ).op ⋙ WithRationalHom.dualFunctor σ)
    (toWithRationalHom σ) (fun E ↦ E.unop.dual) (fun _ ↦ rfl)
    (fun f ↦ dualHom f.unop) (fun {_ _ f} ↦ heq_of_eq <| by
      rw [Functor.comp_map, WithRationalHom.dualFunctor_map, Functor.op_map,
        Quiver.Hom.unop_op, toWithRationalHom_map_dualHom])

@[simp] theorem dualFunctor_obj (E : (RationalDifferenceConnection σ)ᵒᵖ) :
    (dualFunctor σ).obj E = E.unop.dual := rfl

@[simp] theorem dualFunctor_map {E F : (RationalDifferenceConnection σ)ᵒᵖ} (f : E ⟶ F) :
    (dualFunctor σ).map f = dualHom f.unop := rfl

@[simp] theorem dualHom_id (A : RationalDifferenceConnection σ) : dualHom (𝟙 A) = 𝟙 _ :=
  (dualFunctor σ).map_id (Opposite.op A)

@[simp] theorem dualHom_comp {C : RationalDifferenceConnection σ} (f : A ⟶ B) (g : B ⟶ C) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f :=
  (dualFunctor σ).map_comp g.op f.op

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
