/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The pseudofunctor of invertible modules

Invertibility is stable under pullback. Restricting the quasi-coherent pseudofunctor
to this property gives the fibres of invertible sheaves and their pullback comparisons.
-/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u

/-- Invertibility as a pullback-stable property of quasi-coherent modules. -/
@[expose]
def isInvertible : qcohPseudofunctor.{u}.ObjectProperty where
  prop T := (SheafOfModules.isInvertible T.as.unop).inverseImage
    (isQuasicoherent.prop T).ι

/-- The fibrewise property is invertibility of the underlying module. -/
@[simp]
theorem isInvertible_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (M : qcohPseudofunctor.obj T) :
    isInvertible.prop T M ↔ SheafOfModules.isInvertible T.as.unop M.obj := Iff.rfl

instance : isInvertible.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := SheafOfModules.isInvertible T.as.unop) (isQuasicoherent.prop T).ι

instance : isInvertible.{u}.IsClosedUnderMapObj where
  map_obj {_ _} M hM f := by
    have : SheafOfModules.isInvertible _ M.obj := (isInvertible_prop_iff _ _).mp hM
    apply (isInvertible_prop_iff _ _).mpr
    have hp := qcohPseudofunctor_map_toFunctor_obj_obj f M
    exact (congrArg (SheafOfModules.isInvertible _) hp).mpr
      (SheafOfModules.isInvertible_pullback f.as.unop M.obj)

/-- The category-valued pseudofunctor of invertible modules and all their morphisms.
The fibre type is the full subcategory of invertible quasi-coherent modules. -/
@[expose]
noncomputable def invertiblePseudofunctor : SchPseudofunctor.{u} :=
  isInvertible.fullsubcategory

/-- The fibre consists of the invertible quasi-coherent modules. -/
@[simp]
theorem invertiblePseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    invertiblePseudofunctor.obj X = Cat.of (isInvertible.Obj X) := (rfl)

/-- The pullback functor restricts to the full subcategory of invertible modules. -/
theorem invertiblePseudofunctor_map {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    invertiblePseudofunctor.map f = (isInvertible.map f).toCatHom := (rfl)

/-- The underlying object of an invertible pullback is the quasi-coherent pullback. -/
@[simp]
theorem invertiblePseudofunctor_map_toFunctor_obj_obj
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) (M : invertiblePseudofunctor.obj X) :
    ((invertiblePseudofunctor.map f).toFunctor.obj M).obj =
      (qcohPseudofunctor.map f).toFunctor.obj M.obj := (rfl)

/-- The underlying morphism of an invertible pullback is the quasi-coherent pullback. -/
@[simp]
theorem invertiblePseudofunctor_map_toFunctor_map_hom
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    {M N : invertiblePseudofunctor.obj X} (φ : M ⟶ N) :
    ((invertiblePseudofunctor.map f).toFunctor.map φ).hom =
      (qcohPseudofunctor.map f).toFunctor.map φ.hom := (rfl)

/-- The invertible-module unit has the quasi-coherent unit as its underlying morphism. -/
@[simp]
theorem invertiblePseudofunctor_mapId_hom_toNatTrans_app_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : invertiblePseudofunctor.obj T) :
    ((invertiblePseudofunctor.mapId T).hom.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapId T).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse invertible-module unit has the inverse quasi-coherent unit underneath. -/
@[simp]
theorem invertiblePseudofunctor_mapId_inv_toNatTrans_app_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : invertiblePseudofunctor.obj T) :
    ((invertiblePseudofunctor.mapId T).inv.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapId T).inv.toNatTrans.app M.obj := (rfl)

/-- The invertible-module composition comparison retains the quasi-coherent comparison. -/
@[simp]
theorem invertiblePseudofunctor_mapComp_hom_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : invertiblePseudofunctor.obj T) :
    ((invertiblePseudofunctor.mapComp f g).hom.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapComp f g).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse invertible-module composition comparison retains the inverse underlying
quasi-coherent comparison. -/
@[simp]
theorem invertiblePseudofunctor_mapComp_inv_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : invertiblePseudofunctor.obj T) :
    ((invertiblePseudofunctor.mapComp f g).inv.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapComp f g).inv.toNatTrans.app M.obj := (rfl)

/-- The category of invertible quasi-coherent modules is the category of invertible sheaves.
The equivalence forgets the redundant quasi-coherence condition on invertible sheaves. -/
-- Both directions' morphism equations use the equivalence's object maps in their types.
@[expose]
noncomputable def invertiblePseudofunctorEquiv (X : Scheme.{u}) :
    invertiblePseudofunctor.obj (.mk (op X)) ≌ InvertibleSheaf X :=
  (ObjectProperty.iteratedFullSubcategoryEquivalence
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf) (SheafOfModules.isInvertible X)).trans
      (ObjectProperty.fullSubcategoryCongr
        (inf_eq_right.mpr (InvertibleSheaf.isInvertible_le_isQuasicoherent X)))

/-- The fibre comparison retains the underlying module. -/
@[simp]
theorem invertiblePseudofunctorEquiv_functor_obj_obj
    (X : Scheme.{u}) (M : invertiblePseudofunctor.obj (.mk (op X))) :
    ((invertiblePseudofunctorEquiv X).functor.obj M).obj = M.obj.obj := (rfl)

/-- The inverse fibre comparison views the line bundle as a quasi-coherent module. -/
@[simp]
theorem invertiblePseudofunctorEquiv_inverse_obj_obj (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((invertiblePseudofunctorEquiv X).inverse.obj L).obj =
      (InvertibleSheaf.toQuasicoherent X).obj L := (rfl)

/-- The fibre comparison retains the underlying morphism. -/
@[simp]
theorem invertiblePseudofunctorEquiv_functor_map_hom (X : Scheme.{u})
    {M N : invertiblePseudofunctor.obj (.mk (op X))} (φ : M ⟶ N) :
    ((invertiblePseudofunctorEquiv X).functor.map φ).hom = φ.hom.hom := (rfl)

/-- The inverse fibre comparison views a line-bundle morphism as quasi-coherent. -/
@[simp]
theorem invertiblePseudofunctorEquiv_inverse_map_hom (X : Scheme.{u})
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((invertiblePseudofunctorEquiv X).inverse.map φ).hom =
      (InvertibleSheaf.toQuasicoherent X).map φ := (rfl)

/-- Restricting the invertible descent pseudofunctor along `f` agrees with line-bundle pullback
under the fibre equivalences. -/
noncomputable def invertiblePseudofunctorEquivPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (invertiblePseudofunctor.map f.op.toLoc).toFunctor ⋙ (invertiblePseudofunctorEquiv X).functor ≅
      (invertiblePseudofunctorEquiv Y).functor ⋙ InvertibleSheaf.pullback f :=
  -- The fibre equivalence changes only the object-property wrapper. Both functors lift
  -- the same module pullback, with the same underlying objects and maps.
  Iso.refl _

/-- The invertible-sheaf pullback comparison is the identity on each line bundle. -/
@[simp]
theorem invertiblePseudofunctorEquivPullbackIso_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : invertiblePseudofunctor.obj (.mk (op Y))) :
    (invertiblePseudofunctorEquivPullbackIso f).hom.app M =
      𝟙 ((InvertibleSheaf.pullback f).obj ((invertiblePseudofunctorEquiv Y).functor.obj M)) := (rfl)

/-- The inverse pullback comparison is the identity on each line bundle. -/
@[simp]
theorem invertiblePseudofunctorEquivPullbackIso_inv_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : invertiblePseudofunctor.obj (.mk (op Y))) :
    (invertiblePseudofunctorEquivPullbackIso f).inv.app M =
      𝟙 ((InvertibleSheaf.pullback f).obj ((invertiblePseudofunctorEquiv Y).functor.obj M)) := (rfl)

/-- On underlying modules the invertible-sheaf pullback comparison is the identity. -/
theorem invertiblePseudofunctorEquivPullbackIso_hom_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : invertiblePseudofunctor.obj (.mk (op Y))) :
    ((invertiblePseudofunctorEquivPullbackIso f).hom.app M).hom =
      𝟙 ((Scheme.Modules.pullback f).obj M.obj.obj) := (rfl)

/-- The fibre comparison identifies the pseudofunctor unit with the pullback unit. -/
theorem invertiblePseudofunctorEquivPullbackIso_id (X : Scheme.{u})
    (M : invertiblePseudofunctor.obj (.mk (op X))) :
    (invertiblePseudofunctorEquiv X).functor.map
        ((invertiblePseudofunctor.mapId (.mk (op X))).hom.toNatTrans.app M) =
      (invertiblePseudofunctorEquivPullbackIso (𝟙 X)).hom.app M ≫
        (InvertibleSheaf.pullbackId X).hom.app
          ((invertiblePseudofunctorEquiv X).functor.obj M) := by
  apply ObjectProperty.hom_ext
  simp only [invertiblePseudofunctorEquiv_functor_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    invertiblePseudofunctorEquivPullbackIso_hom_app_hom, InvertibleSheaf.pullbackId_hom_app_hom,
    invertiblePseudofunctor_mapId_hom_toNatTrans_app_hom]
  exact qcohPseudofunctor_mapId_hom_toNatTrans_app_hom (.mk (op X)) M.obj

/-- The fibre comparison identifies the pseudofunctor composition with successive pullback. -/
theorem invertiblePseudofunctorEquivPullbackIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : invertiblePseudofunctor.obj (.mk (op Z))) :
    (invertiblePseudofunctorEquiv X).functor.map
        ((invertiblePseudofunctor.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M) ≫
      (invertiblePseudofunctorEquivPullbackIso f).hom.app
        ((invertiblePseudofunctor.map g.op.toLoc).toFunctor.obj M) ≫
      (InvertibleSheaf.pullback f).map ((invertiblePseudofunctorEquivPullbackIso g).hom.app M) =
    (invertiblePseudofunctorEquivPullbackIso (f ≫ g)).hom.app M ≫
      (InvertibleSheaf.pullbackComp f g).inv.app
        ((invertiblePseudofunctorEquiv Z).functor.obj M) := by
  apply ObjectProperty.hom_ext
  -- Compare the underlying maps before simplifying their dependent endpoints.
  let L := (InvertibleSheaf.pullback g).obj ((invertiblePseudofunctorEquiv Z).functor.obj M)
  have hid : ((InvertibleSheaf.pullback f).map (𝟙 L)).hom =
      𝟙 ((InvertibleSheaf.pullback f).obj L).obj := by
    rw [(InvertibleSheaf.pullback f).map_id, ObjectProperty.FullSubcategory.id_hom]
  have hmap : ((InvertibleSheaf.pullback f).map
        ((invertiblePseudofunctorEquivPullbackIso g).hom.app M)).hom =
      𝟙 ((InvertibleSheaf.pullback f).obj L).obj :=
    (congrArg (fun φ ↦ ((InvertibleSheaf.pullback f).map φ).hom)
      (invertiblePseudofunctorEquivPullbackIso_hom_app g M)).trans hid
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    hmap,
    invertiblePseudofunctorEquiv_functor_map_hom,
    invertiblePseudofunctor_mapComp_hom_toNatTrans_app_hom,
    invertiblePseudofunctorEquivPullbackIso_hom_app_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom]
  rw [qcohPseudofunctor_mapComp_hom_toNatTrans_app_hom g.op.toLoc f.op.toLoc M.obj]
  let k := (Scheme.Modules.pullbackComp f g).inv.app M.obj.obj
  -- Both fibre comparisons leave the underlying module pullback unchanged.
  change k ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ k
  simp

end TauCeti.AlgebraicGeometry.Descent
