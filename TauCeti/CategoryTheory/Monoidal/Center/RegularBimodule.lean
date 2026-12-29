/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Bimodule.Functor
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Bimodule endofunctors of the regular bimodule are the Drinfeld centre

A monoidal category `C` is a bimodule category over itself, acting on the left and on the right
by the tensor product (Mathlib's `MonoidalCategory.selfLeftAction` and
`MonoidalCategory.selfRightAction`), with the associator as middle associativity constraint
(`TauCeti.regularBimoduleAction`). A bimodule endofunctor of this regular bimodule is a
`TauCeti.BimoduleFunctor C C`: a functor `F : C ⥤ C` with left lineators
`μₗ F c m : c ⊗ F m ≅ F (c ⊗ m)` and right lineators `μᵣ F m d : F m ⊗ d ≅ F (m ⊗ d)`, coherent
in the sense of Mathlib's `Functor.LeftLinear` and `Functor.RightLinear`, which commute with
each other through the associator. Its morphisms are the natural transformations commuting with
both families of lineators.

This file proves that these bimodule endofunctors are the objects of the Drinfeld centre
(`TauCeti.BimoduleFunctor.centerEquivalence : Center C ≌ BimoduleFunctor C C`):

* an object `Z` of the centre gives the functor `tensorRight Z.1`, whose left lineators are
  associators and whose right lineators move `Z` past the new tensor factor with the
  half-braiding of `Z` (`TauCeti.BimoduleFunctor.ofCenter`);
* a bimodule endofunctor `F` gives the object `F 𝟙` of the centre, with half-braiding
  `F 𝟙 ⊗ U ≅ F U ≅ U ⊗ F 𝟙` built from the right and left lineators at the unit
  (`TauCeti.BimoduleFunctor.centerHalfBraiding`, `TauCeti.BimoduleFunctor.toCenter`);
* every bimodule endofunctor `F` is tensoring on the right with `F 𝟙`, through the natural
  isomorphism `U ⊗ F 𝟙 ≅ F U` given by the left lineators at the unit
  (`CategoryTheory.Functor.LeftLinear.μₗUnitNatIso`), which is the counit of the equivalence.

No linearity, rigidity or finiteness is assumed. For tensor categories this is the description
of the centre as the dual category of `C` with respect to its regular bimodule structure. The
compatibility of the equivalence with composition of functors, which identifies the bimodule
autoequivalences of the regular bimodule with the invertible objects of the centre, is not treated
here.

The left lineators of `tensorRight Z.1` are those of `MonoidalCategory.tensorRightLeftLinear`;
its right lineators are `CategoryTheory.HalfBraiding.tensorRightRightLinear`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.1.7
  (bimodule categories) and §7.13 (the centre as a dual category).
-/

public section

universe v u

namespace CategoryTheory.HalfBraiding

open MonoidalCategory Functor.LaxRightLinear Functor.OplaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] {X : C}

/-- The lax right-linear structure on `tensorRight X` induced by a half-braiding on `X`; its
lineators are invertible, see `CategoryTheory.HalfBraiding.tensorRightRightLinear`. -/
@[instance_reducible]
private def tensorRightLaxRightLinear (b : HalfBraiding X) :
    (tensorRight X).LaxRightLinear C where
  μᵣ m d := (α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv
  μᵣ_naturality_right m c c' f := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionHomRight, Functor.flip_obj_map, curriedTensor_map_app]
    calc _ = (α_ m X c).hom ≫ m ◁ (X ◁ f ≫ (b.β c').hom) ≫ (α_ m c' X).inv := by monoidal
      _ = _ := by rw [b.naturality]; monoidal
  μᵣ_naturality_left f c := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      Functor.flip_obj_map, curriedTensor_map_app, selfRightAction_actionHomLeft]
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  μᵣ_associativity m c c' := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionAssocIso_hom, Functor.flip_obj_map, curriedTensor_map_app,
      selfRightAction_actionHomLeft]
    rw [b.monoidal]
    monoidal
  μᵣ_unitality m := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app]
    rw [b.β_tensorUnit_hom]
    monoidal

private theorem tensorRightLaxRightLinear_μᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightLaxRightLinear
    μᵣ (tensorRight X) m d = (α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv := by
  rfl

private theorem isIso_tensorRightLaxRightLinear_μᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightLaxRightLinear
    IsIso (μᵣ (tensorRight X) m d) := by
  let := b.tensorRightLaxRightLinear
  rw [tensorRightLaxRightLinear_μᵣ]
  infer_instance

/-- Tensoring on the right with an object `X` carrying a half-braiding `b` is right-linear for the
right action of `C` on itself: the lineator `(m ⊗ X) ⊗ d ≅ (m ⊗ d) ⊗ X` moves `X` past `d` with
`b.β d`. -/
@[instance_reducible]
noncomputable def tensorRightRightLinear (b : HalfBraiding X) :
    (tensorRight X).RightLinear C :=
  letI := b.tensorRightLaxRightLinear
  haveI := b.isIso_tensorRightLaxRightLinear_μᵣ
  Functor.RightLinear.ofLaxRightLinear (tensorRight X)

/-- The lineators of `CategoryTheory.HalfBraiding.tensorRightRightLinear`. -/
theorem tensorRightRightLinear_μᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightRightLinear
    μᵣ (tensorRight X) m d = (α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv := by
  let := b.tensorRightLaxRightLinear
  have := b.isIso_tensorRightLaxRightLinear_μᵣ
  exact (Functor.RightLinear.ofLaxRightLinear_μᵣ (tensorRight X) m d).trans
    (b.tensorRightLaxRightLinear_μᵣ m d)

/-- The oplax lineators of `CategoryTheory.HalfBraiding.tensorRightRightLinear`, which move `X`
back past `d` with the inverse of the half-braiding. -/
theorem tensorRightRightLinear_δᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightRightLinear
    δᵣ (tensorRight X) m d = (α_ m d X).hom ≫ m ◁ (b.β d).inv ≫ (α_ m X d).inv := by
  let := b.tensorRightLaxRightLinear
  have := b.isIso_tensorRightLaxRightLinear_μᵣ
  refine (Functor.RightLinear.ofLaxRightLinear_δᵣ (tensorRight X) m d).trans
    (IsIso.inv_eq_of_hom_inv_id ?_)
  rw [b.tensorRightLaxRightLinear_μᵣ m d]
  simp

end CategoryTheory.HalfBraiding

namespace TauCeti

open CategoryTheory MonoidalCategory
open Functor.LeftLinear Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.RightLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BimoduleFunctor

section Regular

variable (F : BimoduleFunctor C C)

/-- The left and right lineators at the unit of a bimodule endofunctor of the regular bimodule
are related through the associator. This is `μₗUnitIso_hom_actionHomLeft_μᵣ` for the action of
`C` on itself. -/
@[reassoc]
theorem μₗUnitIso_hom_whiskerRight_μᵣ (U U' : C) :
    (μₗUnitIso F.toFunctor U).hom ▷ U' ≫ μᵣ F.toFunctor U U' =
      (α_ U _ U').hom ≫ U ◁ (μᵣUnitIso F.toFunctor U').hom ≫ μₗ F.toFunctor U U' := by
  simpa only [selfRightAction_actionHomLeft, selfLeftAction_actionHomRight,
    regularBimoduleAction_χ] using F.μₗUnitIso_hom_actionHomLeft_μᵣ U U'

variable {F} in
/-- `actionHomLeft_app_comp_μᵣUnitIso_hom` for the action of `C` on itself, restated with `▷`. -/
@[reassoc (attr := simp)]
theorem app_whiskerRight_comp_μᵣUnitIso_hom {G : BimoduleFunctor C C} (τ : F ⟶ G) (U : C) :
    τ.hom.app (𝟙_ C) ▷ U ≫ (μᵣUnitIso G.toFunctor U).hom =
      (μᵣUnitIso F.toFunctor U).hom ≫ τ.hom.app U :=
  actionHomLeft_app_comp_μᵣUnitIso_hom τ U

/-- The half-braiding `F 𝟙 ⊗ U ≅ F U ≅ U ⊗ F 𝟙` on the value of `F` at the unit, composed of
the right lineator and the inverse of the left lineator at the unit. -/
def centerHalfBraiding : HalfBraiding (F.toFunctor.obj (𝟙_ C)) where
  β U := μᵣUnitIso F.toFunctor U ≪≫ (μₗUnitIso F.toFunctor U).symm
  monoidal U U' := by
    rw [← cancel_mono (μₗUnitIso F.toFunctor (U ⊗ U')).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [μᵣUnitIso_tensor_hom, μₗUnitIso_tensor_hom, selfLeftAction_actionObj,
      selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso,
      selfRightAction_actionAssocIso_hom, selfRightAction_actionHomLeft,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_inv_hom_assoc,
      ← μₗUnitIso_hom_whiskerRight_μᵣ, comp_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  naturality {U U'} f := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp_μᵣUnitIso_hom_assoc,
      μₗUnitIso_inv_naturality, selfLeftAction_actionHomLeft, Category.assoc]

@[simp]
theorem centerHalfBraiding_β_hom (U : C) :
    (F.centerHalfBraiding.β U).hom =
      (μᵣUnitIso F.toFunctor U).hom ≫ (μₗUnitIso F.toFunctor U).inv := (rfl)

end Regular

variable (C) in
/-- The functor sending a bimodule endofunctor `F` of the regular bimodule to its value `F 𝟙` at
the unit, with the half-braiding `TauCeti.BimoduleFunctor.centerHalfBraiding`. -/
@[expose, simps]
def toCenter : BimoduleFunctor C C ⥤ Center C where
  obj F := ⟨F.toFunctor.obj (𝟙_ C), F.centerHalfBraiding⟩
  map {F G} τ :=
    { f := τ.hom.app (𝟙_ C)
      comm U := by
        simp only [centerHalfBraiding_β_hom, app_whiskerRight_comp_μᵣUnitIso_hom_assoc,
          app_comp_μₗUnitIso_inv, selfLeftAction_actionHomRight, Category.assoc] }

/-- The half-braiding of `(toCenter C).obj F`. -/
theorem toCenter_obj_β_hom (F : BimoduleFunctor C C) (U : C) :
    (((toCenter C).obj F).2.β U).hom =
      (μᵣUnitIso F.toFunctor U).hom ≫ (μₗUnitIso F.toFunctor U).inv := (rfl)

variable (C) in
/-- The functor sending an object `Z` of the centre to tensoring on the right with `Z`, as a
bimodule endofunctor of the regular bimodule: the left lineators are associators and the right
lineators use the half-braiding of `Z`. -/
@[expose, simps! obj_toFunctor_obj obj_toFunctor_map map_hom_app]
noncomputable def ofCenter : Center C ⥤ BimoduleFunctor C C where
  obj Z :=
    { toFunctor := tensorRight Z.1
      rightLinear := Z.2.tensorRightRightLinear
      mixed c m d := by
        rw [tensorRight_μₗ, tensorRight_μₗ, Z.2.tensorRightRightLinear_μᵣ,
          Z.2.tensorRightRightLinear_μᵣ, regularBimoduleAction_χ]
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app, selfRightAction_actionHomLeft,
          selfLeftAction_actionHomRight]
        monoidal }
  map {Z Z'} f :=
    { hom := (tensoringRight C).map f.f
      isLeftLinear := ⟨fun c m ↦ by
        dsimp only [Functor.flip_map_app, curriedTensor_obj_map, selfLeftAction_actionObj,
          selfLeftAction_actionHomRight]
        rw [tensorRight_μₗ, tensorRight_μₗ, associator_inv_naturality_right]⟩
      μᵣ_comp_app m d := by
        rw [Z.2.tensorRightRightLinear_μᵣ, Z'.2.tensorRightRightLinear_μᵣ]
        dsimp only [Functor.flip_map_app, curriedTensor_obj_map, selfRightAction_actionHomLeft]
        calc _ = (α_ m Z.1 d).hom ≫ m ◁ ((Z.2.β d).hom ≫ d ◁ f.f) ≫ (α_ m d Z'.1).inv := by
              monoidal
          _ = _ := by rw [← f.comm]; monoidal }

@[simp]
theorem ofCenter_obj_μₗ (Z : Center C) (c m : C) :
    μₗ ((ofCenter C).obj Z).toFunctor c m = (α_ c m Z.1).inv :=
  tensorRight_μₗ Z.1 c m

@[simp]
theorem ofCenter_obj_δₗ (Z : Center C) (c m : C) :
    δₗ ((ofCenter C).obj Z).toFunctor c m = (α_ c m Z.1).hom :=
  tensorRight_δₗ Z.1 c m

@[simp]
theorem ofCenter_obj_μᵣ (Z : Center C) (m d : C) :
    μᵣ ((ofCenter C).obj Z).toFunctor m d =
      (α_ m Z.1 d).hom ≫ m ◁ (Z.2.β d).hom ≫ (α_ m d Z.1).inv :=
  Z.2.tensorRightRightLinear_μᵣ m d

@[simp]
theorem ofCenter_obj_δᵣ (Z : Center C) (m d : C) :
    δᵣ ((ofCenter C).obj Z).toFunctor m d =
      (α_ m d Z.1).hom ≫ m ◁ (Z.2.β d).inv ≫ (α_ m Z.1 d).inv :=
  Z.2.tensorRightRightLinear_δᵣ m d

variable (C) in
/-- The unit of `TauCeti.BimoduleFunctor.centerEquivalence`: an object `Z` of the centre
is isomorphic to `𝟙 ⊗ Z` with the half-braiding recovered from `tensorRight Z`, by the inverse of
the left unitor. -/
noncomputable def centerUnitIso : 𝟭 (Center C) ≅ ofCenter C ⋙ toCenter C :=
  NatIso.ofComponents
    (fun Z ↦ Center.mkIso (Y := (toCenter C).obj ((ofCenter C).obj Z)) (λ_ Z.1).symm fun U ↦ by
      rw [toCenter_obj_β_hom, μᵣUnitIso_hom, μₗUnitIso_inv, ofCenter_obj_μᵣ, ofCenter_obj_δₗ,
        ofCenter_obj_toFunctor_map, ofCenter_obj_toFunctor_map, Iso.symm_hom]
      monoidal)
    (fun f ↦ by
      ext
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map]
      simp only [Center.comp_f, toCenter_map_f,
        ofCenter_map_hom_app, id_whiskerLeft]
      exact (Iso.inv_hom_id_assoc _ _).symm)

/-- The right lineators of `F` are those induced by the half-braiding of `F(𝟙)`, transported
along `μₗUnitIso`. -/
private lemma centerHalfBraiding_μᵣ_comp_μₗUnitIso_hom (F : BimoduleFunctor C C) (m d : C) :
    ((α_ m (F.toFunctor.obj (𝟙_ C)) d).hom ≫ m ◁ (F.centerHalfBraiding.β d).hom ≫
        (α_ m d (F.toFunctor.obj (𝟙_ C))).inv) ≫ (μₗUnitIso F.toFunctor (m ⊗ d)).hom =
      (μₗUnitIso F.toFunctor m).hom ▷ d ≫ μᵣ F.toFunctor m d := by
  rw [centerHalfBraiding_β_hom, μₗUnitIso_tensor_hom, μₗUnitIso_hom_whiskerRight_μᵣ]
  dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
    selfLeftAction_actionAssocIso]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]

/-- The component at `F` of the counit of `TauCeti.BimoduleFunctor.centerEquivalence`. -/
private noncomputable def centerCounitApp (F : BimoduleFunctor C C) :
    (ofCenter C).obj ((toCenter C).obj F) ≅ F :=
  isoMk (μₗUnitNatIso F.toFunctor) (he := isLeftLinear_μₗUnitNatIso_hom F.toFunctor) fun m d ↦ by
    -- The lineator of `ofCenter (toCenter F)` is computed from the half-braiding of `F(𝟙)`.
    have h : μᵣ ((ofCenter C).obj ((toCenter C).obj F)).toFunctor m d =
        (α_ m (F.toFunctor.obj (𝟙_ C)) d).hom ≫ m ◁ (F.centerHalfBraiding.β d).hom ≫
          (α_ m d (F.toFunctor.obj (𝟙_ C))).inv :=
      ofCenter_obj_μᵣ ((toCenter C).obj F) m d
    rw [h, μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
    exact F.centerHalfBraiding_μᵣ_comp_μₗUnitIso_hom m d

private theorem centerCounitApp_hom_hom (F : BimoduleFunctor C C) :
    (centerCounitApp F).hom.hom = (μₗUnitNatIso F.toFunctor).hom :=
  @isoMk_hom_hom _ _ _ _ _ _ _ _ _ _ _ (isLeftLinear_μₗUnitNatIso_hom F.toFunctor) _

private theorem centerCounitApp_inv_hom (F : BimoduleFunctor C C) :
    (centerCounitApp F).inv.hom = (μₗUnitNatIso F.toFunctor).inv :=
  @isoMk_inv_hom _ _ _ _ _ _ _ _ _ _ _ (isLeftLinear_μₗUnitNatIso_hom F.toFunctor) _

variable (C) in
/-- The counit of `TauCeti.BimoduleFunctor.centerEquivalence`: a bimodule endofunctor `F`
is isomorphic, as a bimodule endofunctor, to tensoring on the right with the object `F 𝟙` of the
centre, by `CategoryTheory.Functor.LeftLinear.μₗUnitNatIso`. -/
noncomputable def centerCounitIso : toCenter C ⋙ ofCenter C ≅ 𝟭 (BimoduleFunctor C C) :=
  NatIso.ofComponents centerCounitApp fun {F G} τ ↦ hom_ext <| by
    rw [comp_hom, comp_hom, centerCounitApp_hom_hom, centerCounitApp_hom_hom]
    exact μₗUnitNatIso_hom_naturality τ.hom

private theorem centerCounitIso_app (F : BimoduleFunctor C C) :
    (centerCounitIso C).app F = centerCounitApp F := (rfl)

@[simp]
theorem centerUnitIso_hom_app_f (Z : Center C) :
    ((centerUnitIso C).hom.app Z).f = (λ_ Z.1).inv := (rfl)

@[simp]
theorem centerUnitIso_inv_app_f (Z : Center C) :
    ((centerUnitIso C).inv.app Z).f = (λ_ Z.1).hom := (rfl)

@[simp]
theorem centerCounitIso_hom_app_hom_app (F : BimoduleFunctor C C) (U : C) :
    ((centerCounitIso C).hom.app F).hom.app U = (μₗUnitIso F.toFunctor U).hom := by
  rw [← Iso.app_hom, centerCounitIso_app, centerCounitApp_hom_hom, μₗUnitNatIso_hom_app]

@[simp]
theorem centerCounitIso_inv_app_hom_app (F : BimoduleFunctor C C) (U : C) :
    ((centerCounitIso C).inv.app F).hom.app U = (μₗUnitIso F.toFunctor U).inv := by
  rw [← Iso.app_inv, centerCounitIso_app, centerCounitApp_inv_hom, μₗUnitNatIso_inv_app]

variable (C) in
/-- The Drinfeld centre of `C` is equivalent to the category of bimodule endofunctors of the
regular `C`-bimodule: an object `Z` of the centre corresponds to tensoring on the right with `Z`,
and a bimodule endofunctor `F` to its value `F 𝟙` at the unit. -/
@[expose, simps! functor inverse counitIso]
noncomputable def centerEquivalence : Center C ≌ BimoduleFunctor C C :=
  .mk (ofCenter C) (toCenter C) (centerUnitIso C) (centerCounitIso C)

instance : (ofCenter C).IsEquivalence := (centerEquivalence C).isEquivalence_functor

instance : (toCenter C).IsEquivalence := (centerEquivalence C).isEquivalence_inverse

end BimoduleFunctor

end TauCeti
