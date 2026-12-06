/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# The Eilenberg–Watts theorem for modules over a preadditive category

Let `C` and `D` be preadditive categories, with `C` essentially small. An additive functor
`E : ModCat C ⥤ ModCat D` determines the `(D, C)`-bimodule `(d, c) ↦ E(Hom(-, c))(d)`: its left
slice at `c` is the value of `E` at the representable module `Hom(-, c)`. Sending `m ⊗ y` to
`E(φ_y)(m)` gives a natural transformation from tensoring with this bimodule to `E`, where
`φ_y : Hom(-, c) ⟶ F` is the morphism classifying `y ∈ F(c)`. The Eilenberg–Watts theorem says
this transformation is an isomorphism when `E` preserves colimits. Conversely, the bimodule of
`tensorLeft M` is `M` again.

## Main definitions

* `TauCeti.ModCat.Bimod.eilenbergWatts E`: the bimodule `(d, c) ↦ E(Hom(-, c))(d)`, that is,
  `TauCeti.ModCat.Bimod.ofLeftSlices` of the functor `c ↦ E(Hom(-, c))`.
* `TauCeti.ModCat.Bimod.tensorLeftEilenbergWattsHom E`: the comparison
  `tensorLeft (eilenbergWatts E) ⟶ E`.

## Main results

* `TauCeti.ModCat.Bimod.tensorLeftEilenbergWattsIso`: the **Eilenberg–Watts theorem**, an
  isomorphism `tensorLeft (eilenbergWatts E) ≅ E` for a colimit-preserving functor `E`.
* `TauCeti.ModCat.Bimod.eilenbergWattsTensorLeftIso`: the isomorphism
  `eilenbergWatts (tensorLeft M) ≅ M`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, Theorem 6.1 and
  Remark 2 (pp. 24–25), and the isomorphism (2) of §6 (p. 26).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite

namespace TauCeti.ModCat

universe v u u₁ v₁

namespace Bimod

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u} [Category.{v} C] [Preadditive C]

/-- Two composites out of `(M ⊗_C F)(d)` agree once they agree on pure tensors. -/
private theorem tensorLeft_obj_comp_hom_ext [EssentiallySmall.{v} C] {M : Bimod.{v} D C}
    {F : ModCat.{v} C} {d : Dᵒᵖ} {X Y Z : AddCommGrpCat.{v}}
    {f₁ : ((tensorLeft M).obj F).obj.obj d ⟶ X} {g₁ : X ⟶ Z}
    {f₂ : ((tensorLeft M).obj F).obj.obj d ⟶ Y} {g₂ : Y ⟶ Z}
    (h : ∀ (c : C) (m : M.eval d.unop c) (y : F.obj.obj (op c)),
      g₁ (f₁ (ModCat.tmul (G := M.sliceRight d.unop) c m y)) =
        g₂ (f₂ (ModCat.tmul (G := M.sliceRight d.unop) c m y))) :
    f₁ ≫ g₁ = f₂ ≫ g₂ :=
  tensorObj_hom_ext fun c m y ↦ (ConcreteCategory.comp_apply _ _ _).trans
    ((h c m y).trans (ConcreteCategory.comp_apply _ _ _).symm)

section EilenbergWatts

variable (E : ModCat.{v} C ⥤ ModCat.{v} D) [E.Additive]

/-- The **Eilenberg–Watts bimodule** `(d, c) ↦ E(Hom(-, c))(d)` of a functor
`E : ModCat C ⥤ ModCat D`, whose left slice at `c` is the value of `E` at the representable
module `Hom(-, c)`. -/
abbrev eilenbergWatts : Bimod.{v} D C :=
  ofLeftSlices (ModCat.yoneda C ⋙ E)

/-- The pairing `m ⊗ y ↦ E(φ_y)(m)`, where `φ_y : Hom(-, c) ⟶ F` is the map classifying
`y ∈ F(c)`. -/
private def eilenbergWattsPairing (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C) :
    ((eilenbergWatts E).sliceRight d.unop).obj.obj (op (op c)) →ₗ[ℤ] F.obj.obj (op c) →ₗ[ℤ]
      (E.obj F).obj.obj d :=
  LinearMap.mk₂ ℤ (fun m y ↦ (E.map (yonedaHomEquiv.symm y)).hom.app d m)
    (fun m m' y ↦ map_add _ m m') (fun n m y ↦ map_zsmul _ n m)
    (fun m y y' ↦ by
      rw [_root_.map_add, E.map_add, ObjectProperty.add_hom, NatTrans.app_add]
      exact AddCommGrpCat.hom_add_apply _ _ m)
    (fun n m y ↦ by
      rw [_root_.map_zsmul, E.map_zsmul, ObjectProperty.zsmul_hom, NatTrans.app_zsmul]
      exact AddMonoidHom.smul_apply n _ m)

private theorem eilenbergWattsPairing_apply (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C)
    (m : ((eilenbergWatts E).sliceRight d.unop).obj.obj (op (op c))) (y : F.obj.obj (op c)) :
    eilenbergWattsPairing E F d c m y = (E.map (yonedaHomEquiv.symm y)).hom.app d m :=
  rfl

/-- The pairing is balanced: moving a morphism of `C` across the tensor sign is the Yoneda
naturality `Hom(-, f) ≫ φ_y = φ_{F(f) y}`. -/
private theorem eilenbergWattsPairing_balance (F : ModCat.{v} C) (d : Dᵒᵖ) ⦃X Y : C⦄
    (f : X ⟶ Y) (m : ((eilenbergWatts E).sliceRight d.unop).obj.obj (op (op X)))
    (y : F.obj.obj (op Y)) :
    eilenbergWattsPairing E F d Y (((eilenbergWatts E).sliceRight d.unop).obj.map f.op.op m) y =
      eilenbergWattsPairing E F d X m (F.obj.map f.op y) := by
  rw [eilenbergWattsPairing_apply, eilenbergWattsPairing_apply, ofLeftSlices_sliceRight_obj_map,
    ← yonedaHomEquiv_symm_naturality_left, E.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  exact (ConcreteCategory.comp_apply _ _ m).symm

variable [EssentiallySmall.{v} C]

/-- The map `(M ⊗_C F)(d) ⟶ E(F)(d)`, `m ⊗ y ↦ E(φ_y)(m)`, for `M = eilenbergWatts E`. -/
private def eilenbergWattsDesc (F : ModCat.{v} C) (d : Dᵒᵖ) :
    ((tensorLeft (eilenbergWatts E)).obj F).obj.obj d ⟶ (E.obj F).obj.obj d :=
  tensorDesc (G := (eilenbergWatts E).sliceRight d.unop) (F := F)
    (eilenbergWattsPairing E F d) (eilenbergWattsPairing_balance E F d)

private theorem eilenbergWattsDesc_tmul (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C)
    (m : (eilenbergWatts E).eval d.unop c) (y : F.obj.obj (op c)) :
    eilenbergWattsDesc E F d (ModCat.tmul (G := (eilenbergWatts E).sliceRight d.unop) c m y) =
      (E.map (yonedaHomEquiv.symm y)).hom.app d m :=
  tensorDesc_tmul (G := (eilenbergWatts E).sliceRight d.unop) (F := F) _ _ c m y

/-- The component at `F` of the Eilenberg–Watts comparison `M ⊗_C F ⟶ E(F)`, for
`M = eilenbergWatts E`, sending `m ⊗ y` to `E(φ_y)(m)`. -/
private def tensorLeftEilenbergWattsApp (F : ModCat.{v} C) :
    (tensorLeft (eilenbergWatts E)).obj F ⟶ E.obj F :=
  ObjectProperty.homMk
    { app := eilenbergWattsDesc E F
      naturality d d' h := by
        refine tensorLeft_obj_comp_hom_ext fun c m y ↦ ?_
        rw [tensorLeft_obj_obj_map_tmul, eilenbergWattsDesc_tmul]
        refine (eilenbergWattsDesc_tmul E F d' c _ y).trans ?_
        -- This is the naturality of `E(φ_y)` in `d`.
        exact (congrArg _
          (ConcreteCategory.congr_hom (ofLeftSlices_sliceLeft_obj_map _ c h) m)).trans
            (ConcreteCategory.congr_hom ((E.map (yonedaHomEquiv.symm y)).hom.naturality h) m) }

private theorem tensorLeftEilenbergWattsApp_hom_app_tmul (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C)
    (m : (eilenbergWatts E).eval d.unop c) (y : F.obj.obj (op c)) :
    (tensorLeftEilenbergWattsApp E F).hom.app d
        (ModCat.tmul (G := (eilenbergWatts E).sliceRight d.unop) c m y) =
      (E.map (yonedaHomEquiv.symm y)).hom.app d m :=
  eilenbergWattsDesc_tmul E F d c m y

/-- The **Eilenberg–Watts comparison** `eilenbergWatts E ⊗_C - ⟶ E`, sending `m ⊗ y` to
`E(φ_y)(m)`. -/
def tensorLeftEilenbergWattsHom : tensorLeft (eilenbergWatts E) ⟶ E where
  app := tensorLeftEilenbergWattsApp E
  naturality F F' φ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    refine tensorLeft_obj_comp_hom_ext fun c m y ↦ ?_
    -- The map classifying `φ(y)` is `φ_y ≫ φ`.
    have h : yonedaHomEquiv.symm (φ.hom.app (op c) y) = yonedaHomEquiv.symm y ≫ φ := by
      rw [AddEquiv.symm_apply_eq, yonedaHomEquiv_comp, AddEquiv.apply_symm_apply]
    rw [tensorLeft_map_hom_app_tmul, tensorLeftEilenbergWattsApp_hom_app_tmul,
      tensorLeftEilenbergWattsApp_hom_app_tmul, h, E.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    exact ConcreteCategory.comp_apply _ _ m

/-- The Eilenberg–Watts comparison sends `m ⊗ y` to `E(φ_y)(m)`. -/
@[simp]
theorem tensorLeftEilenbergWattsHom_app_hom_app_tmul (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C)
    (m : (eilenbergWatts E).eval d.unop c) (y : F.obj.obj (op c)) :
    ((tensorLeftEilenbergWattsHom E).app F).hom.app d
        (ModCat.tmul (G := (eilenbergWatts E).sliceRight d.unop) c m y) =
      (E.map (yonedaHomEquiv.symm y)).hom.app d m :=
  tensorLeftEilenbergWattsApp_hom_app_tmul E F d c m y

/-- At a representable module `Hom(-, c)`, the Eilenberg–Watts comparison is Yoneda
cancellation `M ⊗_C Hom(-, c) ≅ M(-, c) = E(Hom(-, c))`. -/
instance (c : C) :
    IsIso ((tensorLeftEilenbergWattsHom E).app ((ModCat.yoneda C).obj c)) := by
  have : (tensorLeftEilenbergWattsHom E).app ((ModCat.yoneda C).obj c) =
      (tensorLeftYonedaIso (eilenbergWatts E) c).hom ≫
        (ofLeftSlicesSliceLeftIso (ModCat.yoneda C ⋙ E) c).hom := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply tensorObj_hom_ext
    intro X m g
    -- An element of the representable module `Hom(-, c)` at `X` is a morphism `X ⟶ c`.
    change X ⟶ c at g
    have hg : yonedaHomEquiv.symm g = (ModCat.yoneda C).map g :=
      (AddEquiv.symm_apply_eq _).2 (yonedaHomEquiv_yoneda_map g).symm
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ofLeftSlicesSliceLeftIso_hom_hom_app, tensorLeftYonedaIso_hom_hom_app]
    -- Drop the identities from the right side: the cast `eqToHom (tensorLeft_obj_obj_obj ..)`
    -- from `tensorLeftYonedaIso_hom_hom_app` is definitionally the identity, since `tensorLeft`
    -- evaluates to the coend tensor of the right slice on the nose, and the trailing `𝟙` comes
    -- from `ofLeftSlicesSliceLeftIso_hom_hom_app`.
    change _ = (tensorObjYonedaIso ((eilenbergWatts E).sliceRight d.unop) c).hom (ModCat.tmul X m g)
    refine (tensorLeftEilenbergWattsHom_app_hom_app_tmul E ((ModCat.yoneda C).obj c) d X m
      g).trans ?_
    rw [hg]
    -- Both sides act on `m` through `g`, by the definition of `eilenbergWatts E`.
    exact (ConcreteCategory.congr_hom (ofLeftSlices_sliceRight_obj_map _ d.unop g.op.op)
      m).symm.trans (tensorObjYonedaIso_hom_tmul ((eilenbergWatts E).sliceRight d.unop) m g).symm
  rw [this]
  infer_instance

/-- **The Eilenberg–Watts theorem**: a colimit-preserving functor `E : ModCat C ⥤ ModCat D` is
naturally isomorphic to tensoring with its Eilenberg–Watts bimodule
`(d, c) ↦ E(Hom(-, c))(d)`. -/
instance [PreservesColimitsOfSize.{v, v} E] : IsIso (tensorLeftEilenbergWattsHom E) :=
  isIso_of_isIso_app_yoneda _

/-- **The Eilenberg–Watts theorem**: a colimit-preserving functor `E : ModCat C ⥤ ModCat D` is
naturally isomorphic to tensoring with its Eilenberg–Watts bimodule
`(d, c) ↦ E(Hom(-, c))(d)`, through `m ⊗ y ↦ E(φ_y)(m)`. -/
def tensorLeftEilenbergWattsIso [PreservesColimitsOfSize.{v, v} E] :
    tensorLeft (eilenbergWatts E) ≅ E :=
  asIso (tensorLeftEilenbergWattsHom E)

@[simp]
theorem tensorLeftEilenbergWattsIso_hom [PreservesColimitsOfSize.{v, v} E] :
    (tensorLeftEilenbergWattsIso E).hom = tensorLeftEilenbergWattsHom E := (rfl)

end EilenbergWatts

section Recovery

variable [EssentiallySmall.{v} C] (M : Bimod.{v} D C)

/-- The curried form of `eilenbergWattsTensorLeftIso`: at `(d, c)` it is the Yoneda
cancellation `M(d, -) ⊗_C Hom(-, c) ≅ M(d, c)`. -/
private def curryLeftEilenbergWattsTensorLeftIso :
    (LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat.{v}).obj (eilenbergWatts (tensorLeft M)) ≅
      (LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat.{v}).obj M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun d ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun c ↦ tensorObjYonedaIso (M.sliceRight d.unop) c.unop.unop)
      (fun {c c'} g ↦ tensorLeft_obj_comp_hom_ext (M := M)
        (F := (ModCat.yoneda C).obj c.unop.unop) (d := d) fun X m k ↦ by
        -- An element of the representable module at `X` is a morphism into `c.unop.unop`.
        change X ⟶ c.unop.unop at k
        -- `g` acts on `M ⊗_C Hom(-, c)` through the representable, that is, by composition.
        refine (congrArg _ ((ConcreteCategory.congr_hom
          (ofLeftSlices_sliceRight_obj_map _ d.unop g) _).trans
            (tensorLeft_map_hom_app_tmul M ((ModCat.yoneda C).map g.unop.unop) (op d.unop)
              X m k))).trans ?_
        refine (tensorObjYonedaIso_hom_tmul (M.sliceRight d.unop) m _).trans ?_
        refine Eq.trans ?_ (congrArg _ (tensorObjYonedaIso_hom_tmul (M.sliceRight d.unop) m k)).symm
        exact ConcreteCategory.congr_hom ((M.sliceRight d.unop).obj.map_comp k.op.op g) m)))
    (fun {d d'} h ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext ⟨⟨c⟩⟩
      -- This is the naturality in `d` of `tensorLeftYonedaIso M c`.
      have := (tensorLeftYonedaIso M c).hom.hom.naturality h
      rw [tensorLeftYonedaIso_hom_hom_app, tensorLeftYonedaIso_hom_hom_app] at this
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        LinearTensor.curryLeft_obj_map_app, ofLeftSlices_obj_map_tmul_id_op, Quiver.Hom.op_unop]
      -- The casts in `tensorLeftYonedaIso_hom_hom_app` are identities.
      exact this))

/-- The Eilenberg–Watts bimodule of tensoring with a bimodule `M` is `M`: at `(d, c)` this is
the Yoneda cancellation `M(d, -) ⊗_C Hom(-, c) ≅ M(d, c)`. -/
def eilenbergWattsTensorLeftIso : eilenbergWatts (tensorLeft M) ≅ M :=
  ((LinearTensor.curryLeftEquivalence D Cᵒᵖ AddCommGrpCat.{v}).fullyFaithfulFunctor.ofIso
    (eqToIso (LinearTensor.curryLeftEquivalence_functor D Cᵒᵖ AddCommGrpCat.{v}))).preimageIso
      (curryLeftEilenbergWattsTensorLeftIso M)

@[simp]
theorem eilenbergWattsTensorLeftIso_hom_hom_app (d : D) (c : C) :
    (eilenbergWattsTensorLeftIso M).hom.hom.app (op ⟨d, op c⟩) =
      (tensorObjYonedaIso (M.sliceRight d) c).hom :=
  congrArg (fun f ↦ (f.hom.app (op d)).hom.app (op (op c)))
    (((LinearTensor.curryLeftEquivalence D Cᵒᵖ AddCommGrpCat.{v}).fullyFaithfulFunctor.ofIso
      (eqToIso (LinearTensor.curryLeftEquivalence_functor D Cᵒᵖ AddCommGrpCat.{v}))).map_preimage
        (curryLeftEilenbergWattsTensorLeftIso M).hom)

end Recovery

end Bimod

end TauCeti.ModCat
