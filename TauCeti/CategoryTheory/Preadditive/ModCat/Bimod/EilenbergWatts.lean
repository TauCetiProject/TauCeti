/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj

import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.NatTrans.IsoLocus

/-!
# The Eilenberg–Watts theorem for modules over a preadditive category

Let `C` and `D` be preadditive categories, with `C` essentially small. An additive functor
`E : ModCat C ⥤ ModCat D` determines the `(D, C)`-bimodule `(d, c) ↦ E(Hom(-, c))(d)`: its left
slice at `c` is the value of `E` at the representable module `Hom(-, c)`. Sending `m ⊗ y` to
`E(φ_y)(m)` gives a natural transformation from tensoring with this bimodule to `E`, where
`φ_y : Hom(-, c) ⟶ F` is the morphism classifying `y ∈ F(c)`. The Eilenberg–Watts theorem says
this transformation is an isomorphism when `E` preserves colimits. Conversely, the bimodule of
`tensorLeft M` is `M` again, so a bimodule is determined up to isomorphism by tensoring with it.

## Main definitions

* `TauCeti.ModCat.Bimod.eilenbergWatts E`: the bimodule `(d, c) ↦ E(Hom(-, c))(d)`, that is,
  `TauCeti.ModCat.Bimod.ofLeftSlices` of the functor `c ↦ E(Hom(-, c))`.
* `TauCeti.ModCat.Bimod.tensorLeftEilenbergWattsHom E`: the comparison
  `tensorLeft (eilenbergWatts E) ⟶ E`.

## Main results

* `TauCeti.ModCat.Bimod.isIso_tensorLeftEilenbergWattsHom_app_of_proj`: for any additive `E`,
  the comparison is invertible at every finitely generated projective module.
* `TauCeti.ModCat.Bimod.tensorLeftEilenbergWattsIso`: the **Eilenberg–Watts theorem**, an
  isomorphism `tensorLeft (eilenbergWatts E) ≅ E` for a colimit-preserving functor `E`.
* `TauCeti.ModCat.Bimod.eilenbergWattsTensorLeftIso`: the isomorphism
  `eilenbergWatts (tensorLeft M) ≅ M`.
* `TauCeti.ModCat.Bimod.nonempty_iso_iff_nonempty_tensorLeft_iso`: bimodules `M` and `M'` are
  isomorphic exactly when tensoring with them gives isomorphic functors.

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

/-- The **Eilenberg–Watts comparison** `eilenbergWatts E ⊗_C - ⟶ E`, sending `m ⊗ y` to
`E(φ_y)(m)`. -/
def tensorLeftEilenbergWattsHom : tensorLeft (eilenbergWatts E) ⟶ E where
  app F := ObjectProperty.homMk
    { app := eilenbergWattsDesc E F
      naturality d d' h := by
        refine tensorLeft_obj_comp_hom_ext fun c m y ↦ ?_
        rw [tensorLeft_obj_obj_map_tmul, eilenbergWattsDesc_tmul]
        refine (eilenbergWattsDesc_tmul E F d' c _ y).trans ?_
        -- This is the naturality of `E(φ_y)` in `d`.
        exact (congrArg _
          (ConcreteCategory.congr_hom (ofLeftSlices_sliceLeft_obj_map _ c h) m)).trans
            (ConcreteCategory.congr_hom ((E.map (yonedaHomEquiv.symm y)).hom.naturality h) m) }
  naturality F F' φ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    refine tensorLeft_obj_comp_hom_ext fun c m y ↦ ?_
    -- The map classifying `φ(y)` is `φ_y ≫ φ`.
    have h : yonedaHomEquiv.symm (φ.hom.app (op c) y) = yonedaHomEquiv.symm y ≫ φ := by
      rw [AddEquiv.symm_apply_eq, yonedaHomEquiv_comp, AddEquiv.apply_symm_apply]
    rw [tensorLeft_map_hom_app_tmul, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
      eilenbergWattsDesc_tmul, eilenbergWattsDesc_tmul, h, E.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    exact ConcreteCategory.comp_apply _ _ m

/-- The Eilenberg–Watts comparison sends `m ⊗ y` to `E(φ_y)(m)`. -/
@[simp]
theorem tensorLeftEilenbergWattsHom_app_hom_app_tmul (F : ModCat.{v} C) (d : Dᵒᵖ) (c : C)
    (m : (eilenbergWatts E).eval d.unop c) (y : F.obj.obj (op c)) :
    ((tensorLeftEilenbergWattsHom E).app F).hom.app d
        (ModCat.tmul (G := (eilenbergWatts E).sliceRight d.unop) c m y) =
      (E.map (yonedaHomEquiv.symm y)).hom.app d m :=
  eilenbergWattsDesc_tmul E F d c m y

/-- At a representable module `Hom(-, c)`, the Eilenberg–Watts comparison is Yoneda
cancellation `M ⊗_C Hom(-, c) ≅ M(-, c) = E(Hom(-, c))`. -/
theorem tensorLeftEilenbergWattsHom_app_yoneda (c : C) :
    (tensorLeftEilenbergWattsHom E).app ((ModCat.yoneda C).obj c) =
      (tensorLeftYonedaIso (eilenbergWatts E) c).hom ≫
        (ofLeftSlicesSliceLeftIso (ModCat.yoneda C ⋙ E) c).hom := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext d
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ofLeftSlicesSliceLeftIso_hom_hom_app, tensorLeftYonedaIso_hom_hom_app]
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine tensorObj_hom_ext fun X m g ↦ ?_
  -- An element of the representable module `Hom(-, c)` at `X` is a morphism `X ⟶ c`.
  have hg : yonedaHomEquiv.symm g = (ModCat.yoneda C).map (g : X ⟶ c) :=
    (AddEquiv.symm_apply_eq _).2 (yonedaHomEquiv_yoneda_map g).symm
  -- The comparison sends `m ⊗ g` to `E(Hom(-, g))(m)`.
  have h₁ := tensorLeftEilenbergWattsHom_app_hom_app_tmul E ((ModCat.yoneda C).obj c) d X m g
  rw [hg] at h₁
  -- Yoneda cancellation sends `m ⊗ g` to the action of `g` on `m`, which is
  -- `E(Hom(-, g))(m)` by the definition of `eilenbergWatts E`.
  have h₂ := tensorObjYonedaIso_hom_tmul ((eilenbergWatts E).sliceRight d.unop) m (g : X ⟶ c)
  rw [ofLeftSlices_sliceRight_obj_map] at h₂
  exact h₁.trans h₂.symm

/-- At a representable module `Hom(-, c)`, the Eilenberg–Watts comparison is invertible. -/
instance (c : C) :
    IsIso ((tensorLeftEilenbergWattsHom E).app ((ModCat.yoneda C).obj c)) := by
  rw [tensorLeftEilenbergWattsHom_app_yoneda]
  infer_instance

/-- At a finitely generated projective module, the Eilenberg–Watts comparison is invertible
for any additive `E`: both functors preserve finite coproducts of representables. -/
theorem isIso_tensorLeftEilenbergWattsHom_app_of_proj {P : ModCat.{v} C} (hP : proj C P) :
    IsIso ((tensorLeftEilenbergWattsHom E).app P) := by
  obtain ⟨F, hF, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.mp hP
  obtain ⟨n, X, ⟨e⟩⟩ := isFiniteFree_def.mp hF
  let α := tensorLeftEilenbergWattsHom E
  have h (c : C) : α.isoLocus ((ModCat.yoneda C).obj c) :=
    (α.isoLocus_iff _).2 inferInstance
  exact (α.isoLocus_iff _).1 <| α.isoLocus.prop_of_retract (r.trans e.retract)
    (α.isoLocus.prop_of_isColimit (coproductIsCoproduct _) fun j ↦ h (X j.as))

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
        have h := (ConcreteCategory.congr_hom
          (ofLeftSlices_sliceRight_obj_map (ModCat.yoneda C ⋙ tensorLeft M) d.unop g)
            (ModCat.tmul (G := M.sliceRight d.unop) X m k)).trans
          (tensorLeft_map_hom_app_tmul M ((ModCat.yoneda C).map g.unop.unop) (op d.unop) X m k)
        -- Yoneda cancellation turns both sides into actions on `m`: by `k ≫ g` on the left,
        -- and by `k` and then `g` on the right.
        have h₁ := tensorObjYonedaIso_hom_tmul (M.sliceRight d.unop) m (k ≫ g.unop.unop)
        have h₂ := tensorObjYonedaIso_hom_tmul (M.sliceRight d.unop) m k
        refine (congrArg _ h).trans (h₁.trans (Eq.trans ?_ (congrArg _ h₂).symm))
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
      (tensorObjYonedaIso (M.sliceRight d) c).hom := by
  have h := congrArg (fun f ↦ (f.hom.app (op d)).hom.app (op (op c)))
    (((LinearTensor.curryLeftEquivalence D Cᵒᵖ AddCommGrpCat.{v}).fullyFaithfulFunctor.ofIso
      (eqToIso (LinearTensor.curryLeftEquivalence_functor D Cᵒᵖ AddCommGrpCat.{v}))).map_preimage
        (curryLeftEilenbergWattsTensorLeftIso M).hom)
  simp only [LinearTensor.curryLeft_map_app_app] at h
  -- The right side of `h` is the component of `curryLeftEilenbergWattsTensorLeftIso M` at
  -- `(d, c)`, which is this Yoneda cancellation by definition.
  exact h

@[simp]
theorem eilenbergWattsTensorLeftIso_inv_hom_app (d : D) (c : C) :
    (eilenbergWattsTensorLeftIso M).inv.hom.app (op ⟨d, op c⟩) =
      (tensorObjYonedaIso (M.sliceRight d) c).inv := by
  refine (Iso.inv_ext ?_).symm
  rw [← eilenbergWattsTensorLeftIso_hom_hom_app]
  -- Composition of bimodule morphisms is computed componentwise.
  exact congrArg (fun f ↦ f.hom.app (op ⟨d, op c⟩)) (eilenbergWattsTensorLeftIso M).hom_inv_id

variable {M} in
/-- Tensoring determines a bimodule up to isomorphism: `M ≅ M'` exactly when the functors
`M ⊗_C -` and `M' ⊗_C -` are isomorphic. -/
theorem nonempty_iso_iff_nonempty_tensorLeft_iso {M' : Bimod.{v} D C} :
    Nonempty (M ≅ M') ↔ Nonempty (tensorLeft M ≅ tensorLeft M') :=
  ⟨fun ⟨e⟩ ↦ ⟨tensorLeftMapIso e⟩, fun ⟨e⟩ ↦ ⟨(eilenbergWattsTensorLeftIso M).symm ≪≫
    ofLeftSlicesMapIso (isoWhiskerLeft (ModCat.yoneda C) e) ≪≫ eilenbergWattsTensorLeftIso M'⟩⟩

end Recovery

end Bimod

end TauCeti.ModCat
