/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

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

* `TauCeti.ModCat.Bimod.ofLeftSlices Φ`: the bimodule `(d, c) ↦ Φ(c)(d)` of an additive functor
  `Φ : C ⥤ ModCat D`.
* `TauCeti.ModCat.Bimod.eilenbergWatts E`: the bimodule `(d, c) ↦ E(Hom(-, c))(d)`.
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

universe w v u u₁ v₁

namespace Bimod

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u} [Category.{v} C] [Preadditive C]

section OfLeftSlices

variable (Φ : C ⥤ ModCat.{w} D) [Φ.Additive]

/-- The bifunctor `(d, c) ↦ Φ(c)(d)` with arrows reversed in the target, whose extension to
`LinearTensor ℤ D Cᵒᵖ` is `ofLeftSlices Φ`. -/
@[expose]
def ofLeftSlicesBifunctor : D ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w}ᵒᵖ where
  obj d :=
    { obj c := op ((Φ.obj c.unop).obj.obj (op d))
      map g := ((Φ.map g.unop).hom.app (op d)).op
      map_id c := by simp
      map_comp f g := by simp [← op_comp] }
  map h :=
    { app c := ((Φ.obj c.unop).obj.map h.op).op
      naturality c c' g := Quiver.Hom.unop_inj ((Φ.map g.unop).hom.naturality h.op) }
  map_id d := NatTrans.ext (funext fun c ↦ Quiver.Hom.unop_inj (by simp))
  map_comp h h' := NatTrans.ext (funext fun c ↦ Quiver.Hom.unop_inj (by simp [op_comp]))

instance (d : D) : ((ofLeftSlicesBifunctor Φ).obj d).Additive where
  map_add {c c' f g} := Quiver.Hom.unop_inj (by
    simp only [ofLeftSlicesBifunctor, unop_add, Φ.map_add, Quiver.Hom.unop_op]
    -- Addition of morphisms of modules is computed componentwise.
    rfl)

instance : (ofLeftSlicesBifunctor Φ).Additive where
  map_add {d d' f g} := by
    refine NatTrans.ext (funext fun c ↦ Quiver.Hom.unop_inj ?_)
    simp only [ofLeftSlicesBifunctor, op_add, Functor.map_add]
    -- Addition of morphisms of modules is computed componentwise.
    rfl

/-- The `(D, C)`-bimodule `(d, c) ↦ Φ(c)(d)` whose left slices are the values of
`Φ : C ⥤ ModCat D`: a morphism of `D` acts through the values of `Φ`, and a morphism of `C`
acts through `Φ`. The value at `(d, c)` is definitionally `Φ(c)(d)`, so that elements of
`Φ(c)(d)` can be used as elements of the bimodule. -/
@[expose]
def ofLeftSlices : Bimod.{w} D C :=
  AdditiveFunctor.of (LinearTensor.lift ℤ (ofLeftSlicesBifunctor Φ)).leftOp

@[simp]
theorem ofLeftSlices_eval (d : D) (c : C) :
    (ofLeftSlices Φ).eval d c = (Φ.obj c).obj.obj (op d) := (rfl)

/-- A morphism of `C` acts on `ofLeftSlices Φ` through `Φ`. -/
@[simp]
theorem ofLeftSlices_obj_map_id_tmul_op (d : D) {c c' : Cᵒᵖ} (g : c ⟶ c') :
    (ofLeftSlices Φ).obj.map (LinearTensor.tmul (𝟙 d) g).op = (Φ.map g.unop).hom.app (op d) := by
  -- `ofLeftSlices Φ` is the `leftOp` of a `LinearTensor.lift`, which `lift_map_tmul` computes.
  change ((LinearTensor.lift ℤ (ofLeftSlicesBifunctor Φ)).map (LinearTensor.tmul (𝟙 d) g)).unop = _
  rw [LinearTensor.lift_map_tmul]
  simp only [LinearTensor.lift_obj, map_id, NatTrans.id_app, Category.id_comp]
  -- The two sides have the same value of `ofLeftSlices Φ` only up to unfolding it.
  exact Quiver.Hom.unop_op _

/-- A morphism of `D` acts on `ofLeftSlices Φ` through the values of `Φ`. -/
@[simp]
theorem ofLeftSlices_obj_map_tmul_id_op (c : C) {d d' : D} (h : d ⟶ d') :
    (ofLeftSlices Φ).obj.map (LinearTensor.tmul h (𝟙 (op c))).op = (Φ.obj c).obj.map h.op := by
  -- `ofLeftSlices Φ` is the `leftOp` of a `LinearTensor.lift`, which `lift_map_tmul` computes.
  change ((LinearTensor.lift ℤ (ofLeftSlicesBifunctor Φ)).map
    (LinearTensor.tmul h (𝟙 (op c)))).unop = _
  rw [LinearTensor.lift_map_tmul]
  simp only [LinearTensor.lift_obj, map_id, Category.comp_id]
  -- The two sides have the same value of `ofLeftSlices Φ` only up to unfolding it.
  exact Quiver.Hom.unop_op _

/-- The right slices of `ofLeftSlices Φ` are acted on through `Φ`. -/
theorem ofLeftSlices_sliceRight_obj_map (d : D) {c c' : Cᵒᵖᵒᵖ} (g : c ⟶ c') :
    ((ofLeftSlices Φ).sliceRight d).obj.map g = (Φ.map g.unop.unop).hom.app (op d) :=
  ofLeftSlices_obj_map_id_tmul_op Φ d g.unop

/-- The left slices of `ofLeftSlices Φ` are the values of `Φ`, as modules. -/
theorem ofLeftSlices_sliceLeft_obj_map (c : C) {d d' : Dᵒᵖ} (h : d ⟶ d') :
    ((ofLeftSlices Φ).sliceLeft c).obj.map h = (Φ.obj c).obj.map h :=
  ofLeftSlices_obj_map_tmul_id_op Φ c h.unop

end OfLeftSlices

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
  -- Additivity in `y` holds because addition of morphisms of modules is componentwise.
  LinearMap.mk₂ ℤ (fun m y ↦ (E.map (yonedaHomEquiv.symm y)).hom.app d m)
    (fun m m' y ↦ map_add _ m m') (fun n m y ↦ map_zsmul _ n m)
    (fun m y y' ↦ by rw [_root_.map_add, E.map_add]; rfl)
    (fun n m y ↦ by rw [_root_.map_zsmul, E.map_zsmul]; rfl)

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
    ← yonedaHomEquiv_symm_naturality_left, E.map_comp]
  -- Composition of morphisms of modules is computed componentwise.
  rfl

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
        apply tensorObj_hom_ext
        intro c m y
        refine (ConcreteCategory.comp_apply _ _ _).trans
          (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
        refine (congrArg (eilenbergWattsDesc E F d')
          (tensorLeft_obj_obj_map_tmul _ F h c m y)).trans
          ((eilenbergWattsDesc_tmul E F d' c _ y).trans ?_)
        refine Eq.trans ?_
          (congrArg ((E.obj F).obj.map h) (eilenbergWattsDesc_tmul E F d c m y)).symm
        exact (congrArg ((E.map (yonedaHomEquiv.symm y)).hom.app d')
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
    apply tensorObj_hom_ext
    intro c m y
    refine (ConcreteCategory.comp_apply _ _ _).trans
      (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
    refine (congrArg ((tensorLeftEilenbergWattsApp E F').hom.app d)
      (tensorLeft_map_hom_app_tmul _ φ d c m y)).trans
      ((tensorLeftEilenbergWattsApp_hom_app_tmul E F' d c m _).trans ?_)
    refine Eq.trans ?_ (congrArg ((E.map φ).hom.app d)
      (tensorLeftEilenbergWattsApp_hom_app_tmul E F d c m y)).symm
    have h : yonedaHomEquiv.symm (φ.hom.app (op c) y) = yonedaHomEquiv.symm y ≫ φ := by
      rw [AddEquiv.symm_apply_eq, yonedaHomEquiv_comp, AddEquiv.apply_symm_apply]
    rw [h, E.map_comp]
    -- Composition of morphisms of modules is computed componentwise.
    rfl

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
  let e : (eilenbergWatts E).sliceLeft c ≅ E.obj ((ModCat.yoneda C).obj c) :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun h ↦
      (Category.comp_id _).trans ((ofLeftSlices_sliceLeft_obj_map _ c h).trans
        (Category.id_comp _).symm)))
  have : (tensorLeftEilenbergWattsHom E).app ((ModCat.yoneda C).obj c) =
      (tensorLeftYonedaIso (eilenbergWatts E) c).hom ≫ e.hom := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply tensorObj_hom_ext
    intro X m g
    -- An element of the representable module `Hom(-, c)` at `X` is a morphism `X ⟶ c`.
    change X ⟶ c at g
    have hg : yonedaHomEquiv.symm g = (ModCat.yoneda C).map g :=
      (AddEquiv.symm_apply_eq _).2 (yonedaHomEquiv_yoneda_map g).symm
    refine (tensorLeftEilenbergWattsHom_app_hom_app_tmul E ((ModCat.yoneda C).obj c) d X m
      g).trans ?_
    rw [hg]
    refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
    refine Eq.trans ?_ (congrArg (e.hom.hom.app d) (ConcreteCategory.congr_hom
      (tensorLeftYonedaIso_hom_hom_app (eilenbergWatts E) c d).symm (ModCat.tmul X m g)))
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
      (fun {c c'} g ↦ by
        apply tensorObj_hom_ext
        intro X m k
        -- An element of the representable module at `X` is a morphism into `c.unop.unop`.
        change X ⟶ c.unop.unop at k
        refine (ConcreteCategory.comp_apply _ _ _).trans
          (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
        refine (congrArg (tensorObjYonedaIso (M.sliceRight d.unop) c'.unop.unop).hom
          ((ConcreteCategory.congr_hom (ofLeftSlices_sliceRight_obj_map _ d.unop g) _).trans
            (tensorLeft_map_hom_app_tmul M ((ModCat.yoneda C).map g.unop.unop) (op d.unop)
              X m k))).trans ?_
        refine (tensorObjYonedaIso_hom_tmul _ m _).trans ?_
        refine Eq.trans ?_ (congrArg _ (tensorObjYonedaIso_hom_tmul _ m k)).symm
        exact ConcreteCategory.congr_hom ((M.sliceRight d.unop).obj.map_comp k.op.op g) m)))
    (fun {d d'} h ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext c
      apply tensorObj_hom_ext
      intro X m k
      -- An element of the representable module at `X` is a morphism into `c.unop.unop`.
      change X ⟶ c.unop.unop at k
      refine (ConcreteCategory.comp_apply _ _ _).trans
        (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
      refine (congrArg (tensorObjYonedaIso (M.sliceRight d'.unop) c.unop.unop).hom
        ((ConcreteCategory.congr_hom (ofLeftSlices_sliceLeft_obj_map _ c.unop.unop h) _).trans
          (tensorLeft_obj_obj_map_tmul M ((ModCat.yoneda C).obj c.unop.unop) h
            X m k))).trans ?_
      refine (tensorObjYonedaIso_hom_tmul _ _ k).trans ?_
      refine Eq.trans ?_ (congrArg _ (tensorObjYonedaIso_hom_tmul _ m k)).symm
      exact (ConcreteCategory.congr_hom
        (LinearBimod.obj_map_tmul_op_eq_sliceLeft_comp_sliceRight M h.unop k) m).symm.trans
        (ConcreteCategory.congr_hom
          (LinearBimod.obj_map_tmul_op_eq_sliceRight_comp_sliceLeft M h.unop k) m)))

/-- The Eilenberg–Watts bimodule of tensoring with a bimodule `M` is `M`: at `(d, c)` this is
the Yoneda cancellation `M(d, -) ⊗_C Hom(-, c) ≅ M(d, c)`. -/
def eilenbergWattsTensorLeftIso : eilenbergWatts (tensorLeft M) ≅ M :=
  LinearTensor.fullyFaithfulCurryLeft.preimageIso (curryLeftEilenbergWattsTensorLeftIso M)

@[simp]
theorem eilenbergWattsTensorLeftIso_hom_hom_app (d : D) (c : C) :
    (eilenbergWattsTensorLeftIso M).hom.hom.app (op ⟨d, op c⟩) =
      (tensorObjYonedaIso (M.sliceRight d) c).hom :=
  congrArg (fun f ↦ (f.hom.app (op d)).hom.app (op (op c)))
    (LinearTensor.fullyFaithfulCurryLeft.map_preimage (curryLeftEilenbergWattsTensorLeftIso M).hom)

end Recovery

end Bimod

end TauCeti.ModCat
