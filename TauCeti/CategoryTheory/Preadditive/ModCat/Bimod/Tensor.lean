/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Currying
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
public import TauCeti.CategoryTheory.Preadditive.Opposite

/-!
# Tensor products of bimodules over preadditive categories

For a `(D, C)`-bimodule `M` and a `(C, E)`-bimodule `N`, the value of their tensor product at
`(d, e)` is the coend tensor of the slices `M(d, -)` and `N(-, e)` over `C`. The resulting
bimodule is contravariant in `d` and covariant in `e`. When the second factor is a left
`C`-module, `tensorLeft M` gives a left `D`-module by the same construction.

More generally, `lift T` applies a biadditive bifunctor `T` to the right slices `M(d, -)` and
the left slices `N(-, e)`, and `LinearTensor.uncurryLeft` assembles the resulting curried values
into a bimodule.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6, pp. 26–29,
  including the bimodule version of equation (4).
-/

public section

noncomputable section

open CategoryTheory Opposite Functor

namespace TauCeti.ModCat.Bimod

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

section Lift

variable (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) [T.Additive]
  [∀ G, (T.obj G).Additive]

/-- `d` goes to the functor sending `e` to `T` applied to the slices `M(d, -)` and `N(-, e)`. -/
private abbrev liftFunctor (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    Dᵒᵖ ⥤ Eᵒᵖᵒᵖ ⥤ AddCommGrpCat.{w} :=
  M.rightSlices ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj (unopUnop E ⋙ N.leftSlices)

/-- The values of `T` on the slices, as an additive functor to additive functors. -/
private def liftDiagram (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    Dᵒᵖ ⥤+ (Eᵒᵖᵒᵖ ⥤+ AddCommGrpCat.{w}) :=
  AdditiveFunctor.of <| ObjectProperty.lift _ (liftFunctor T M N) fun _ ↦
    (additiveFunctor_iff _).2 (inferInstanceAs ((unopUnop E ⋙ N.leftSlices) ⋙ T.obj _).Additive)

@[simp]
private theorem liftDiagram_obj_obj_obj_obj (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : Dᵒᵖ)
    (e : Eᵒᵖᵒᵖ) :
    ((liftDiagram T M N).obj.obj d).obj.obj e =
      (T.obj (M.sliceRight d.unop)).obj (N.sliceLeft e.unop.unop) :=
  rfl

/-- The maps of the slice diagrams induced by maps of the two bimodules. -/
private def liftDiagramMap {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') : liftDiagram T M N ⟶ liftDiagram T M' N' :=
  let τ : liftFunctor T M N ⟶ liftFunctor T M' N' :=
    whiskerRight (LinearBimod.rightSlicesMap α)
        (T ⋙ (Functor.whiskeringLeft _ _ _).obj (unopUnop E ⋙ N.leftSlices)) ≫
      whiskerLeft (M'.rightSlices ⋙ T)
        ((Functor.whiskeringLeft _ _ _).map
          (whiskerLeft (unopUnop E) (LinearBimod.leftSlicesMap β)))
  ObjectProperty.homMk
    { app d := ObjectProperty.homMk (τ.app d)
      naturality _ _ f := ObjectProperty.hom_ext _ (τ.naturality f) }

private theorem liftDiagramMap_hom_app_hom_app {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : Dᵒᵖ) (e : Eᵒᵖᵒᵖ) :
    ((liftDiagramMap T α β).hom.app d).hom.app e =
      (T.map ((LinearBimod.sliceRightFunctor d.unop).map α)).app (N.sliceLeft e.unop.unop) ≫
        (T.obj (M'.sliceRight d.unop)).map ((LinearBimod.sliceLeftFunctor e.unop.unop).map β) := by
  dsimp only [liftDiagramMap, ObjectProperty.homMk]
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Functor.comp_map,
    Functor.comp_obj, whiskeringLeft_obj_map, whiskeringLeft_map_app_app, unopUnop_obj,
    LinearBimod.rightSlicesMap_app, LinearBimod.leftSlicesMap_app]
  -- The endpoints from `liftDiagram` reduce to the corresponding values of `T`.
  rfl

private theorem liftDiagram_hom_ext {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    {φ ψ : liftDiagram T M N ⟶ liftDiagram T M' N'}
    (h : ∀ d e, (φ.hom.app d).hom.app e = (ψ.hom.app d).hom.app e) : φ = ψ :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun d ↦
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext (h d)

-- Addition of morphisms of additive functors is computed componentwise.
private theorem liftDiagram_add_hom_app_hom_app {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (φ ψ : liftDiagram T M N ⟶ liftDiagram T M' N') (d : Dᵒᵖ) (e : Eᵒᵖᵒᵖ) :
    ((φ + ψ).hom.app d).hom.app e = (φ.hom.app d).hom.app e + (ψ.hom.app d).hom.app e :=
  rfl

private theorem liftDiagramMap_id (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    liftDiagramMap T (𝟙 M) (𝟙 N) = 𝟙 (liftDiagram T M N) :=
  liftDiagram_hom_ext T fun d e ↦ by simp [liftDiagramMap_hom_app_hom_app]

private theorem liftDiagramMap_comp {M M' M'' : Bimod.{w} D C} {N N' N'' : Bimod.{w} C E}
    (α : M ⟶ M') (α' : M' ⟶ M'') (β : N ⟶ N') (β' : N' ⟶ N'') :
    liftDiagramMap T (α ≫ α') (β ≫ β') = liftDiagramMap T α β ≫ liftDiagramMap T α' β' :=
  liftDiagram_hom_ext T fun d e ↦ by simp [liftDiagramMap_hom_app_hom_app]

private theorem liftDiagramMap_add_right (M : Bimod.{w} D C) {N N' : Bimod.{w} C E}
    (β β' : N ⟶ N') :
    liftDiagramMap T (𝟙 M) (β + β') = liftDiagramMap T (𝟙 M) β + liftDiagramMap T (𝟙 M) β' :=
  liftDiagram_hom_ext T fun d e ↦ by
    simp only [liftDiagram_add_hom_app_hom_app, liftDiagramMap_hom_app_hom_app,
      CategoryTheory.Functor.map_add, Preadditive.comp_add]
    -- The left sum uses `Preadditive.homGroup` between the values of `T` on the slices; the right
    -- sum uses `AddCommGrpCat.instAddHom` between the values of `liftDiagram`. They agree only
    -- after unfolding `liftDiagram` and the instances.
    rfl

private theorem liftDiagramMap_add_left (N : Bimod.{w} C E) {M M' : Bimod.{w} D C}
    (α α' : M ⟶ M') :
    liftDiagramMap T (α + α') (𝟙 N) = liftDiagramMap T α (𝟙 N) + liftDiagramMap T α' (𝟙 N) :=
  liftDiagram_hom_ext T fun d e ↦ by
    simp only [liftDiagram_add_hom_app_hom_app, liftDiagramMap_hom_app_hom_app,
      CategoryTheory.Functor.map_add, NatTrans.app_add, Preadditive.add_comp]
    -- The left sum uses `Preadditive.homGroup` between the values of `T` on the slices; the right
    -- sum uses `AddCommGrpCat.instAddHom` between the values of `liftDiagram`. They agree only
    -- after unfolding `liftDiagram` and the instances.
    rfl

-- Implicitly reducible, so that its values are recognised in the sources and targets of the
-- maps given by `LinearTensor.uncurryLeft`.
/-- Apply a biadditive module bifunctor to the right and left slices of two bimodules. -/
@[implicit_reducible]
def lift : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E where
  obj M :=
    { obj N := (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).obj (liftDiagram T M N)
      map β := (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map (liftDiagramMap T (𝟙 M) β)
      map_id N := by rw [liftDiagramMap_id, CategoryTheory.Functor.map_id]
      map_comp β β' := by
        simp only [← CategoryTheory.Functor.map_comp, ← liftDiagramMap_comp, Category.id_comp] }
  map α :=
    { app N := (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map (liftDiagramMap T α (𝟙 N))
      naturality N N' β := by
        simp only [← CategoryTheory.Functor.map_comp, ← liftDiagramMap_comp, Category.id_comp,
          Category.comp_id] }
  map_id M := NatTrans.ext <| funext fun N ↦ by
    simp only [NatTrans.id_app, liftDiagramMap_id, CategoryTheory.Functor.map_id]
  map_comp α α' := NatTrans.ext <| funext fun N ↦ by
    simp only [NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ← liftDiagramMap_comp,
      Category.comp_id]

instance (M : Bimod.{w} D C) : ((lift (E := E) T).obj M).Additive where
  map_add {_ _ β β'} := (congrArg (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map
    (liftDiagramMap_add_right T M β β')).trans (CategoryTheory.Functor.map_add _)

instance : (lift (D := D) (E := E) T).Additive where
  map_add {_ _ α α'} := NatTrans.ext <| funext fun N ↦
    (congrArg (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map
      (liftDiagramMap_add_left T N α α')).trans (CategoryTheory.Functor.map_add _)

private theorem lift_map_app (N : Bimod.{w} C E) {M M' : Bimod.{w} D C} (α : M ⟶ M') :
    ((lift T).map α).app N =
      (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map (liftDiagramMap T α (𝟙 N)) :=
  rfl

private theorem lift_obj_map (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (β : N ⟶ N') :
    ((lift T).obj M).map β =
      (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map (liftDiagramMap T (𝟙 M) β) :=
  rfl

/-- The value of the lifted bimodule at `(d, e)` is `T` applied to the two slices. -/
theorem lift_obj_obj_eval (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (((lift T).obj M).obj N).eval d e = (T.obj (M.sliceRight d)).obj (N.sliceLeft e) :=
  LinearTensor.uncurryLeft_obj_obj (liftDiagram T M N) ⟨d, op e⟩

/-- Evaluating the lifted bimodule at `(d, e)` applies the original bifunctor to the two slices. -/
def liftObjEvalIso (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (((lift T).obj M).obj N).eval d e ≅ (T.obj (M.sliceRight d)).obj (N.sliceLeft e) :=
  eqToIso (lift_obj_obj_eval T M N d e)

/-- Through the evaluation comparisons, a pure tensor of outer morphisms acts by `T` on the
induced maps of the slices: `g` acts on the left slices of `N`, and `f` on the right slices of
`M`. -/
@[reassoc]
theorem lift_obj_obj_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) {d d' : D} {e e' : E}
    (f : d ⟶ d') (g : e ⟶ e') :
    (((lift T).obj M).obj N).obj.map (LinearTensor.tmul f g.op).op ≫
        (liftObjEvalIso T M N d e').hom =
      (liftObjEvalIso T M N d' e).hom ≫ (T.obj (M.sliceRight d')).map (N.leftSlices.map g) ≫
        (T.map (M.rightSlices.map f.op)).app (N.sliceLeft e') := by
  rw [liftObjEvalIso, liftObjEvalIso, eqToIso.hom, eqToIso.hom, comp_eqToHom_iff, Category.assoc,
    Category.assoc]
  -- After unfolding `lift` and the slice diagram, this is the action of `uncurryLeft`.
  exact LinearTensor.uncurryLeft_obj_map_tmul (liftDiagram T M N) f g.op

/-- The evaluation comparison intertwines maps of the bimodules with maps of their slices. -/
theorem liftObjEvalIso_hom_naturality {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : D) (e : E) :
    (((lift T).map α).app N).hom.app (op ⟨d, op e⟩) ≫
      (((lift T).obj M').map β).hom.app (op ⟨d, op e⟩) ≫ (liftObjEvalIso T M' N' d e).hom =
    (liftObjEvalIso T M N d e).hom ≫
      (T.map ((LinearBimod.sliceRightFunctor d).map α)).app (N.sliceLeft e) ≫
        (T.obj (M'.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map β) := by
  have h : (((lift T).map α).app N).hom.app (op ⟨d, op e⟩) ≫
      (((lift T).obj M').map β).hom.app (op ⟨d, op e⟩) =
      ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat.{w}).map
        (liftDiagramMap T α β)).hom.app (op ⟨d, op e⟩) := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, lift_map_app,
      lift_obj_map, ← CategoryTheory.Functor.map_comp, ← liftDiagramMap_comp, Category.comp_id,
      Category.id_comp]
  rw [reassoc_of% h, liftObjEvalIso, liftObjEvalIso, eqToIso.hom, eqToIso.hom, comp_eqToHom_iff,
    Category.assoc, Category.assoc]
  simpa only [liftDiagramMap_hom_app_hom_app, Category.assoc] using!
    LinearTensor.uncurryLeft_map_app (liftDiagramMap T α β) ⟨d, op e⟩

end Lift

variable [EssentiallySmall.{w} C]

/-- Tensoring bimodules over `C`, with the right `C`-action in the first argument. -/
def tensor : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E :=
  lift ModCat.tensor

instance (M : Bimod.{w} D C) : ((tensor (E := E)).obj M).Additive :=
  inferInstanceAs (((lift (E := E) ModCat.tensor).obj M).Additive)

instance : (tensor (D := D) (C := C) (E := E)).Additive :=
  inferInstanceAs ((lift (D := D) (E := E) (ModCat.tensor (C := C))).Additive)

/-- The tensor product of a `(D, C)`-bimodule and a `(C, E)`-bimodule over `C`. -/
abbrev tensorObj (M : Bimod.{w} D C) (N : Bimod.{w} C E) : Bimod.{w} D E :=
  (tensor.obj M).obj N

/-- The value of the bimodule tensor is the coend tensor of the corresponding slices. -/
def tensorObjEvalIso (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (tensorObj M N).eval d e ≅ ModCat.tensorObj (M.sliceRight d) (N.sliceLeft e) :=
  liftObjEvalIso ModCat.tensor M N d e

/-- A pure tensor in the value at `(d, e)`, with both entries taken at the middle object `X`. -/
def tmul {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    (X : C) (x : M.eval d X) (y : N.eval X e) : (tensorObj M N).eval d e :=
  (tensorObjEvalIso M N d e).inv (ModCat.tmul X x y)

/-- The evaluation isomorphism takes a bimodule pure tensor to the pure tensor of the slices. -/
@[simp]
theorem tensorObjEvalIso_hom_tmul {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    (X : C) (x : M.eval d X) (y : N.eval X e) :
    (tensorObjEvalIso M N d e).hom (tmul X x y) = ModCat.tmul X x y := by
  rw [tmul, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]

/-- The inverse evaluation comparison sends a slice pure tensor to the bimodule pure tensor. -/
@[simp]
theorem tensorObjEvalIso_inv_tmul {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    (X : C) (x : M.eval d X) (y : N.eval X e) :
    (tensorObjEvalIso M N d e).inv (ModCat.tmul X x y) = tmul X x y :=
  (rfl)

section BimodulePureTensors

variable {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}

/-- Homomorphisms from the evaluated bimodule tensor are determined by pure tensors. -/
@[ext]
theorem tensorObj_eval_hom_ext {A : AddCommGrpCat.{w}} {p q : (tensorObj M N).eval d e ⟶ A}
    (h : ∀ (X : C) (x : M.eval d X) (y : N.eval X e), p (tmul X x y) = q (tmul X x y)) :
    p = q := by
  refine (cancel_epi (tensorObjEvalIso M N d e).inv).mp (ModCat.tensorObj_hom_ext fun X x y ↦ ?_)
  simp only [ConcreteCategory.comp_apply]
  -- By definition, `tmul` applies the inverse comparison to the slice pure tensor.
  exact h X x y

/-- A middle morphism can be moved between the two factors of a bimodule pure tensor. -/
theorem tmul_balance {X Y : C} (f : X ⟶ Y) (x : M.eval d X) (y : N.eval Y e) :
    tmul Y ((M.sliceRight d).obj.map f.op.op x) y =
      tmul X x ((N.sliceLeft e).obj.map f.op y) :=
  congrArg (fun z ↦ (tensorObjEvalIso M N d e).inv z)
    (ModCat.tmul_balance (G := M.sliceRight d) (F := N.sliceLeft e) f x y)

/-- The bilinear map sending a pair of elements at `X` to the corresponding pure tensor. -/
def tmulLinear (X : C) : M.eval d X →ₗ[ℤ] N.eval X e →ₗ[ℤ] (tensorObj M N).eval d e :=
  (ModCat.tmulLinear X).compr₂ (tensorObjEvalIso M N d e).inv.hom.toIntLinearMap

/-- The bilinear pairing evaluates to the corresponding bimodule pure tensor. -/
@[simp]
theorem tmulLinear_apply (X : C) (x : M.eval d X) (y : N.eval X e) :
    tmulLinear X x y = tmul X x y :=
  (rfl)

/-- A bimodule pure tensor is additive in its second entry. -/
@[simp]
theorem tmul_add (X : C) (x : M.eval d X) (y z : N.eval X e) :
    tmul X x (y + z) = tmul X x y + tmul X x z := by
  simpa only [tmulLinear_apply] using map_add (tmulLinear X x) y z

/-- A bimodule pure tensor is additive in its first entry. -/
@[simp]
theorem add_tmul (X : C) (x y : M.eval d X) (z : N.eval X e) :
    tmul X (x + y) z = tmul X x z + tmul X y z := by
  simpa only [LinearMap.flip_apply, tmulLinear_apply] using ((tmulLinear X).flip z).map_add x y

/-- A bimodule pure tensor vanishes when its second entry is zero. -/
@[simp]
theorem tmul_zero (X : C) (x : M.eval d X) : tmul (N := N) (e := e) X x 0 = 0 := by
  simpa only [tmulLinear_apply] using map_zero (tmulLinear (N := N) (e := e) X x)

/-- A bimodule pure tensor vanishes when its first entry is zero. -/
@[simp]
theorem zero_tmul (X : C) (y : N.eval X e) : tmul (M := M) (d := d) X 0 y = 0 := by
  simpa only [LinearMap.flip_apply, tmulLinear_apply] using
    ((tmulLinear (M := M) (d := d) X).flip y).map_zero

/-- Negating the second entry of a bimodule pure tensor negates the tensor. -/
@[simp]
theorem tmul_neg (X : C) (x : M.eval d X) (y : N.eval X e) :
    tmul X x (-y) = -tmul X x y := by
  simpa only [tmulLinear_apply] using map_neg (tmulLinear X x) y

/-- Negating the first entry of a bimodule pure tensor negates the tensor. -/
@[simp]
theorem neg_tmul (X : C) (x : M.eval d X) (y : N.eval X e) :
    tmul X (-x) y = -tmul X x y := by
  simpa only [LinearMap.flip_apply, tmulLinear_apply] using map_neg ((tmulLinear X).flip y) x

/-- A bimodule pure tensor distributes over subtraction in its second entry. -/
@[simp]
theorem tmul_sub (X : C) (x : M.eval d X) (y z : N.eval X e) :
    tmul X x (y - z) = tmul X x y - tmul X x z := by
  simpa only [tmulLinear_apply] using map_sub (tmulLinear X x) y z

/-- A bimodule pure tensor distributes over subtraction in its first entry. -/
@[simp]
theorem sub_tmul (X : C) (x y : M.eval d X) (z : N.eval X e) :
    tmul X (x - y) z = tmul X x z - tmul X y z := by
  simpa only [LinearMap.flip_apply, tmulLinear_apply] using map_sub ((tmulLinear X).flip z) x y

/-- Extend a balanced family of bilinear maps to the value of the bimodule tensor at `(d, e)`. -/
def tensorObjDesc {A : AddCommGrpCat.{w}}
    (b : ∀ X : C, M.eval d X →ₗ[ℤ] N.eval X e →ₗ[ℤ] A)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : M.eval d X) (y : N.eval Y e),
      b Y ((M.sliceRight d).obj.map f.op.op x) y = b X x ((N.sliceLeft e).obj.map f.op y)) :
    (tensorObj M N).eval d e ⟶ A :=
  (tensorObjEvalIso M N d e).hom ≫ ModCat.tensorDesc b hb

/-- The homomorphism induced by a balanced family agrees with that family on pure tensors. -/
@[simp]
theorem tensorObjDesc_tmul {A : AddCommGrpCat.{w}}
    (b : ∀ X : C, M.eval d X →ₗ[ℤ] N.eval X e →ₗ[ℤ] A)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : M.eval d X) (y : N.eval Y e),
      b Y ((M.sliceRight d).obj.map f.op.op x) y = b X x ((N.sliceLeft e).obj.map f.op y))
    (X : C) (x : M.eval d X) (y : N.eval X e) :
    tensorObjDesc b hb (tmul X x y) = b X x y := by
  rw [tensorObjDesc, ConcreteCategory.comp_apply, tensorObjEvalIso_hom_tmul]
  exact ModCat.tensorDesc_tmul (G := M.sliceRight d) (F := N.sliceLeft e) b hb X x y

/-- Pure tensors generate each value of the bimodule tensor as an additive group. -/
@[elab_as_elim]
theorem tensorObj_eval_induction_on {p : (tensorObj M N).eval d e → Prop}
    (z : (tensorObj M N).eval d e) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b)) (neg : ∀ a, p a → p (-a))
    (pure : ∀ X x y, p (tmul X x y)) : p z := by
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tensorObjEvalIso M N d e).inv).2 z
  refine ModCat.tensorObj_induction_on (p := fun a ↦ p ((tensorObjEvalIso M N d e).inv a))
    a ?_ ?_ ?_ ?_
  · simpa only [map_zero] using zero
  · intro a b ha hb
    simpa only [_root_.map_add] using add _ _ ha hb
  · intro a ha
    simpa only [_root_.map_neg] using neg _ ha
  · intro X x y
    rw [tensorObjEvalIso_inv_tmul (M := M) (N := N) (d := d) (e := e) X x y]
    exact pure X x y

end BimodulePureTensors

/-- A map of evaluated tensors that corresponds, through the evaluation comparisons, to a map of
slice coends sending one slice pure tensor to another sends the corresponding pure tensors to
each other. -/
private theorem apply_tmul_of_comp_tensorObjEvalIso_hom {M M' : Bimod.{w} D C}
    {N N' : Bimod.{w} C E} {d d' : D} {e e' : E}
    {φ : (tensorObj M N).eval d e ⟶ (tensorObj M' N').eval d' e'}
    {ψ : ModCat.tensorObj (M.sliceRight d) (N.sliceLeft e) ⟶
      ModCat.tensorObj (M'.sliceRight d') (N'.sliceLeft e')}
    (h : φ ≫ (tensorObjEvalIso M' N' d' e').hom = (tensorObjEvalIso M N d e).hom ≫ ψ)
    {X : C} {x : M.eval d X} {y : N.eval X e} {x' : M'.eval d' X} {y' : N'.eval X e'}
    (hψ : ψ (ModCat.tmul X x y) = ModCat.tmul X x' y') :
    φ (tmul X x y) = tmul X x' y' := by
  apply (ConcreteCategory.bijective_of_isIso (tensorObjEvalIso M' N' d' e').hom).1
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply, tensorObjEvalIso_hom_tmul,
    tensorObjEvalIso_hom_tmul, hψ]

/-- The outer morphisms act on their respective entries of a pure tensor. -/
@[simp]
theorem tensorObj_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} {e e' : E} (f : d ⟶ d') (g : e ⟶ e')
    (X : C) (x : M.eval d' X) (y : N.eval X e) :
    (tensorObj M N).obj.map (LinearTensor.tmul f g.op).op (tmul X x y) =
      tmul X (M.obj.map (LinearTensor.tmul f (𝟙 (op X))).op x)
        (N.obj.map (LinearTensor.tmul (𝟙 X) g.op).op y) :=
  -- `tensor` is `lift ModCat.tensor`, whose evaluation comparison is `tensorObjEvalIso`.
  apply_tmul_of_comp_tensorObjEvalIso_hom (lift_obj_obj_map_tmul ModCat.tensor M N f g) <|
    -- The slice maps act on the entries through `M` and `N` applied to the pure tensors of the
    -- outer morphisms with identities.
    (ConcreteCategory.comp_apply _ _ _).trans <|
      (congrArg _ (ModCat.tensor_obj_map_tmul (M.sliceRight d') (N.leftSlices.map g) X x y)).trans
        (ModCat.tensor_map_app_tmul (M.rightSlices.map f.op) (N.sliceLeft e') X x _)

private theorem tensorMap_tmul {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : D) (e : E)
    (X : C) (x : M.eval d X) (y : N.eval X e) :
    ((tensor.obj M').map β).hom.app (op ⟨d, op e⟩)
        (((tensor.map α).app N).hom.app (op ⟨d, op e⟩) (tmul X x y)) =
      tmul X (α.hom.app (op ⟨d, op X⟩) x) (β.hom.app (op ⟨X, op e⟩) y) := by
  rw [← ConcreteCategory.comp_apply]
  -- `tensor` is `lift ModCat.tensor`, whose evaluation comparison is `tensorObjEvalIso`.
  refine apply_tmul_of_comp_tensorObjEvalIso_hom
    ((Category.assoc _ _ _).trans (liftObjEvalIso_hom_naturality ModCat.tensor α β d e)) ?_
  -- The slice maps act on the entries by the components of `α` and `β`.
  exact (ConcreteCategory.comp_apply _ _ _).trans <|
    (congrArg _ (ModCat.tensor_map_app_tmul ((LinearBimod.sliceRightFunctor d).map α)
      (N.sliceLeft e) X x y)).trans
      (ModCat.tensor_obj_map_tmul (M'.sliceRight d) ((LinearBimod.sliceLeftFunctor e).map β) X _ y)

/-- A map of the first bimodule acts on the first entry of a pure tensor. -/
@[simp]
theorem tensor_map_app_tmul {M M' : Bimod.{w} D C} (α : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (e : E) (X : C) (x : M.eval d X) (y : N.eval X e) :
    ((tensor.map α).app N).hom.app (op ⟨d, op e⟩) (tmul X x y) =
      tmul X (α.hom.app (op ⟨d, op X⟩) x) y := by
  simpa using tensorMap_tmul α (𝟙 N) d e X x y

/-- A map of the second bimodule acts on the second entry of a pure tensor. -/
@[simp]
theorem tensor_obj_map_tmul (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (β : N ⟶ N')
    (d : D) (e : E) (X : C) (x : M.eval d X) (y : N.eval X e) :
    ((tensor.obj M).map β).hom.app (op ⟨d, op e⟩) (tmul X x y) =
      tmul X x (β.hom.app (op ⟨X, op e⟩) y) := by
  simpa using tensorMap_tmul (𝟙 M) β d e X x y

/-- Tensor a `(D, C)`-bimodule with a left `C`-module, retaining the left `D`-action. -/
def tensorLeft (M : Bimod.{w} D C) : ModCat.{w} C ⥤ ModCat.{w} D :=
  ObjectProperty.lift _
    (ModCat.tensor.flip ⋙ (Functor.whiskeringLeft _ _ _).obj M.rightSlices)
    fun F ↦ (additiveFunctor_iff (M.rightSlices ⋙ ModCat.tensor.flip.obj F)).2 inferInstance

instance (M : Bimod.{w} D C) : (tensorLeft M).Additive := by
  unfold tensorLeft
  infer_instance

/-- Evaluating the left tensor at `d` is naturally the coend tensor of the right slice
`M(d, -)` with the input module. -/
def tensorLeftCompEvaluationIso (M : Bimod.{w} D C) (d : D) :
    tensorLeft M ⋙ AdditiveFunctor.forget _ _ ⋙ (evaluation _ _).obj (op d) ≅
      ModCat.tensor.obj (M.sliceRight d) :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- A pure tensor in the value of the left tensor at `d`. -/
def tensorLeftTmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) : ((tensorLeft M).obj F).obj.obj (op d) :=
  (tensorLeftCompEvaluationIso M d).inv.app F (ModCat.tmul X x y)

/-- The evaluation isomorphism sends a pure tensor of the left tensor to the slice coend. -/
@[simp]
theorem tensorLeftCompEvaluationIso_hom_app_tmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    ConcreteCategory.hom (X := ((tensorLeft M).obj F).obj.obj (op d))
      (Y := ModCat.tensorObj (M.sliceRight d) F) ((tensorLeftCompEvaluationIso M d).hom.app F)
      (tensorLeftTmul M F d X x y) = ModCat.tmul X x y := by
  simpa only [tensorLeftTmul, Iso.app_inv, Iso.app_hom, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom ((tensorLeftCompEvaluationIso M d).app F).inv_hom_id
      (ModCat.tmul X x y)

/-- The inverse evaluation comparison sends a slice pure tensor to a pure tensor of the left
tensor. -/
@[simp]
theorem tensorLeftCompEvaluationIso_inv_app_tmul
    (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    ConcreteCategory.hom (X := ModCat.tensorObj (M.sliceRight d) F)
      (Y := ((tensorLeft M).obj F).obj.obj (op d)) ((tensorLeftCompEvaluationIso M d).inv.app F)
      (ModCat.tmul X x y) = tensorLeftTmul M F d X x y :=
  (rfl)

/-- Homomorphisms from the left tensor evaluated at `d` are determined by pure tensors. -/
@[ext]
theorem tensorLeft_obj_obj_hom_ext {M : Bimod.{w} D C} {F : ModCat.{w} C} {d : D}
    {A : AddCommGrpCat.{w}} {p q : ((tensorLeft M).obj F).obj.obj (op d) ⟶ A}
    (h : ∀ (X : C) (x : M.eval d X) (y : F.obj.obj (op X)),
      p (tensorLeftTmul M F d X x y) = q (tensorLeftTmul M F d X x y)) : p = q := by
  refine (cancel_epi ((tensorLeftCompEvaluationIso M d).app F).inv).mp
    (ModCat.tensorObj_hom_ext fun X x y ↦ ?_)
  simp only [ConcreteCategory.comp_apply, Iso.app_inv]
  -- By definition, `tensorLeftTmul` applies the inverse comparison to the slice pure tensor.
  exact h X x y

/-- A middle morphism can be moved between the two entries of a pure tensor of the left tensor. -/
theorem tensorLeftTmul_balance (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    {X Y : C} (f : X ⟶ Y) (x : M.eval d X) (y : F.obj.obj (op Y)) :
    tensorLeftTmul M F d Y ((M.sliceRight d).obj.map f.op.op x) y =
      tensorLeftTmul M F d X x (F.obj.map f.op y) :=
  congrArg (fun z ↦ (tensorLeftCompEvaluationIso M d).inv.app F z)
    (ModCat.tmul_balance (G := M.sliceRight d) (F := F) f x y)

/-- The bilinear pairing defining the pure tensors of the left tensor at `d`. -/
def tensorLeftTmulLinear (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D) (X : C) :
    M.eval d X →ₗ[ℤ] F.obj.obj (op X) →ₗ[ℤ] ((tensorLeft M).obj F).obj.obj (op d) :=
  (ModCat.tmulLinear X).compr₂ ((tensorLeftCompEvaluationIso M d).inv.app F).hom.toIntLinearMap

/-- The bilinear pairing for the left tensor evaluates to a pure tensor. -/
@[simp]
theorem tensorLeftTmulLinear_apply (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    tensorLeftTmulLinear M F d X x y = tensorLeftTmul M F d X x y :=
  (rfl)

/-- A pure tensor of the left tensor is additive in its second entry. -/
@[simp]
theorem tensorLeftTmul_add (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y z : F.obj.obj (op X)) :
    tensorLeftTmul M F d X x (y + z) = tensorLeftTmul M F d X x y + tensorLeftTmul M F d X x z := by
  simpa only [tensorLeftTmulLinear_apply] using map_add (tensorLeftTmulLinear M F d X x) y z

/-- A pure tensor of the left tensor is additive in its first entry. -/
@[simp]
theorem add_tensorLeftTmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x y : M.eval d X) (z : F.obj.obj (op X)) :
    tensorLeftTmul M F d X (x + y) z = tensorLeftTmul M F d X x z + tensorLeftTmul M F d X y z := by
  simpa only [LinearMap.flip_apply, tensorLeftTmulLinear_apply] using
    ((tensorLeftTmulLinear M F d X).flip z).map_add x y

/-- A pure tensor of the left tensor vanishes when its second entry is zero. -/
@[simp]
theorem tensorLeftTmul_zero (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) : tensorLeftTmul M F d X x 0 = 0 := by
  simpa only [tensorLeftTmulLinear_apply] using map_zero (tensorLeftTmulLinear M F d X x)

/-- A pure tensor of the left tensor vanishes when its first entry is zero. -/
@[simp]
theorem zero_tensorLeftTmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (y : F.obj.obj (op X)) : tensorLeftTmul M F d X 0 y = 0 := by
  simpa only [LinearMap.flip_apply, tensorLeftTmulLinear_apply] using
    ((tensorLeftTmulLinear M F d X).flip y).map_zero

/-- Negating the second entry of a pure tensor of the left tensor negates the tensor. -/
@[simp]
theorem tensorLeftTmul_neg (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    tensorLeftTmul M F d X x (-y) = -tensorLeftTmul M F d X x y := by
  simpa only [tensorLeftTmulLinear_apply] using map_neg (tensorLeftTmulLinear M F d X x) y

/-- Negating the first entry of a pure tensor of the left tensor negates the tensor. -/
@[simp]
theorem neg_tensorLeftTmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    tensorLeftTmul M F d X (-x) y = -tensorLeftTmul M F d X x y := by
  simpa only [LinearMap.flip_apply, tensorLeftTmulLinear_apply] using
    map_neg ((tensorLeftTmulLinear M F d X).flip y) x

/-- A pure tensor of the left tensor distributes over subtraction in its second entry. -/
@[simp]
theorem tensorLeftTmul_sub (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x : M.eval d X) (y z : F.obj.obj (op X)) :
    tensorLeftTmul M F d X x (y - z) = tensorLeftTmul M F d X x y - tensorLeftTmul M F d X x z := by
  simpa only [tensorLeftTmulLinear_apply] using map_sub (tensorLeftTmulLinear M F d X x) y z

/-- A pure tensor of the left tensor distributes over subtraction in its first entry. -/
@[simp]
theorem sub_tensorLeftTmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D)
    (X : C) (x y : M.eval d X) (z : F.obj.obj (op X)) :
    tensorLeftTmul M F d X (x - y) z = tensorLeftTmul M F d X x z - tensorLeftTmul M F d X y z := by
  simpa only [LinearMap.flip_apply, tensorLeftTmulLinear_apply] using
    map_sub ((tensorLeftTmulLinear M F d X).flip z) x y

/-- Extend a balanced family of bilinear maps to the value of the left tensor at `d`. -/
def tensorLeftDesc (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D) {A : AddCommGrpCat.{w}}
    (b : ∀ X : C, M.eval d X →ₗ[ℤ] F.obj.obj (op X) →ₗ[ℤ] A)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : M.eval d X) (y : F.obj.obj (op Y)),
      b Y ((M.sliceRight d).obj.map f.op.op x) y = b X x (F.obj.map f.op y)) :
    ((tensorLeft M).obj F).obj.obj (op d) ⟶ A :=
  ((tensorLeftCompEvaluationIso M d).app F).hom ≫ ModCat.tensorDesc b hb

/-- The homomorphism induced by a balanced family agrees with that family on left pure tensors. -/
@[simp]
theorem tensorLeftDesc_tmul (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : D) {A : AddCommGrpCat.{w}}
    (b : ∀ X : C, M.eval d X →ₗ[ℤ] F.obj.obj (op X) →ₗ[ℤ] A)
    (hb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : M.eval d X) (y : F.obj.obj (op Y)),
      b Y ((M.sliceRight d).obj.map f.op.op x) y = b X x (F.obj.map f.op y))
    (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    tensorLeftDesc M F d b hb (tensorLeftTmul M F d X x y) = b X x y := by
  rw [tensorLeftDesc, ConcreteCategory.comp_apply, Iso.app_hom,
    tensorLeftCompEvaluationIso_hom_app_tmul]
  exact ModCat.tensorDesc_tmul (G := M.sliceRight d) (F := F) b hb X x y

/-- Pure tensors generate each value of the left tensor as an additive group. -/
@[elab_as_elim]
theorem tensorLeft_obj_obj_induction_on {M : Bimod.{w} D C} {F : ModCat.{w} C} {d : D}
    {p : ((tensorLeft M).obj F).obj.obj (op d) → Prop} (z : ((tensorLeft M).obj F).obj.obj (op d))
    (zero : p 0) (add : ∀ a b, p a → p b → p (a + b)) (neg : ∀ a, p a → p (-a))
    (pure : ∀ X x y, p (tensorLeftTmul M F d X x y)) : p z := by
  let i := (tensorLeftCompEvaluationIso M d).app F
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso i.inv).2 z
  refine ModCat.tensorObj_induction_on (p := fun a ↦ p (i.inv a)) a ?_ ?_ ?_ ?_
  · simpa only [map_zero] using zero
  · intro a b ha hb
    simpa only [_root_.map_add] using add _ _ ha hb
  · intro a ha
    simpa only [_root_.map_neg] using neg _ ha
  · intro X x y
    simp only [i, Iso.app_inv]
    rw [tensorLeftCompEvaluationIso_inv_app_tmul M F d X x y]
    exact pure X x y

/-- A map of left modules acts on the second entry of a pure tensor of the left tensor. -/
@[simp]
theorem tensorLeft_map_hom_app_tmul (M : Bimod.{w} D C) {F F' : ModCat.{w} C} (φ : F ⟶ F')
    (d : D) (X : C) (x : M.eval d X) (y : F.obj.obj (op X)) :
    ((tensorLeft M).map φ).hom.app (op d) (tensorLeftTmul M F d X x y) =
      tensorLeftTmul M F' d X x (φ.hom.app (op X) y) := by
  have h := ConcreteCategory.congr_hom ((tensorLeftCompEvaluationIso M d).inv.naturality φ)
    (ModCat.tmul X x y)
  simpa only [Functor.comp_map, evaluation_obj_map, AdditiveFunctor.forget_map,
    ConcreteCategory.comp_apply, ModCat.tensor_obj_map_tmul (M.sliceRight d) φ X x y,
    tensorLeftTmul] using h.symm

/-- Through the evaluation comparisons, a morphism of `Dᵒᵖ` acts on the left tensor by the
coend tensor of the induced map of right slices. -/
theorem tensorLeft_obj_obj_map (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : D} (f : d ⟶ d') :
    ((tensorLeft M).obj F).obj.map f.op =
      (tensorLeftCompEvaluationIso M d').hom.app F ≫
        (ModCat.tensor.map (M.rightSlices.map f.op)).app F ≫
          (tensorLeftCompEvaluationIso M d).inv.app F :=
  -- Both comparisons are identities, and `tensorLeft` maps `f` by the coend tensor of the slices.
  (rfl)

/-- A morphism of `D` acts on the first entry of a pure tensor in the left tensor. -/
@[simp]
theorem tensorLeft_obj_map_tmul (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : D}
    (f : d ⟶ d') (X : C) (x : M.eval d' X) (y : F.obj.obj (op X)) :
    ((tensorLeft M).obj F).obj.map f.op (tensorLeftTmul M F d' X x y) =
      tensorLeftTmul M F d X (M.obj.map (LinearTensor.tmul f (𝟙 (op X))).op x) y := by
  rw [tensorLeft_obj_obj_map, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    tensorLeftCompEvaluationIso_hom_app_tmul]
  -- The right slice map acts on the first entry by `M` applied to `f` tensored with an identity.
  exact congrArg _ (ModCat.tensor_map_app_tmul (M.rightSlices.map f.op) F X x y)

end TauCeti.ModCat.Bimod
