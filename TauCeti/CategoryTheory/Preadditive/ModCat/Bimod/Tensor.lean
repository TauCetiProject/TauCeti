/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Currying
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

/-!
# Tensor products of bimodules over preadditive categories

For a `(D, C)`-bimodule `M` and a `(C, E)`-bimodule `N`, the tensor product at
`(d, e)` is the coend tensor of the right `C`-module `M(d, -)` and the left
`C`-module `N(-, e)`. The two outer actions come from functoriality of the
coend tensor. The same construction with a left `C`-module as the second
factor gives a functor to left `D`-modules. The construction applies
`ModCat.tensor` to the slices and uses `LinearTensor.curryLeft` and
`LinearTensor.uncurryLeft` to assemble the actions.

Tensoring preserves small colimits separately in each factor. Tensoring
a bimodule with a left representable recovers the corresponding left slice.

See B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6,
pp. 26–29, especially the tensor product with operators preceding equation (5).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ u₃ v₁ v₂ v₃

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

section Tensor

variable [EssentiallySmall.{w} C]

/-- Tensoring with a bimodule sends left modules over its right category to left modules
over its left category. -/
-- Expose the construction so that each value is the coend tensor of a right slice.
@[expose]
def tensorLeft (M : Bimod.{w} D C) : ModCat.{w} C ⥤ ModCat.{w} D :=
  ObjectProperty.lift _ (ModCat.tensor.flip ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
    (fun F ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (rightSlices M ⋙ ModCat.tensor.flip.obj F).Additive))

@[simp]
theorem tensorLeft_obj_obj_obj (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : Dᵒᵖ) :
    ((tensorLeft M).obj F).obj.obj d = tensorObj (M.sliceRight d.unop) F := (rfl)

@[simp]
theorem tensorLeft_obj_obj_map (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : Dᵒᵖ}
    (f : d ⟶ d') :
    ((tensorLeft M).obj F).obj.map f =
      eqToHom (tensorLeft_obj_obj_obj M F d) ≫
        (ModCat.tensor.map ((rightSlices M).map f)).app F ≫
        eqToHom (tensorLeft_obj_obj_obj M F d').symm :=
  (rfl)

@[simp]
theorem tensorLeft_map_hom_app (M : Bimod.{w} D C) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (d : Dᵒᵖ) :
    ((tensorLeft M).map f).hom.app d =
      eqToHom (tensorLeft_obj_obj_obj M F d) ≫ (ModCat.tensor.obj (M.sliceRight d.unop)).map f ≫
        eqToHom (tensorLeft_obj_obj_obj M F' d).symm :=
  (rfl)

/-- A morphism of `D` acts on a pure tensor through the left slice of `M`. -/
-- Not a simp lemma: the simp lemma `tensorLeft_obj_obj_map` already unfolds the left-hand side.
theorem tensorLeft_obj_obj_map_tmul (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : Dᵒᵖ}
    (f : d ⟶ d') (c : C) (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    ((tensorLeft M).obj F).obj.map f (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      ModCat.tmul (G := M.sliceRight d'.unop) c ((M.sliceLeft c).obj.map f m) y :=
  tensor_map_app_tmul ((rightSlices M).map f) F c (G := M.sliceRight d.unop) m y

/-- A morphism of left `C`-modules acts on the second factor of a pure tensor. -/
-- Not a simp lemma: the simp lemma `tensorLeft_map_hom_app` already unfolds the left-hand side.
theorem tensorLeft_map_hom_app_tmul (M : Bimod.{w} D C) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (d : Dᵒᵖ) (c : C) (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    ((tensorLeft M).map f).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      ModCat.tmul (G := M.sliceRight d.unop) c m (f.hom.app (op c) y) :=
  tensor_obj_map_tmul (M.sliceRight d.unop) f c m y

/-- Evaluating the left module obtained by tensoring with `M` is naturally isomorphic
to tensoring with the corresponding right slice of `M`. -/
def tensorLeftCompEvaluationIso (M : Bimod.{w} D C) (d : D) :
    tensorLeft M ⋙ (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op d) ≅
      ModCat.tensor.obj (M.sliceRight d) :=
  Iso.refl _

@[simp]
theorem tensorLeftCompEvaluationIso_hom_app (M : Bimod.{w} D C) (d : D) (F : ModCat.{w} C) :
    (tensorLeftCompEvaluationIso M d).hom.app F = eqToHom (tensorLeft_obj_obj_obj M F (op d)) :=
  (rfl)

@[simp]
theorem tensorLeftCompEvaluationIso_inv_app (M : Bimod.{w} D C) (d : D) (F : ModCat.{w} C) :
    (tensorLeftCompEvaluationIso M d).inv.app F =
      eqToHom (tensorLeft_obj_obj_obj M F (op d)).symm :=
  (rfl)

instance (M : Bimod.{w} D C) : (tensorLeft M).Additive := by
  constructor
  intro F F' f g
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext d
  exact (ModCat.tensor.obj (M.sliceRight d.unop)).map_add

instance (M : Bimod.{w} D C) : PreservesColimitsOfSize.{w, w} (tensorLeft M) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun d ↦
    preservesColimits_of_natIso (tensorLeftCompEvaluationIso M d).symm

/-- A morphism of bimodules induces a natural transformation between tensoring with them, which
acts on the first factor of each pure tensor. -/
def tensorLeftMap {M M' : Bimod.{w} D C} (m : M ⟶ M') : tensorLeft M ⟶ tensorLeft M' where
  app F := ObjectProperty.homMk
    { app d := (ModCat.tensor.map ((LinearBimod.sliceRightFunctor d.unop).map m)).app F
      naturality d d' f := by
        apply ModCat.tensorObj_hom_ext
        intro c x y
        -- Both composites are evaluated on a pure tensor, one map at a time. The goal only
        -- typechecks after unfolding `tensorLeft`, so `rw` and `simp` cannot rewrite in it and
        -- the steps are chained with `Eq.trans`.
        let m' := (LinearBimod.sliceRightFunctor d'.unop).map m
        refine (congrArg ((ModCat.tensor.map m').app F)
          (tensorLeft_obj_obj_map_tmul M F f c x y)).trans
          (((ModCat.tensor_map_app_tmul _ F c _ y).trans ?_).trans
          (congrArg (((tensorLeft M').obj F).obj.map f)
            (ModCat.tensor_map_app_tmul _ F c x y)).symm)
        refine (congrArg (fun z ↦ ModCat.tmul (G := M'.sliceRight d'.unop) c z y)
          (ConcreteCategory.congr_hom (m.hom.naturality _) x)).trans ?_
        exact (tensorLeft_obj_obj_map_tmul M' F f c _ y).symm }
  naturality F F' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ModCat.tensorObj_hom_ext
    intro c x y
    exact (congrArg ((ModCat.tensor.map ((LinearBimod.sliceRightFunctor d.unop).map m)).app F')
      (tensorLeft_map_hom_app_tmul M f d c x y)).trans
      (((ModCat.tensor_map_app_tmul _ F' c x _)).trans
      ((tensorLeft_map_hom_app_tmul M' f d c _ y).symm.trans
      (congrArg (((tensorLeft M').map f).hom.app d) (ModCat.tensor_map_app_tmul _ F c x y)).symm))

/-- The transformation induced by a bimodule morphism applies it to the first factor of a pure
tensor. -/
@[simp]
theorem tensorLeftMap_app_hom_app_tmul {M M' : Bimod.{w} D C} (m : M ⟶ M') (F : ModCat.{w} C)
    (d : Dᵒᵖ) (c : C) (x : M.eval d.unop c) (y : F.obj.obj (op c)) :
    ((tensorLeftMap m).app F).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c x y) =
      ModCat.tmul (G := M'.sliceRight d.unop) c (m.hom.app (op ⟨d.unop, op c⟩) x) y :=
  ModCat.tensor_map_app_tmul ((LinearBimod.sliceRightFunctor d.unop).map m) F c x y

/-- Two transformations out of `tensorLeft M` agree if they agree on all pure tensors. -/
theorem tensorLeft_hom_ext {M : Bimod.{w} D C} {G : ModCat.{w} C ⥤ ModCat.{w} D}
    {α β : tensorLeft M ⟶ G}
    (h : ∀ (F : ModCat.{w} C) (d : Dᵒᵖ) (c : C) (x : M.eval d.unop c) (y : F.obj.obj (op c)),
      (α.app F).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c x y) =
        (β.app F).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c x y)) :
    α = β := by
  apply NatTrans.ext
  funext F
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext d
  exact ModCat.tensorObj_hom_ext (h F d)

@[simp]
theorem tensorLeftMap_id (M : Bimod.{w} D C) : tensorLeftMap (𝟙 M) = 𝟙 (tensorLeft M) :=
  tensorLeft_hom_ext fun F d c x y ↦ tensorLeftMap_app_hom_app_tmul (𝟙 M) F d c x y

@[simp, reassoc]
theorem tensorLeftMap_comp {M M' M'' : Bimod.{w} D C} (m : M ⟶ M') (m' : M' ⟶ M'') :
    tensorLeftMap (m ≫ m') = tensorLeftMap m ≫ tensorLeftMap m' :=
  tensorLeft_hom_ext fun F d c x y ↦
    (tensorLeftMap_app_hom_app_tmul (m ≫ m') F d c x y).trans
      ((tensorLeftMap_app_hom_app_tmul m' F d c _ y).symm.trans
      (congrArg (((tensorLeftMap m').app F).hom.app d)
        (tensorLeftMap_app_hom_app_tmul m F d c x y)).symm)

/-- An isomorphism of bimodules induces an isomorphism between tensoring with them. -/
@[expose, simps]
def tensorLeftMapIso {M M' : Bimod.{w} D C} (e : M ≅ M') : tensorLeft M ≅ tensorLeft M' where
  hom := tensorLeftMap e.hom
  inv := tensorLeftMap e.inv
  hom_inv_id := by rw [← tensorLeftMap_comp, e.hom_inv_id, tensorLeftMap_id]
  inv_hom_id := by rw [← tensorLeftMap_comp, e.inv_hom_id, tensorLeftMap_id]

/-- Tensoring with a bimodule, functorial in the bimodule. -/
-- Expose the construction so that its value at `M` is `tensorLeft M` on the nose, which the
-- statement of `tensoringLeft_map` needs.
@[expose]
def tensoringLeft : Bimod.{w} D C ⥤ ModCat.{w} C ⥤ ModCat.{w} D where
  obj := tensorLeft
  map := tensorLeftMap
  map_id := tensorLeftMap_id
  map_comp := tensorLeftMap_comp

@[simp]
theorem tensoringLeft_obj (M : Bimod.{w} D C) : tensoringLeft.obj M = tensorLeft M := (rfl)

@[simp]
theorem tensoringLeft_map {M M' : Bimod.{w} D C} (m : M ⟶ M') :
    tensoringLeft.map m = tensorLeftMap m :=
  (rfl)

/-- A bimodule morphism induces a natural transformation between functors of left slices. -/
private def leftSlicesMap {N N' : Bimod.{w} C E} (n : N ⟶ N') :
    leftSlices N ⟶ leftSlices N' where
  app e := (LinearBimod.sliceLeftFunctor e.unop.unop).map n
  naturality e e' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    exact n.hom.naturality (LinearTensor.tmul (𝟙 c.unop) f.unop).op

/-- Tensor a right module with each left slice of a bimodule. -/
private def tensorLeftSlices (N : Bimod.{w} C E) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} Eᵒᵖ :=
  ObjectProperty.lift _ (ModCat.tensor ⋙ (whiskeringLeft _ _ _).obj (leftSlices N))
    (fun G ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (leftSlices N ⋙ ModCat.tensor.obj G).Additive))

private instance (N : Bimod.{w} C E) : (tensorLeftSlices N).Additive := by
  unfold tensorLeftSlices
  infer_instance

/-- The transformation induced by a map of the second bimodule. -/
private def tensorLeftSlicesMap {N N' : Bimod.{w} C E} (n : N ⟶ N') :
    tensorLeftSlices N ⟶ tensorLeftSlices N' where
  app G := ObjectProperty.homMk (whiskerRight (leftSlicesMap n) (ModCat.tensor.obj G))
  naturality G G' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact ((ModCat.tensor.map f).naturality ((leftSlicesMap n).app e)).symm

/-- Tensoring a right module with the left slices is functorial in the bimodule. -/
private def tensorLeftSlicesFunctor : Bimod.{w} C E ⥤ ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} Eᵒᵖ where
  obj := tensorLeftSlices
  map := tensorLeftSlicesMap
  map_id N := by
    apply NatTrans.ext
    funext G
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact (ModCat.tensor.obj G).map_id _
  map_comp n n' := by
    apply NatTrans.ext
    funext G
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact (ModCat.tensor.obj G).map_comp ((leftSlicesMap n).app e) ((leftSlicesMap n').app e)

/-- The tensor product in curried form, functorial in the two bimodules. -/
private def curriedTensor :
    Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ (Dᵒᵖ ⥤+ ModCat.{w} Eᵒᵖ) where
  obj M :=
    ObjectProperty.lift _
      (tensorLeftSlicesFunctor ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
      (fun N ↦ (additiveFunctor_iff _).2
        (inferInstanceAs (rightSlices M ⋙ tensorLeftSlices N).Additive))
  map {M M'} m :=
    { app N := ObjectProperty.homMk (whiskerRight
        ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom (tensorLeftSlices N))
      naturality N N' n := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext d
        exact ((tensorLeftSlicesMap n).naturality
          (((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom.app d)).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    apply ObjectProperty.hom_ext
    exact whiskerRight_id' (tensorLeftSlices N)
  map_comp m m' := by
    apply NatTrans.ext
    funext N
    apply ObjectProperty.hom_ext
    exact whiskerRight_comp ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom
      ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m').hom (tensorLeftSlices N)

/-- Tensor a `(D, C)`-bimodule with a `(C, E)`-bimodule over `C`. At `(d, e)` this uses the
right `C`-module at `d` and the left `C`-module at `e`. -/
def tensor : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E :=
  curriedTensor ⋙ (whiskeringRight _ _ _).obj (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat)

/-- Evaluation of the bimodule tensor is the coend tensor of the two slices. -/
@[simp]
theorem tensor_eval (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    ((tensor.obj M).obj N : Bimod.{w} D E).eval d e =
      tensorObj (M.sliceRight d) (N.sliceLeft e) := by
  simp only [LinearBimod.eval, tensor, Functor.comp_obj, whiskeringRight_obj_obj,
    LinearTensor.uncurryLeft_obj_obj]
  -- The object of the curried tensor applies the coend to the two slices.
  rfl

/-- A morphism in the second bimodule variable acts on the left slice in the coend. -/
@[reassoc]
theorem tensor_obj_map_hom_app (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (n : N ⟶ N')
    (d : D) (e : E) :
    ((tensor.obj M).map n).hom.app (op ⟨d, op e⟩) =
      eqToHom (tensor_eval M N d e) ≫
        (ModCat.tensor.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map n) ≫
        eqToHom (tensor_eval M N' d e).symm := by
  -- At this component the outer whiskering applies the uncurrying functor to the curried map.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).map
    ((curriedTensor.obj M).map n)).hom.app (op ⟨d, op e⟩) = _
  rw [LinearTensor.uncurryLeft_map_app]
  -- The curried map comes from tensorLeftSlicesMap, and both evaluation casts are identities.
  rfl

/-- A morphism in the first bimodule variable acts on the right slice in the coend. -/
@[reassoc]
theorem tensor_map_app_hom_app {M M' : Bimod.{w} D C} (m : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (e : E) :
    ((tensor.map m).app N).hom.app (op ⟨d, op e⟩) =
      eqToHom (tensor_eval M N d e) ≫
        (ModCat.tensor.map ((LinearBimod.sliceRightFunctor d).map m)).app (N.sliceLeft e) ≫
        eqToHom (tensor_eval M' N d e).symm := by
  -- Evaluating the whiskered transformation at `N` gives a map of curried bimodules.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).map
    ((curriedTensor.map m).app N)).hom.app (op ⟨d, op e⟩) = _
  rw [LinearTensor.uncurryLeft_map_app]
  -- The curried map whiskers the right-slice map with tensorLeftSlices N.
  -- Both evaluation casts are identities.
  rfl

/-- Transport the coend's bilinear pure tensor map to the evaluated bimodule tensor. -/
private def tmulLinear (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E) :
    M.eval d c →ₗ[ℤ] N.eval c e →ₗ[ℤ] ((tensor.obj M).obj N).eval d e :=
  (ModCat.tmulLinear (G := M.sliceRight d) (F := N.sliceLeft e) c).compr₂
    (eqToHom (tensor_eval M N d e).symm).hom.toIntLinearMap

/-- The class of a pure tensor at the middle object `c`. -/
def tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y : N.eval c e) : ((tensor.obj M).obj N).eval d e :=
  tmulLinear M N d c e x y

/-- A pure tensor is the transported coend pure tensor of the right and left slices. -/
theorem tmul_eq (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y : N.eval c e) :
    tmul M N d c e x y =
      eqToHom (tensor_eval M N d e).symm
        (ModCat.tmul (G := M.sliceRight d) (F := N.sliceLeft e) c x y) :=
  (rfl)

@[simp]
theorem tensor_eval_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y : N.eval c e) :
    eqToHom (tensor_eval M N d e) (tmul M N d c e x y) =
      ModCat.tmul (G := M.sliceRight d) (F := N.sliceLeft e) c x y := by
  rw [tmul_eq]
  exact ConcreteCategory.congr_hom (eqToIso (tensor_eval M N d e).symm).hom_inv_id _

/-- Extend balanced bilinear maps to a homomorphism from the tensor evaluated at `(d, e)`. -/
def tensorEvalDesc {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    {A : AddCommGrpCat.{w}} (b : ∀ c : C, M.eval d c →ₗ[ℤ] N.eval c e →ₗ[ℤ] A)
    (hb : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (x : M.eval d c) (y : N.eval c' e),
      b c' (M.obj.map (LinearTensor.tmul (𝟙 d) f.op).op x) y =
        b c x (N.obj.map (LinearTensor.tmul f (𝟙 (op e))).op y)) :
    ((tensor.obj M).obj N).eval d e ⟶ A :=
  eqToHom (tensor_eval M N d e) ≫ ModCat.tensorDesc (G := M.sliceRight d) (F := N.sliceLeft e) b hb

@[simp]
theorem tensorEvalDesc_tmul {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    {A : AddCommGrpCat.{w}} (b : ∀ c : C, M.eval d c →ₗ[ℤ] N.eval c e →ₗ[ℤ] A)
    (hb : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (x : M.eval d c) (y : N.eval c' e),
      b c' (M.obj.map (LinearTensor.tmul (𝟙 d) f.op).op x) y =
        b c x (N.obj.map (LinearTensor.tmul f (𝟙 (op e))).op y))
    (c : C) (x : M.eval d c) (y : N.eval c e) :
    tensorEvalDesc b hb (tmul M N d c e x y) = b c x y := by
  simp only [tensorEvalDesc, ConcreteCategory.comp_apply, tensor_eval_tmul]
  exact ModCat.tensorDesc_tmul (G := M.sliceRight d) (F := N.sliceLeft e) b hb c x y

/-- Pure tensors generate every value of the bimodule tensor product as an abelian group. -/
@[elab_as_elim]
theorem tensorEval_induction_on {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    {p : ((tensor.obj M).obj N).eval d e → Prop} (z : ((tensor.obj M).obj N).eval d e)
    (zero : p 0) (add : ∀ a b, p a → p b → p (a + b)) (neg : ∀ a, p a → p (-a))
    (pure : ∀ c x y, p (tmul M N d c e x y)) : p z := by
  let i := eqToIso (tensor_eval M N d e).symm
  have h (t : tensorObj (M.sliceRight d) (N.sliceLeft e)) : p (i.hom t) := by
    induction t using ModCat.tensorObj_induction_on with
    | zero => simpa only [_root_.map_zero i.hom.hom] using zero
    | add a b ha hb => simpa only [_root_.map_add i.hom.hom] using add _ _ ha hb
    | neg a ha => simpa only [_root_.map_neg i.hom.hom] using neg _ ha
    | pure c x y => exact pure c x y
  have hz : i.hom (i.inv z) = z :=
    ConcreteCategory.congr_hom i.inv_hom_id z
  rw [← hz]
  exact h (i.inv z)

@[simp]
theorem tmul_add (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y y' : N.eval c e) :
    tmul M N d c e x (y + y') = tmul M N d c e x y + tmul M N d c e x y' :=
  _root_.map_add (tmulLinear M N d c e x) _ _

@[simp]
theorem add_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x x' : M.eval d c) (y : N.eval c e) :
    tmul M N d c e (x + x') y = tmul M N d c e x y + tmul M N d c e x' y :=
  _root_.map_add ((tmulLinear M N d c e).flip y) _ _

@[simp]
theorem tmul_zero (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) : tmul M N d c e x 0 = 0 :=
  _root_.map_zero (tmulLinear M N d c e x)

@[simp]
theorem zero_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (y : N.eval c e) : tmul M N d c e 0 y = 0 :=
  _root_.map_zero ((tmulLinear M N d c e).flip y)

@[simp]
theorem tmul_neg (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y : N.eval c e) : tmul M N d c e x (-y) = -tmul M N d c e x y :=
  _root_.map_neg (tmulLinear M N d c e x) _

@[simp]
theorem neg_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y : N.eval c e) : tmul M N d c e (-x) y = -tmul M N d c e x y :=
  _root_.map_neg ((tmulLinear M N d c e).flip y) _

@[simp]
theorem tmul_sub (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x : M.eval d c) (y y' : N.eval c e) :
    tmul M N d c e x (y - y') = tmul M N d c e x y - tmul M N d c e x y' :=
  _root_.map_sub (tmulLinear M N d c e x) _ _

@[simp]
theorem sub_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C) (e : E)
    (x x' : M.eval d c) (y : N.eval c e) :
    tmul M N d c e (x - x') y = tmul M N d c e x y - tmul M N d c e x' y :=
  _root_.map_sub ((tmulLinear M N d c e).flip y) _ _

/-- Moving a middle arrow between the two factors leaves the pure tensor's class unchanged. -/
theorem tmul_balance (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D)
    {c c' : C} (f : c ⟶ c') (e : E) (x : M.eval d c) (y : N.eval c' e) :
    tmul M N d c' e (M.obj.map (LinearTensor.tmul (𝟙 d) f.op).op x) y =
      tmul M N d c e x (N.obj.map (LinearTensor.tmul f (𝟙 (op e))).op y) := by
  rw [tmul_eq, tmul_eq]
  exact congrArg _ (ModCat.tmul_balance (G := M.sliceRight d) (F := N.sliceLeft e) f x y)

@[simp]
theorem tensor_obj_map_tmul (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (n : N ⟶ N')
    (d : D) (c : C) (e : E) (x : M.eval d c) (y : N.eval c e) :
    ((tensor.obj M).map n).hom.app (op ⟨d, op e⟩) (tmul M N d c e x y) =
      tmul M N' d c e x (n.hom.app (op ⟨c, op e⟩) y) := by
  rw [tensor_obj_map_hom_app]
  simp only [ConcreteCategory.comp_apply, tensor_eval_tmul]
  rw [tmul_eq]
  exact congrArg _
    (ModCat.tensor_obj_map_tmul (M.sliceRight d) ((LinearBimod.sliceLeftFunctor e).map n) c x y)

@[simp]
theorem tensor_map_app_tmul {M M' : Bimod.{w} D C} (m : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (c : C) (e : E) (x : M.eval d c) (y : N.eval c e) :
    ((tensor.map m).app N).hom.app (op ⟨d, op e⟩) (tmul M N d c e x y) =
      tmul M' N d c e (m.hom.app (op ⟨d, op c⟩) x) y := by
  rw [tensor_map_app_hom_app]
  simp only [ConcreteCategory.comp_apply, tensor_eval_tmul]
  rw [tmul_eq]
  exact congrArg _
    (ModCat.tensor_map_app_tmul ((LinearBimod.sliceRightFunctor d).map m) (N.sliceLeft e) c x y)

private theorem tensor_obj_obj_map_tmul_eq (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} (f : d ⟶ d') {e e' : E} (g : e ⟶ e') :
    ((tensor.obj M).obj N).obj.map (LinearTensor.tmul f g.op).op =
      eqToHom (tensor_eval M N d' e) ≫
        (ModCat.tensor.obj (M.sliceRight d')).map ((leftSlices N).map g.op.op) ≫
        (ModCat.tensor.map ((rightSlices M).map f.op)).app (N.sliceLeft e') ≫
          eqToHom (tensor_eval M N d e').symm := by
  -- Uncurrying computes the action of an elementary tensor in the outer category.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).obj
    ((curriedTensor.obj M).obj N)).obj.map (LinearTensor.tmul f g.op).op = _
  rw [LinearTensor.uncurryLeft_obj_map_tmul]
  -- The maps of the curried functor use leftSlices and the right-slice functor,
  -- with identity casts at the evaluated endpoints.
  rfl

/-- The two outer morphisms act on the respective factors of a pure tensor. -/
@[simp]
theorem tensor_obj_obj_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} (f : d ⟶ d') (c : C) {e e' : E} (g : e ⟶ e')
    (x : M.eval d' c) (y : N.eval c e) :
    ((tensor.obj M).obj N).obj.map (LinearTensor.tmul f g.op).op (tmul M N d' c e x y) =
      tmul M N d c e' (M.obj.map (LinearTensor.tmul f (𝟙 (op c))).op x)
        (N.obj.map (LinearTensor.tmul (𝟙 c) g.op).op y) := by
  rw [tensor_obj_obj_map_tmul_eq]
  simp only [ConcreteCategory.comp_apply, tensor_eval_tmul]
  let α := (rightSlices M).map f.op
  let β := (leftSlices N).map g.op.op
  have h₁ := ModCat.tensor_obj_map_tmul (M.sliceRight d') β c x y
  have h₂ := ModCat.tensor_map_app_tmul α (N.sliceLeft e') c x (β.hom.app (op c) y)
  rw [tmul_eq]
  exact (congrArg ((ModCat.tensor.map α).app (N.sliceLeft e') ≫
    eqToHom (tensor_eval M N d e').symm) h₁).trans (congrArg _ h₂)

/-- On a pure tensor, the right `E`-action on `(M ⊗_C N)(d, -)` acts on the second factor. -/
-- Not a simp lemma: the simp lemma `LinearBimod.sliceRight_obj_map` already unfolds the
-- left-hand side.
theorem tensor_sliceRight_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (c : C)
    {e e' : E} (g : e ⟶ e') (x : M.eval d c) (y : N.eval c e) :
    (((tensor.obj M).obj N).sliceRight d).obj.map g.op.op (tmul M N d c e x y) =
      tmul M N d c e' x ((N.sliceRight c).obj.map g.op.op y) := by
  refine (tensor_obj_obj_map_tmul M N (𝟙 d) c g x y).trans ?_
  rw [LinearTensor.tmul_id_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply]
  -- The two sides now agree by `LinearBimod.sliceRight_obj_map`, but the carrier of `y` is
  -- `N.eval c e` on one side and the value of the right slice on the other, so `rw` cannot
  -- apply that `rfl`-lemma and the sides are identified by unfolding.
  rfl

/-- On a pure tensor, the left `D`-action on `(M ⊗_C N)(-, e)` acts on the first factor. -/
-- Not a simp lemma: the simp lemma `LinearBimod.sliceLeft_obj_map` already unfolds the
-- left-hand side.
theorem tensor_sliceLeft_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E) {d d' : Dᵒᵖ}
    (f : d ⟶ d') (c : C) (e : E) (x : M.eval d.unop c) (y : N.eval c e) :
    (((tensor.obj M).obj N).sliceLeft e).obj.map f (tmul M N d.unop c e x y) =
      tmul M N d'.unop c e ((M.sliceLeft c).obj.map f x) y := by
  refine (tensor_obj_obj_map_tmul M N f.unop c (𝟙 e) x y).trans ?_
  rw [op_id, LinearTensor.tmul_id_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply]
  -- As above, the sides agree by the `rfl`-lemma `LinearBimod.sliceLeft_obj_map` up to the
  -- carrier of `x`, so they are identified by unfolding.
  rfl

/-- Homomorphisms from an evaluated tensor product are determined by pure tensors. -/
@[ext]
theorem tensorEval_hom_ext {M : Bimod.{w} D C} {N : Bimod.{w} C E} {d : D} {e : E}
    {A : AddCommGrpCat.{w}} {f g : ((tensor.obj M).obj N).eval d e ⟶ A}
    (h : ∀ (c : C) (x : M.eval d c) (y : N.eval c e),
      f (tmul M N d c e x y) = g (tmul M N d c e x y)) : f = g :=
  (cancel_epi (eqToHom (tensor_eval M N d e).symm)).mp (tensorObj_hom_ext h)

/-- Maps from a bimodule tensor product agree if they agree on each class of a pure tensor. -/
theorem tensor_hom_ext {M : Bimod.{w} D C} {N : Bimod.{w} C E} {P : Bimod.{w} D E}
    {f g : (tensor.obj M).obj N ⟶ P}
    (h : ∀ (d : D) (c : C) (e : E) (x : M.eval d c) (y : N.eval c e),
      f.hom.app (op ⟨d, op e⟩) (tmul M N d c e x y) =
        g.hom.app (op ⟨d, op e⟩) (tmul M N d c e x y)) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext q
  rcases q with ⟨⟨d, ⟨e⟩⟩⟩
  exact tensorEval_hom_ext (h d · e)

instance (M : Bimod.{w} D C) : (tensor.obj M : Bimod.{w} C E ⥤ Bimod.{w} D E).Additive where
  map_add {_ _ n n'} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext P
    rcases P with ⟨⟨d, ⟨e⟩⟩⟩
    -- Addition of bimodule maps is pointwise.
    change ((tensor.obj M).map (n + n')).hom.app (op ⟨d, op e⟩) =
      ((tensor.obj M).map n).hom.app (op ⟨d, op e⟩) + ((tensor.obj M).map n').hom.app (op ⟨d, op e⟩)
    simp only [tensor_obj_map_hom_app, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

instance (N : Bimod.{w} C E) : ((tensor (D := D)).flip.obj N).Additive where
  map_add {_ _ m m'} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext P
    rcases P with ⟨⟨d, ⟨e⟩⟩⟩
    -- The two summands are evaluated at the same outer pair.
    change ((tensor.map (m + m')).app N).hom.app (op ⟨d, op e⟩) =
      ((tensor.map m).app N).hom.app (op ⟨d, op e⟩) + ((tensor.map m').app N).hom.app (op ⟨d, op e⟩)
    simp only [tensor_map_app_hom_app, Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]

instance : (tensor (D := D) (C := C) (E := E)).Additive where
  map_add {_ _ m m'} := by
    apply NatTrans.ext
    funext N
    exact ((tensor (D := D)).flip.obj N).map_add (f := m) (g := m')

/-- Evaluating a tensor with fixed first bimodule is the coend tensor of its right slice
with the varying left slice. -/
def tensorObjCompEvaluationIso (M : Bimod.{w} D C) (d : D) (e : E) :
    (tensor.obj M : Bimod.{w} C E ⥤ Bimod.{w} D E) ⋙
      (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op ⟨d, op e⟩) ≅
    LinearBimod.sliceLeftFunctor e ⋙ ModCat.tensor.obj (M.sliceRight d) :=
  NatIso.ofComponents (fun N ↦ eqToIso (tensor_eval M N d e)) (by
    intro N N' n
    -- Evaluation of the whiskered functor extracts the same component as the tensor formula.
    change ((tensor.obj M).map n).hom.app (op ⟨d, op e⟩) ≫ eqToHom (tensor_eval M N' d e) = _
    rw [tensor_obj_map_hom_app]
    simp)

/-- Evaluating a tensor with fixed second bimodule is the coend tensor of the varying
right slice with its left slice. -/
def tensorFlipObjCompEvaluationIso (N : Bimod.{w} C E) (d : D) (e : E) :
    ((tensor (D := D)).flip.obj N) ⋙
      (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op ⟨d, op e⟩) ≅
    LinearBimod.sliceRightFunctor d ⋙ ModCat.tensor.flip.obj (N.sliceLeft e) :=
  NatIso.ofComponents (fun M ↦ eqToIso (tensor_eval M N d e)) (by
    intro M M' m
    -- Evaluation of the flipped tensor first takes the component at `N`.
    change ((tensor.map m).app N).hom.app (op ⟨d, op e⟩) ≫ eqToHom (tensor_eval M' N d e) = _
    rw [tensor_map_app_hom_app]
    simp)

@[simp]
theorem tensorObjCompEvaluationIso_hom_app (M : Bimod.{w} D C) (d : D) (e : E)
    (N : Bimod.{w} C E) :
    (tensorObjCompEvaluationIso M d e).hom.app N = eqToHom (tensor_eval M N d e) :=
  (rfl)

@[simp]
theorem tensorFlipObjCompEvaluationIso_hom_app (N : Bimod.{w} C E) (d : D) (e : E)
    (M : Bimod.{w} D C) :
    (tensorFlipObjCompEvaluationIso N d e).hom.app M = eqToHom (tensor_eval M N d e) :=
  (rfl)

@[simp]
theorem tensorObjCompEvaluationIso_inv_app (M : Bimod.{w} D C) (d : D) (e : E)
    (N : Bimod.{w} C E) :
    (tensorObjCompEvaluationIso M d e).inv.app N = eqToHom (tensor_eval M N d e).symm :=
  (rfl)

@[simp]
theorem tensorFlipObjCompEvaluationIso_inv_app (N : Bimod.{w} C E) (d : D) (e : E)
    (M : Bimod.{w} D C) :
    (tensorFlipObjCompEvaluationIso N d e).inv.app M = eqToHom (tensor_eval M N d e).symm :=
  (rfl)

instance (M : Bimod.{w} D C) :
    PreservesColimitsOfSize.{w, w} (tensor.obj M : Bimod.{w} C E ⥤ Bimod.{w} D E) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun ⟨d, ⟨e⟩⟩ ↦
    preservesColimits_of_natIso (tensorObjCompEvaluationIso M d e).symm

instance (N : Bimod.{w} C E) : PreservesColimitsOfSize.{w, w} ((tensor (D := D)).flip.obj N) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun ⟨d, ⟨e⟩⟩ ↦
    preservesColimits_of_natIso (tensorFlipObjCompEvaluationIso N d e).symm

end Tensor

/-- Tensoring with the representable at `c` recovers the left slice at `c`. -/
def tensorLeftYonedaIso [EssentiallySmall.{v₂} C] (M : Bimod.{v₂} D C) (c : C) :
    (tensorLeft M).obj ((yoneda C).obj c) ≅ M.sliceLeft c :=
  ObjectProperty.isoMk _
    (isoWhiskerLeft (rightSlices M) (tensorYonedaIso c))

@[simp]
theorem tensorLeftYonedaIso_hom_hom_app [EssentiallySmall.{v₂} C] (M : Bimod.{v₂} D C)
    (c : C) (d : Dᵒᵖ) :
    (tensorLeftYonedaIso M c).hom.hom.app d =
      eqToHom (tensorLeft_obj_obj_obj M ((yoneda C).obj c) d) ≫
        (tensorObjYonedaIso (M.sliceRight d.unop) c).hom :=
  -- The endpoint cast is definitionally the identity, since `tensorLeft` evaluates to the
  -- coend tensor of the right slice on the nose.
  (congrArg Iso.hom (tensorYonedaIso_app c (M.sliceRight d.unop))).trans (Category.id_comp _).symm

@[simp]
theorem tensorLeftYonedaIso_inv_hom_app [EssentiallySmall.{v₂} C] (M : Bimod.{v₂} D C)
    (c : C) (d : Dᵒᵖ) :
    (tensorLeftYonedaIso M c).inv.hom.app d =
      (tensorObjYonedaIso (M.sliceRight d.unop) c).inv ≫
        eqToHom (tensorLeft_obj_obj_obj M ((yoneda C).obj c) d).symm :=
  -- As above, the endpoint cast is definitionally the identity.
  (congrArg Iso.inv (tensorYonedaIso_app c (M.sliceRight d.unop))).trans (Category.comp_id _).symm

end TauCeti.ModCat.Bimod
