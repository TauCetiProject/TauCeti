/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

/-!
# Tensor products of bimodules over preadditive categories

For a `(D, C)`-bimodule `M` and a `(C, E)`-bimodule `N`, the value of their tensor product at
`(d, e)` is the coend tensor of the slices `M(d, -)` and `N(-, e)` over `C`. The resulting
bimodule is contravariant in `d` and covariant in `e`. When the second factor is a left
`C`-module, `tensorLeft M` gives a left `D`-module by the same construction.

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

open LinearBimod (sliceLeft sliceRight)

private abbrev slices {A B L : Type*} [Category* A] [Category* B] [Category* L]
    [Preadditive B] [Preadditive L] (K : A ⥤ B ⥤ L)
    [∀ a, (K.obj a).Additive] (M : ModCat.{w} L) : Aᵒᵖ ⥤ ModCat.{w} B :=
  ObjectProperty.lift _
    (K.op ⋙ Functor.opHom B L ⋙ (Functor.whiskeringRight _ _ _).obj M.obj)
    fun a ↦ (additiveFunctor_iff ((K.obj a.unop).op ⋙ M.obj)).2 inferInstance

private abbrev slicesMap {A B L : Type*} [Category* A] [Category* B] [Category* L]
    [Preadditive B] [Preadditive L] (K : A ⥤ B ⥤ L) [∀ a, (K.obj a).Additive]
    {M M' : ModCat.{w} L} (α : M ⟶ M') : slices K M ⟶ slices K M' where
  app a := ObjectProperty.homMk (whiskerLeft (K.obj a.unop).op α.hom)
  naturality _ _ f := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun b ↦
    α.hom.naturality ((K.map f.unop).app b.unop).op

private instance slices_additive {A B L : Type*} [Category* A] [Category* B] [Category* L]
    [Preadditive A] [Preadditive B] [Preadditive L] (K : A ⥤ B ⥤ L) [K.Additive]
    [∀ a, (K.obj a).Additive] (M : ModCat.{w} L) : (slices K M).Additive where
  map_add {a a'} f g := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun b ↦ by
    rw [← AdditiveFunctor.forget_map _ _ ((slices K M).map f + (slices K M).map g),
      (AdditiveFunctor.forget Bᵒᵖ AddCommGrpCat.{w}).map_add,
      AdditiveFunctor.forget_map, AdditiveFunctor.forget_map, NatTrans.app_add]
    dsimp [slices]
    simp

private abbrev rightSlices (M : Bimod.{w} D C) : Dᵒᵖ ⥤ ModCat.{w} Cᵒᵖ :=
  slices (LinearTensor.bifunctor ℤ D Cᵒᵖ) M

private instance (e : Eᵒᵖ) : ((LinearTensor.bifunctor ℤ C Eᵒᵖ).flip.obj e).Additive :=
  inferInstanceAs (((LinearTensor.bifunctor ℤ C Eᵒᵖ) ⋙ (evaluation _ _).obj e).Additive)

private instance : (LinearTensor.bifunctor ℤ C Eᵒᵖ).flip.Additive where
  map_add {_ _} f g := NatTrans.ext <| funext fun c ↦
    ((LinearTensor.bifunctor ℤ C Eᵒᵖ).obj c).map_add (f := f) (g := g)

private abbrev leftSlices (N : Bimod.{w} C E) : E ⥤ ModCat.{w} C :=
  opOp E ⋙ slices (LinearTensor.bifunctor ℤ C Eᵒᵖ).flip N

private abbrev rightSlicesMap {M M' : Bimod.{w} D C} (α : M ⟶ M') :
    rightSlices M ⟶ rightSlices M' :=
  slicesMap (LinearTensor.bifunctor ℤ D Cᵒᵖ) α

private abbrev leftSlicesMap {N N' : Bimod.{w} C E} (β : N ⟶ N') :
    leftSlices N ⟶ leftSlices N' :=
  whiskerLeft (opOp E) (slicesMap (LinearTensor.bifunctor ℤ C Eᵒᵖ).flip β)

private theorem rightSlices_map_hom_app (M : Bimod.{w} D C) {d d' : D} (f : d ⟶ d') (X : C) :
    ((rightSlices M).map f.op).hom.app (op (op X)) = (M.sliceLeft X).obj.map f.op :=
  (rfl)

private theorem leftSlices_map_hom_app (N : Bimod.{w} C E) {e e' : E} (g : e ⟶ e') (X : C) :
    ((leftSlices N).map g).hom.app (op X) = (N.sliceRight X).obj.map g.op.op :=
  (rfl)

section Lift

variable (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w})

private abbrev liftDiagram (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    Dᵒᵖ ⥤ E ⥤ AddCommGrpCat.{w} :=
  rightSlices M ⋙ T ⋙ (Functor.whiskeringLeft _ _ _).obj (leftSlices N)

private abbrev liftDiagramMap {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') : liftDiagram T M N ⟶ liftDiagram T M' N' :=
  whiskerRight (rightSlicesMap α)
    (T ⋙ (Functor.whiskeringLeft _ _ _).obj (leftSlices N)) ≫
    whiskerLeft (rightSlices M' ⋙ T)
      ((Functor.whiskeringLeft _ _ _).map (leftSlicesMap β))

private abbrev liftOppositeDiagram (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    D ⥤ Eᵒᵖ ⥤ AddCommGrpCat.{w}ᵒᵖ :=
  (liftDiagram T M N).rightOp ⋙ (Functor.opUnopEquiv E AddCommGrpCat.{w}).functor

variable [T.Additive] [∀ G, (T.obj G).Additive]

private instance (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    (liftOppositeDiagram T M N).Additive := by
  let : (Functor.opUnopEquiv E AddCommGrpCat.{w}).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

private instance (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) :
    ((liftOppositeDiagram T M N).obj d).Additive := by
  let : (opOp E).Additive := ⟨rfl⟩
  exact inferInstanceAs (((leftSlices N ⋙ T.obj (M.sliceRight d)).op).Additive)

private def liftBimodule (M : Bimod.{w} D C) (N : Bimod.{w} C E) : Bimod.{w} D E :=
  let K := (LinearTensor.lift ℤ (liftOppositeDiagram T M N)).leftOp
  ⟨K, (additiveFunctor_iff K).2 inferInstance⟩

private def liftMap {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') : liftBimodule T M N ⟶ liftBimodule T M' N' :=
  let K := liftOppositeDiagram T M' N'
  let L := liftOppositeDiagram T M N
  let η : K ⟶ L := whiskerRight (liftDiagramMap T α β).rightOp
    (Functor.opUnopEquiv E AddCommGrpCat.{w}).functor
  ObjectProperty.homMk <| NatTrans.leftOp <|
    { app := fun p ↦ (η.app p.fst).app p.snd
      naturality := fun p q t ↦ LinearTensor.naturality_of_tmul
        (G := LinearTensor.lift ℤ K) (G' := LinearTensor.lift ℤ L)
        (fun p ↦ (η.app p.fst).app p.snd)
        (fun {d d'} f e ↦ by
          rw [LinearTensor.lift_map_tmul, LinearTensor.lift_map_tmul]
          -- Use the component objects of the curried functors to simplify their identity maps.
          change ((K.map f).app e ≫ (K.obj d').map (𝟙 e)) ≫ (η.app d').app e =
            (η.app d).app e ≫ (L.map f).app e ≫ (L.obj d').map (𝟙 e)
          simpa only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.comp_app] using
            NatTrans.congr_app (η.naturality f) e)
        (fun d {e e'} g ↦ by
          rw [LinearTensor.lift_map_tmul, LinearTensor.lift_map_tmul]
          -- Use the component objects of the curried functors to simplify their identity maps.
          change ((K.map (𝟙 d)).app e ≫ (K.obj d).map g) ≫ (η.app d).app e' =
            (η.app d).app e ≫ (L.map (𝟙 d)).app e ≫ (L.obj d).map g
          simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
            (η.app d).naturality g) t }

private theorem liftMap_hom_app {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : D) (e : E) :
    (liftMap T α β).hom.app (op ⟨d, op e⟩) =
      (T.map ((LinearBimod.sliceRightFunctor d).map α)).app (N.sliceLeft e) ≫
        (T.obj (M'.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map β) := by
  rfl

private theorem liftMap_ext {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    {f g : liftBimodule T M N ⟶ liftBimodule T M' N'}
    (h : ∀ (d : D) (e : Eᵒᵖ), f.hom.app (op ⟨d, e⟩) = g.hom.app (op ⟨d, e⟩)) :
    f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun ⟨⟨d, e⟩⟩ ↦ h d e

private theorem liftMap_id (M : Bimod.{w} D C) (N : Bimod.{w} C E) :
    liftMap T (𝟙 M) (𝟙 N) = 𝟙 (liftBimodule T M N) := by
  apply liftMap_ext T
  intro d e
  have h : (T.map ((LinearBimod.sliceRightFunctor d).map (𝟙 M))).app (N.sliceLeft e.unop) ≫
      (T.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e.unop).map (𝟙 N)) =
      𝟙 ((T.obj (M.sliceRight d)).obj (N.sliceLeft e.unop)) := by simp
  exact (liftMap_hom_app T (𝟙 M) (𝟙 N) d e.unop).trans h

private theorem liftMap_comp {M M' M'' : Bimod.{w} D C} {N N' N'' : Bimod.{w} C E}
    (α : M ⟶ M') (α' : M' ⟶ M'') (β : N ⟶ N') (β' : N' ⟶ N'') :
    liftMap T (α ≫ α') (β ≫ β') = liftMap T α β ≫ liftMap T α' β' := by
  apply liftMap_ext T
  intro d e
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  let a := (LinearBimod.sliceRightFunctor d).map α
  let a' := (LinearBimod.sliceRightFunctor d).map α'
  let b := (LinearBimod.sliceLeftFunctor e.unop).map β
  let b' := (LinearBimod.sliceLeftFunctor e.unop).map β'
  have h :
      (T.map ((LinearBimod.sliceRightFunctor d).map (α ≫ α'))).app (N.sliceLeft e.unop) ≫
        (T.obj (M''.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e.unop).map (β ≫ β')) =
      ((T.map a).app (N.sliceLeft e.unop) ≫ (T.obj (M'.sliceRight d)).map b) ≫
        (T.map a').app (N'.sliceLeft e.unop) ≫ (T.obj (M''.sliceRight d)).map b' := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, a, a', b, b']
    rw [← NatTrans.naturality_assoc]
  exact (liftMap_hom_app T (α ≫ α') (β ≫ β') d e.unop).trans
    (h.trans (congrArg₂ (· ≫ ·) (liftMap_hom_app T α β d e.unop).symm
      (liftMap_hom_app T α' β' d e.unop).symm))

private theorem liftMap_add_right (M : Bimod.{w} D C) {N N' : Bimod.{w} C E}
    (β β' : N ⟶ N') : liftMap T (𝟙 M) (β + β') = liftMap T (𝟙 M) β + liftMap T (𝟙 M) β' := by
  apply liftMap_ext T
  intro d e
  have h := congrArg (fun η ↦ η.app (op ⟨d, e⟩))
    ((AdditiveFunctor.forget _ _).map_add
      (f := liftMap T (𝟙 M) β) (g := liftMap T (𝟙 M) β'))
  simp only [AdditiveFunctor.forget_map, NatTrans.app_add] at h
  rw [h]
  simp only [liftMap_hom_app T _ _ d e.unop]
  have hβ : (T.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e.unop).map (β + β')) =
      (T.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e.unop).map β) +
      (T.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e.unop).map β') := by
    rw [Functor.map_add, Functor.map_add]
  exact (congrArg (_ ≫ ·) hβ).trans (Preadditive.comp_add _ _ _ _ _ _)

private theorem liftMap_add_left (N : Bimod.{w} C E) {M M' : Bimod.{w} D C}
    (α α' : M ⟶ M') : liftMap T (α + α') (𝟙 N) = liftMap T α (𝟙 N) + liftMap T α' (𝟙 N) := by
  apply liftMap_ext T
  intro d e
  have h := congrArg (fun η ↦ η.app (op ⟨d, e⟩))
    ((AdditiveFunctor.forget _ _).map_add
      (f := liftMap T α (𝟙 N)) (g := liftMap T α' (𝟙 N)))
  simp only [AdditiveFunctor.forget_map, NatTrans.app_add] at h
  rw [h]
  simp only [liftMap_hom_app T _ _ d e.unop]
  have hα : (T.map ((LinearBimod.sliceRightFunctor d).map (α + α'))).app (N.sliceLeft e.unop) =
      (T.map ((LinearBimod.sliceRightFunctor d).map α)).app (N.sliceLeft e.unop) +
      (T.map ((LinearBimod.sliceRightFunctor d).map α')).app (N.sliceLeft e.unop) := by
    rw [Functor.map_add, Functor.map_add, NatTrans.app_add]
  exact (congrArg (· ≫ _) hα).trans (Preadditive.add_comp _ _ _ _ _ _)

/-- Apply a biadditive module bifunctor to the right and left slices of two bimodules. -/
def lift : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E where
  obj M :=
    { obj := liftBimodule T M
      map := liftMap T (𝟙 M)
      map_id := liftMap_id T M
      map_comp := fun β β' ↦ by
        simpa only [Category.id_comp] using liftMap_comp T (𝟙 M) (𝟙 M) β β' }
  map α :=
    { app := fun N ↦ liftMap T α (𝟙 N)
      naturality := fun N N' β ↦ by
        rw [← liftMap_comp, ← liftMap_comp]
        simp only [Category.id_comp, Category.comp_id] }
  map_id := fun M ↦ NatTrans.ext <| funext fun N ↦ liftMap_id T M N
  map_comp := fun α α' ↦ NatTrans.ext <| funext fun N ↦ by
    simpa only [Category.id_comp, NatTrans.comp_app] using liftMap_comp T α α' (𝟙 N) (𝟙 N)

instance (M : Bimod.{w} D C) : ((lift (E := E) T).obj M).Additive where
  map_add := liftMap_add_right T M _ _

instance (N : Bimod.{w} C E) : ((lift (D := D) T).flip.obj N).Additive where
  map_add := liftMap_add_left T N _ _

instance : (lift (D := D) (E := E) T).Additive where
  map_add := NatTrans.ext <| funext fun N ↦ ((lift T).flip.obj N).map_add

/-- Evaluating the lifted bimodule at `(d, e)` applies the original bifunctor to the two slices. -/
def liftObjEvalIso (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (((lift T).obj M).obj N).eval d e ≅ (T.obj (M.sliceRight d)).obj (N.sliceLeft e) :=
  Iso.refl _

/-- The evaluation comparison intertwines maps of the bimodules with maps of their slices. -/
theorem liftObjEvalIso_hom_naturality {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : D) (e : E) :
    (((lift T).map α).app N).hom.app (op ⟨d, op e⟩) ≫
      (((lift T).obj M').map β).hom.app (op ⟨d, op e⟩) ≫ (liftObjEvalIso T M' N' d e).hom =
    (liftObjEvalIso T M N d e).hom ≫
      (T.map ((LinearBimod.sliceRightFunctor d).map α)).app (N.sliceLeft e) ≫
        (T.obj (M'.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map β) := by
  have h := liftMap_comp T α (𝟙 M') (𝟙 N) β
  rw [Category.comp_id, Category.id_comp] at h
  have h₁ : (liftMap T α (𝟙 N)).hom.app (op ⟨d, op e⟩) ≫
      (liftMap T (𝟙 M') β).hom.app (op ⟨d, op e⟩) ≫ 𝟙 ((liftBimodule T M' N').eval d e) =
      (liftMap T α β).hom.app (op ⟨d, op e⟩) := by
    rw [Category.comp_id, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, ← h]
  have h₂ := Category.id_comp
    ((T.map ((LinearBimod.sliceRightFunctor d).map α)).app (N.sliceLeft e) ≫
      (T.obj (M'.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map β))
  exact h₁.trans ((liftMap_hom_app T α β d e).trans h₂.symm)

end Lift

variable [EssentiallySmall.{w} C]

/-- Tensoring bimodules over `C`, with the right `C`-action in the first argument. -/
def tensor : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E :=
  lift ModCat.tensor

instance (M : Bimod.{w} D C) : ((tensor (E := E)).obj M).Additive :=
  inferInstanceAs (((lift (E := E) ModCat.tensor).obj M).Additive)

instance (N : Bimod.{w} C E) : ((tensor (D := D)).flip.obj N).Additive :=
  inferInstanceAs (((lift (D := D) ModCat.tensor).flip.obj N).Additive)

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
theorem tensorObj_hom_ext {A : AddCommGrpCat.{w}} {p q : (tensorObj M N).eval d e ⟶ A}
    (h : ∀ (X : C) (x : M.eval d X) (y : N.eval X e), p (tmul X x y) = q (tmul X x y)) :
    p = q := by
  apply (cancel_epi (tensorObjEvalIso M N d e).inv).mp
  apply ModCat.tensorObj_hom_ext
  exact fun X x y ↦ h X x y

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

end BimodulePureTensors

/-- The outer morphisms act on their respective entries of a pure tensor. -/
@[simp]
theorem tensorObj_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} {e e' : E} (f : d ⟶ d') (g : e ⟶ e')
    (X : C) (x : M.eval d' X) (y : N.eval X e) :
    (tensorObj M N).obj.map (LinearTensor.tmul f g.op).op (tmul X x y) =
      tmul X (M.obj.map (LinearTensor.tmul f (𝟙 (op X))).op x)
        (N.obj.map (LinearTensor.tmul (𝟙 X) g.op).op y) := by
  -- Expand the separate actions using the tensor lift before evaluating on the pure tensor.
  have h : (tensorObj M N).obj.map (LinearTensor.tmul f g.op).op =
      ((liftDiagram ModCat.tensor M N).obj (op d')).map g ≫
        ((liftDiagram ModCat.tensor M N).map f.op).app e' := by
    apply Quiver.Hom.op_inj
    exact LinearTensor.lift_map_tmul (liftOppositeDiagram ModCat.tensor M N) f g.op
  let β := (leftSlices N).map g
  let α := (rightSlices M).map f.op
  have h' : (tensorObj M N).obj.map (LinearTensor.tmul f g.op).op =
      (ModCat.tensor.obj (M.sliceRight d')).map β ≫ (ModCat.tensor.map α).app (N.sliceLeft e') := h
  have hy := ModCat.tensor_obj_map_tmul (M.sliceRight d') β X x y
  have hx := ModCat.tensor_map_app_tmul α (N.sliceLeft e') X x (β.hom.app (op X) y)
  simp only [α, β, rightSlices_map_hom_app, leftSlices_map_hom_app, LinearBimod.sliceLeft_obj_map,
    LinearBimod.sliceRight_obj_map, Quiver.Hom.unop_op] at hx hy
  dsimp only [tmul, tensorObjEvalIso, liftObjEvalIso, Iso.refl_inv]
  rw [h']
  exact (congrArg ((ModCat.tensor.map α).app (N.sliceLeft e')) hy).trans hx

private theorem tensorMap_tmul {M M' : Bimod.{w} D C} {N N' : Bimod.{w} C E}
    (α : M ⟶ M') (β : N ⟶ N') (d : D) (e : E)
    (X : C) (x : M.eval d X) (y : N.eval X e) :
    (liftMap ModCat.tensor α β).hom.app (op ⟨d, op e⟩) (tmul X x y) =
      tmul X (α.hom.app (op ⟨d, op X⟩) x) (β.hom.app (op ⟨X, op e⟩) y) := by
  let a := (LinearBimod.sliceRightFunctor d).map α
  let b := (LinearBimod.sliceLeftFunctor e).map β
  have hx := ModCat.tensor_map_app_tmul a (N.sliceLeft e) X x y
  have hy := ModCat.tensor_obj_map_tmul (M'.sliceRight d) b X (a.hom.app (op (op X)) x) y
  simp only [a, b, LinearBimod.sliceRightFunctor_map_hom_app,
    LinearBimod.sliceLeftFunctor_map_hom_app, Opposite.unop_op] at hx hy
  dsimp only [tmul, tensorObjEvalIso, liftObjEvalIso, Iso.refl_inv]
  rw [liftMap_hom_app]
  exact (congrArg ((ModCat.tensor.obj (M'.sliceRight d)).map b) hx).trans hy

/-- A map of the first bimodule acts on the first entry of a pure tensor. -/
@[simp]
theorem tensor_map_app_tmul {M M' : Bimod.{w} D C} (α : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (e : E) (X : C) (x : M.eval d X) (y : N.eval X e) :
    ((tensor.map α).app N).hom.app (op ⟨d, op e⟩) (tmul X x y) =
      tmul X (α.hom.app (op ⟨d, op X⟩) x) y :=
  tensorMap_tmul α (𝟙 N) d e X x y

/-- A map of the second bimodule acts on the second entry of a pure tensor. -/
@[simp]
theorem tensor_obj_map_tmul (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (β : N ⟶ N')
    (d : D) (e : E) (X : C) (x : M.eval d X) (y : N.eval X e) :
    ((tensor.obj M).map β).hom.app (op ⟨d, op e⟩) (tmul X x y) =
      tmul X x (β.hom.app (op ⟨X, op e⟩) y) :=
  tensorMap_tmul (𝟙 M) β d e X x y

/-- Tensor a `(D, C)`-bimodule with a left `C`-module, retaining the left `D`-action. -/
def tensorLeft (M : Bimod.{w} D C) : ModCat.{w} C ⥤ ModCat.{w} D :=
  ObjectProperty.lift _
    (ModCat.tensor.flip ⋙ (Functor.whiskeringLeft _ _ _).obj (rightSlices M))
    fun F ↦ (additiveFunctor_iff (rightSlices M ⋙ ModCat.tensor.flip.obj F)).2 inferInstance

instance (M : Bimod.{w} D C) : (tensorLeft M).Additive := by
  let : (ModCat.tensor (C := C)).flip.Additive :=
    ⟨NatTrans.ext <| funext fun G ↦ (ModCat.tensor.obj G).map_add⟩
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
theorem tensorLeft_hom_ext {M : Bimod.{w} D C} {F : ModCat.{w} C} {d : D}
    {A : AddCommGrpCat.{w}} {p q : ((tensorLeft M).obj F).obj.obj (op d) ⟶ A}
    (h : ∀ (X : C) (x : M.eval d X) (y : F.obj.obj (op X)),
      p (tensorLeftTmul M F d X x y) = q (tensorLeftTmul M F d X x y)) : p = q := by
  apply (cancel_epi ((tensorLeftCompEvaluationIso M d).app F).inv).mp
  apply ModCat.tensorObj_hom_ext
  exact fun X x y ↦ h X x y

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

/-- A morphism of `D` acts on the first entry of a pure tensor in the left tensor. -/
@[simp]
theorem tensorLeft_obj_map_tmul (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : D}
    (f : d ⟶ d') (X : C) (x : M.eval d' X) (y : F.obj.obj (op X)) :
    ((tensorLeft M).obj F).obj.map f.op (tensorLeftTmul M F d' X x y) =
      tensorLeftTmul M F d X (M.obj.map (LinearTensor.tmul f (𝟙 (op X))).op x) y := by
  have h := ModCat.tensor_map_app_tmul ((rightSlices M).map f.op) F X x y
  rw [rightSlices_map_hom_app, LinearBimod.sliceLeft_obj_map, Quiver.Hom.unop_op] at h
  dsimp only [tensorLeftTmul, tensorLeftCompEvaluationIso, NatIso.ofComponents_inv_app,
    Iso.refl_inv]
  exact h

end TauCeti.ModCat.Bimod
