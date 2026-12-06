/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Basic

/-!
# Bifunctors of one-sided modules applied to bimodules

Let `T : ModCat Cᵒᵖ ⥤ ModCat C ⥤ AddCommGrpCat` be an additive bifunctor taking a right
`C`-module and a left `C`-module to an abelian group, such as the coend tensor product over `C`
or one of its left derived functors `Tor_n`. For a `(D, C)`-bimodule `M` and a
`(C, E)`-bimodule `N`, applying `T` slice by slice gives the `(D, E)`-bimodule
`TauCeti.ModCat.Bimod.lift T` with values

  `(T(M, N))(d, e) = T(M(d, -), N(-, e))`.

A morphism `a ⊗ b` of the tensor category of `D` and `Eᵒᵖ` acts through
`T(M(a, -), N(-, b))`. The construction is functorial in both bimodules and additive in each,
and a natural transformation `T ⟶ T'` induces one between the lifted bifunctors.

The same construction with a left `C`-module `F` as the second argument gives the left
`D`-module `TauCeti.ModCat.Bimod.liftLeft T M` with values `T(M(d, -), F)`.

The bimodule tensor product (`TauCeti.ModCat.Bimod.tensor`) and bimodule `Tor`
(`TauCeti.ModCat.Bimod.tor`) are both of this form, and so are their one-sided versions
`TauCeti.ModCat.Bimod.tensorLeft` and `TauCeti.ModCat.Bimod.torLeft`.

## Main definitions

* `TauCeti.ModCat.Bimod.lift T : Bimod D C ⥤ Bimod C E ⥤ Bimod D E`.
* `TauCeti.ModCat.Bimod.liftMap α : lift T ⟶ lift T'` for `α : T ⟶ T'`, and
  `TauCeti.ModCat.Bimod.liftIso`.
* `TauCeti.ModCat.Bimod.liftObjCompEvaluationIso` and
  `TauCeti.ModCat.Bimod.liftFlipObjCompEvaluationIso`: evaluation at `(d, e)` of the lifted
  functors in either variable.
* `TauCeti.ModCat.Bimod.liftLeft T M : ModCat C ⥤ ModCat D` and
  `TauCeti.ModCat.Bimod.liftLeftCompEvaluationIso`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161: §2, pp. 14–15 (the
  values of a functor of several variables pick up operators when operators are added to the
  arguments, as for the tensor product of bimodules) and §6, p. 28 (the tensor product of
  bimodules obtained by letting the tensor product over `C` pick up operators).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ u₃ v₁ v₂ v₃

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

section Lift

variable (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) [T.Additive]
  [∀ G, (T.obj G).Additive]

/-- A bimodule morphism induces a natural transformation between functors of left slices. -/
private def leftSlicesMap {N N' : Bimod.{w} C E} (n : N ⟶ N') :
    leftSlices N ⟶ leftSlices N' where
  app e := (LinearBimod.sliceLeftFunctor e.unop.unop).map n
  naturality e e' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    exact n.hom.naturality (LinearTensor.tmul (𝟙 c.unop) f.unop).op

/-- Apply `T` to a right `C`-module and each left slice of a bimodule. -/
private def liftLeftSlices (N : Bimod.{w} C E) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} Eᵒᵖ :=
  ObjectProperty.lift _ (T ⋙ (whiskeringLeft _ _ _).obj (leftSlices N))
    (fun G ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (leftSlices N ⋙ T.obj G).Additive))

private instance (N : Bimod.{w} C E) : (liftLeftSlices T N).Additive := by
  unfold liftLeftSlices
  infer_instance

/-- The transformation induced by a map of the second bimodule. -/
private def liftLeftSlicesMap {N N' : Bimod.{w} C E} (n : N ⟶ N') :
    liftLeftSlices T N ⟶ liftLeftSlices T N' where
  app G := ObjectProperty.homMk (whiskerRight (leftSlicesMap n) (T.obj G))
  naturality G G' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact ((T.map f).naturality ((leftSlicesMap n).app e)).symm

/-- Applying `T` to a right module and the left slices is functorial in the bimodule. -/
private def liftLeftSlicesFunctor : Bimod.{w} C E ⥤ ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} Eᵒᵖ where
  obj := liftLeftSlices T
  map := liftLeftSlicesMap T
  map_id N := by
    apply NatTrans.ext
    funext G
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact (T.obj G).map_id _
  map_comp n n' := by
    apply NatTrans.ext
    funext G
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact (T.obj G).map_comp ((leftSlicesMap n).app e) ((leftSlicesMap n').app e)

/-- The lifted bifunctor in curried form, functorial in the two bimodules. -/
private def curriedLift :
    Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ (Dᵒᵖ ⥤+ ModCat.{w} Eᵒᵖ) where
  obj M :=
    ObjectProperty.lift _
      (liftLeftSlicesFunctor T ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
      (fun N ↦ (additiveFunctor_iff _).2
        (inferInstanceAs (rightSlices M ⋙ liftLeftSlices T N).Additive))
  map {M M'} m :=
    { app N := ObjectProperty.homMk (whiskerRight
        ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom (liftLeftSlices T N))
      naturality N N' n := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext d
        exact ((liftLeftSlicesMap T n).naturality
          (((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom.app d)).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    apply ObjectProperty.hom_ext
    exact whiskerRight_id' (liftLeftSlices T N)
  map_comp m m' := by
    apply NatTrans.ext
    funext N
    apply ObjectProperty.hom_ext
    exact whiskerRight_comp ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom
      ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m').hom (liftLeftSlices T N)

/-- Apply a bifunctor of one-sided modules to a `(D, C)`-bimodule and a `(C, E)`-bimodule slice
by slice: at `(d, e)` it takes the right `C`-module at `d` and the left `C`-module at `e`. -/
def lift : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E :=
  curriedLift T ⋙ (whiskeringRight _ _ _).obj (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat)

/-- The value of the lifted bifunctor at `(d, e)` is `T` applied to the two slices. -/
@[simp]
theorem lift_eval (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (((lift T).obj M).obj N : Bimod.{w} D E).eval d e =
      (T.obj (M.sliceRight d)).obj (N.sliceLeft e) := by
  simp only [LinearBimod.eval, lift, Functor.comp_obj, whiskeringRight_obj_obj,
    LinearTensor.uncurryLeft_obj_obj]
  -- The object of the curried lift applies `T` to the two slices.
  rfl

/-- A morphism in the second bimodule variable acts through the map of left slices. -/
@[reassoc]
theorem lift_obj_map_hom_app (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (n : N ⟶ N')
    (d : D) (e : E) :
    (((lift T).obj M).map n).hom.app (op ⟨d, op e⟩) =
      eqToHom (lift_eval T M N d e) ≫
        (T.obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map n) ≫
        eqToHom (lift_eval T M N' d e).symm := by
  -- At this component the outer whiskering applies the uncurrying functor to the curried map.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).map
    (((curriedLift T).obj M).map n)).hom.app (op ⟨d, op e⟩) = _
  rw [LinearTensor.uncurryLeft_map_app]
  -- The curried map comes from `liftLeftSlicesMap`, and both evaluation casts are identities.
  rfl

/-- A morphism in the first bimodule variable acts through the map of right slices. -/
@[reassoc]
theorem lift_map_app_hom_app {M M' : Bimod.{w} D C} (m : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (e : E) :
    ((((lift T).map m).app N).hom.app (op ⟨d, op e⟩)) =
      eqToHom (lift_eval T M N d e) ≫
        (T.map ((LinearBimod.sliceRightFunctor d).map m)).app (N.sliceLeft e) ≫
        eqToHom (lift_eval T M' N d e).symm := by
  -- Evaluating the whiskered transformation at `N` gives a map of curried bimodules.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).map
    (((curriedLift T).map m).app N)).hom.app (op ⟨d, op e⟩) = _
  rw [LinearTensor.uncurryLeft_map_app]
  -- The curried map whiskers the right-slice map with `liftLeftSlices T N`; both evaluation
  -- casts are identities.
  rfl

/-- An elementary tensor `f ⊗ g` acts on the lifted bimodule through the map of left slices
induced by `g`, followed by the map of right slices induced by `f`. -/
theorem lift_obj_obj_map_tmul (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} (f : d ⟶ d') {e e' : E} (g : e ⟶ e') :
    (((lift T).obj M).obj N).obj.map (LinearTensor.tmul f g.op).op =
      eqToHom (lift_eval T M N d' e) ≫
        (T.obj (M.sliceRight d')).map ((leftSlices N).map g.op.op) ≫
        (T.map ((rightSlices M).map f.op)).app (N.sliceLeft e') ≫
          eqToHom (lift_eval T M N d e').symm := by
  -- Uncurrying computes the action of an elementary tensor in the outer category.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).obj
    (((curriedLift T).obj M).obj N)).obj.map (LinearTensor.tmul f g.op).op = _
  rw [LinearTensor.uncurryLeft_obj_map_tmul]
  -- The maps of the curried functor use `leftSlices` and the right-slice functor, with identity
  -- casts at the evaluated endpoints.
  rfl

instance (M : Bimod.{w} D C) :
    ((lift T).obj M : Bimod.{w} C E ⥤ Bimod.{w} D E).Additive where
  map_add {_ _ n n'} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext P
    rcases P with ⟨⟨d, ⟨e⟩⟩⟩
    -- Addition of bimodule maps is pointwise.
    change (((lift T).obj M).map (n + n')).hom.app (op ⟨d, op e⟩) =
      (((lift T).obj M).map n).hom.app (op ⟨d, op e⟩) +
        (((lift T).obj M).map n').hom.app (op ⟨d, op e⟩)
    simp only [lift_obj_map_hom_app, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]

instance (N : Bimod.{w} C E) : ((lift T (D := D)).flip.obj N).Additive where
  map_add {_ _ m m'} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext P
    rcases P with ⟨⟨d, ⟨e⟩⟩⟩
    -- The two summands are evaluated at the same outer pair.
    change ((((lift T).map (m + m')).app N).hom.app (op ⟨d, op e⟩)) =
      (((lift T).map m).app N).hom.app (op ⟨d, op e⟩) +
        (((lift T).map m').app N).hom.app (op ⟨d, op e⟩)
    simp only [lift_map_app_hom_app, Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add]

instance : (lift T (D := D) (C := C) (E := E)).Additive where
  map_add {_ _ m m'} := by
    apply NatTrans.ext
    funext N
    exact ((lift T (D := D)).flip.obj N).map_add (f := m) (g := m')

/-- Evaluating the lifted functor with fixed first bimodule at `(d, e)` is `T` applied to its
right slice at `d` and the varying left slice at `e`. -/
def liftObjCompEvaluationIso (M : Bimod.{w} D C) (d : D) (e : E) :
    ((lift T).obj M : Bimod.{w} C E ⥤ Bimod.{w} D E) ⋙
      (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op ⟨d, op e⟩) ≅
    LinearBimod.sliceLeftFunctor e ⋙ T.obj (M.sliceRight d) :=
  NatIso.ofComponents (fun N ↦ eqToIso (lift_eval T M N d e)) (by
    intro N N' n
    -- Evaluation of the whiskered functor extracts the component computed by
    -- `lift_obj_map_hom_app`.
    change (((lift T).obj M).map n).hom.app (op ⟨d, op e⟩) ≫ eqToHom (lift_eval T M N' d e) = _
    rw [lift_obj_map_hom_app]
    simp)

/-- Evaluating the lifted functor with fixed second bimodule at `(d, e)` is `T` applied to the
varying right slice at `d` and its left slice at `e`. -/
def liftFlipObjCompEvaluationIso (N : Bimod.{w} C E) (d : D) (e : E) :
    (lift T).flip.obj N ⋙ (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op ⟨d, op e⟩) ≅
      LinearBimod.sliceRightFunctor d ⋙ T.flip.obj (N.sliceLeft e) :=
  NatIso.ofComponents (fun M ↦ eqToIso (lift_eval T M N d e)) (by
    intro M M' m
    -- Evaluation of the flipped functor first takes the component at `N`.
    change (((lift T).map m).app N).hom.app (op ⟨d, op e⟩) ≫ eqToHom (lift_eval T M' N d e) = _
    rw [lift_map_app_hom_app]
    simp)

@[simp]
theorem liftObjCompEvaluationIso_hom_app (M : Bimod.{w} D C) (d : D) (e : E)
    (N : Bimod.{w} C E) :
    (liftObjCompEvaluationIso T M d e).hom.app N = eqToHom (lift_eval T M N d e) :=
  (rfl)

@[simp]
theorem liftObjCompEvaluationIso_inv_app (M : Bimod.{w} D C) (d : D) (e : E)
    (N : Bimod.{w} C E) :
    (liftObjCompEvaluationIso T M d e).inv.app N = eqToHom (lift_eval T M N d e).symm :=
  (rfl)

@[simp]
theorem liftFlipObjCompEvaluationIso_hom_app (N : Bimod.{w} C E) (d : D) (e : E)
    (M : Bimod.{w} D C) :
    (liftFlipObjCompEvaluationIso T N d e).hom.app M = eqToHom (lift_eval T M N d e) :=
  (rfl)

@[simp]
theorem liftFlipObjCompEvaluationIso_inv_app (N : Bimod.{w} C E) (d : D) (e : E)
    (M : Bimod.{w} D C) :
    (liftFlipObjCompEvaluationIso T N d e).inv.app M = eqToHom (lift_eval T M N d e).symm :=
  (rfl)

/-- If `T` preserves colimits in its second variable, so does the lifted functor. -/
instance [∀ G, PreservesColimitsOfSize.{w, w} (T.obj G)] (M : Bimod.{w} D C) :
    PreservesColimitsOfSize.{w, w} ((lift T).obj M : Bimod.{w} C E ⥤ Bimod.{w} D E) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun ⟨d, ⟨e⟩⟩ ↦
    preservesColimits_of_natIso (liftObjCompEvaluationIso T M d e).symm

/-- If `T` preserves colimits in its first variable, so does the lifted functor. -/
instance [∀ F, PreservesColimitsOfSize.{w, w} (T.flip.obj F)] (N : Bimod.{w} C E) :
    PreservesColimitsOfSize.{w, w} ((lift T (D := D)).flip.obj N) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun ⟨d, ⟨e⟩⟩ ↦
    preservesColimits_of_natIso (liftFlipObjCompEvaluationIso T N d e).symm

end Lift

section LiftLeft

variable (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) [T.Additive]

/-- Apply a bifunctor of one-sided modules to the right slices of a `(D, C)`-bimodule `M` and a
left `C`-module `F`, giving the left `D`-module `d ↦ T(M(d, -), F)`. -/
-- Expose the construction so that each value is `T` applied to a right slice.
@[expose]
def liftLeft (M : Bimod.{w} D C) : ModCat.{w} C ⥤ ModCat.{w} D :=
  ObjectProperty.lift _ (T.flip ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
    (fun F ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (rightSlices M ⋙ T.flip.obj F).Additive))

@[simp]
theorem liftLeft_obj_obj_obj (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : Dᵒᵖ) :
    ((liftLeft T M).obj F).obj.obj d = (T.obj (M.sliceRight d.unop)).obj F := (rfl)

@[simp]
theorem liftLeft_obj_obj_map (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : Dᵒᵖ}
    (f : d ⟶ d') :
    ((liftLeft T M).obj F).obj.map f = (T.map ((rightSlices M).map f)).app F :=
  (rfl)

@[simp]
theorem liftLeft_map_hom_app (M : Bimod.{w} D C) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (d : Dᵒᵖ) :
    ((liftLeft T M).map f).hom.app d = (T.obj (M.sliceRight d.unop)).map f :=
  (rfl)

instance [∀ G, (T.obj G).Additive] (M : Bimod.{w} D C) : (liftLeft T M).Additive where
  map_add {_ _ f g} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    exact (T.obj (M.sliceRight d.unop)).map_add

/-- Evaluating `liftLeft T M` at `d` is `T` applied to the right slice of `M` at `d`. -/
def liftLeftCompEvaluationIso (M : Bimod.{w} D C) (d : D) :
    liftLeft T M ⋙ (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op d) ≅
      T.obj (M.sliceRight d) :=
  Iso.refl _

@[simp]
theorem liftLeftCompEvaluationIso_hom_app (M : Bimod.{w} D C) (d : D) (F : ModCat.{w} C) :
    (liftLeftCompEvaluationIso T M d).hom.app F = eqToHom (liftLeft_obj_obj_obj T M F (op d)) :=
  (rfl)

@[simp]
theorem liftLeftCompEvaluationIso_inv_app (M : Bimod.{w} D C) (d : D) (F : ModCat.{w} C) :
    (liftLeftCompEvaluationIso T M d).inv.app F =
      eqToHom (liftLeft_obj_obj_obj T M F (op d)).symm :=
  (rfl)

/-- Under `liftLeftCompEvaluationIso`, a morphism `a` of `Dᵒᵖ` acts on `liftLeft T M` through `T`
applied to the map of right slices induced by `a`. -/
theorem liftLeftCompEvaluationIso_hom_naturality (M : Bimod.{w} D C) {d d' : Dᵒᵖ} (a : d ⟶ d') :
    whiskerLeft (liftLeft T M) (whiskerLeft (additiveFunctor _ _).ι ((evaluation _ _).map a)) ≫
        (liftLeftCompEvaluationIso T M d'.unop).hom =
      (liftLeftCompEvaluationIso T M d.unop).hom ≫ T.map ((rightSlices M).map a) :=
  -- Both sides are the action of `a` on `liftLeft T M`, which is `T` applied to the right slice
  -- map by definition; the evaluation isomorphisms are identities.
  NatTrans.ext (funext fun _ ↦ (rfl))

/-- If `T` preserves colimits in its second variable, so does `liftLeft T M`. -/
instance [∀ G, PreservesColimitsOfSize.{w, w} (T.obj G)] (M : Bimod.{w} D C) :
    PreservesColimitsOfSize.{w, w} (liftLeft T M) :=
  ModCat.preservesColimitsOfSize_of_evaluation _ fun d ↦
    preservesColimits_of_natIso (liftLeftCompEvaluationIso T M d).symm

end LiftLeft

section LiftMap

variable {T T' T'' : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}}
  [T.Additive] [∀ G, (T.obj G).Additive] [T'.Additive] [∀ G, (T'.obj G).Additive]
  [T''.Additive] [∀ G, (T''.obj G).Additive]

/-- A natural transformation of bifunctors, applied to the left slices of a bimodule. -/
private def liftLeftSlicesNatTrans (α : T ⟶ T') (N : Bimod.{w} C E) :
    liftLeftSlices T N ⟶ liftLeftSlices T' N where
  app G := ObjectProperty.homMk (whiskerLeft (leftSlices N) (α.app G))
  naturality G G' f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    exact NatTrans.congr_app (α.naturality f) _

/-- A natural transformation of bifunctors induces one between the curried lifts. -/
private def curriedLiftMap (α : T ⟶ T') :
    (curriedLift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ⟶ curriedLift T' where
  app M :=
    { app N := ObjectProperty.homMk (whiskerLeft (rightSlices M) (liftLeftSlicesNatTrans α N))
      naturality N N' n := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext d
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext e
        exact (α.app ((rightSlices M).obj d)).naturality ((leftSlicesMap n).app e) }
  naturality M M' m := by
    apply NatTrans.ext
    funext N
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext e
    dsimp [curriedLift, liftLeftSlicesNatTrans]
    exact NatTrans.congr_app
      (α.naturality (((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).map m).hom.app d)) _

/-- A natural transformation `T ⟶ T'` induces a natural transformation between the lifted
bifunctors, acting at `(d, e)` by its component at the two slices. -/
def liftMap (α : T ⟶ T') : (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ⟶ lift T' :=
  whiskerRight (curriedLiftMap α)
    ((whiskeringRight _ _ _).obj (LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat))

@[simp]
theorem liftMap_app_app_hom_app (α : T ⟶ T') (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    (d : D) (e : E) :
    (((liftMap α).app M).app N).hom.app (op ⟨d, op e⟩) =
      eqToHom (lift_eval T M N d e) ≫ (α.app (M.sliceRight d)).app (N.sliceLeft e) ≫
        eqToHom (lift_eval T' M N d e).symm := by
  -- The component is the uncurrying functor applied to the curried component.
  change ((LinearTensor.uncurryLeft D Eᵒᵖ AddCommGrpCat).map
    (((curriedLiftMap α).app M).app N)).hom.app (op ⟨d, op e⟩) = _
  rw [LinearTensor.uncurryLeft_map_app]
  -- The curried component whiskers `α` with both slice functors; the casts are identities.
  rfl

@[simp]
theorem liftMap_id : liftMap (𝟙 T) = 𝟙 (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) := by
  apply NatTrans.ext
  funext M
  apply NatTrans.ext
  funext N
  exact hom_ext fun d e ↦ by simp

@[simp, reassoc]
theorem liftMap_comp (α : T ⟶ T') (β : T' ⟶ T'') :
    liftMap (α ≫ β) =
      (liftMap α ≫ liftMap β : (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ⟶ _) := by
  apply NatTrans.ext
  funext M
  apply NatTrans.ext
  funext N
  exact hom_ext fun d e ↦ by simp

/-- A natural isomorphism `T ≅ T'` induces an isomorphism between the lifted bifunctors. -/
def liftIso (α : T ≅ T') : (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ≅ lift T' where
  hom := liftMap α.hom
  inv := liftMap α.inv
  hom_inv_id := by rw [← liftMap_comp, α.hom_inv_id, liftMap_id]
  inv_hom_id := by rw [← liftMap_comp, α.inv_hom_id, liftMap_id]

@[simp]
theorem liftIso_hom (α : T ≅ T') :
    (liftIso α : (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ≅ _).hom = liftMap α.hom :=
  (rfl)

@[simp]
theorem liftIso_inv (α : T ≅ T') :
    (liftIso α : (lift T : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ _) ≅ _).inv = liftMap α.inv :=
  (rfl)

end LiftMap

end TauCeti.ModCat.Bimod
