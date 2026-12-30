/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Basic

/-!
# The product action of `C` and of the module endofunctors

Let `M` be a left module category over a monoidal category `C`, and let
`D = ModuleFunctor R C M M` be the monoidal category of module endofunctors of `M`, with tensor
product `F ⊗ G = G ⋙ F`. The product `C × D` acts on the left on `M` by
`(c, F) ⊙ₗ m = c ⊙ₗ F m`. The associator `(c ⊗ c', F ⊗ G) ⊙ₗ m ≅ (c, F) ⊙ₗ (c', G) ⊙ₗ m` is the
action associator of `C` followed by `c ⊙ₗ -` applied to the lineator
`c' ⊙ₗ F (G m) ≅ F (c' ⊙ₗ G m)` of `F`, and the unitor is the action unitor of `C`. No braiding
is needed: module endofunctors commute with the action of `C` through their lineators.

## Main definitions

* `TauCeti.ModuleFunctor.productAction`: the left action of `C × ModuleFunctor R C M M` on `M`.
* `TauCeti.ModuleFunctor.productAction_productActionCommute_hom_app`: the exchange of the
  separated actions of `c` and `F` (`productActionCommute`) is the oplax lineator of `F`,
  conjugated by action unitors; `productActionCommute_tensorC` and `productActionCommute_tensorD` in
  `TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Coherence` therefore apply to
  lineators of module endofunctors.
* `TauCeti.ModuleFunctor.actionLeftUnitProdIso F`: the action of `(𝟙_ C, F)` is `F`, naturally in
  equivariant transformations.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Proposition 7.11.1 and §7.12 (Definition 7.12.2 and Example 7.12.3).
  Their lineator `F(X ⊗ m) → X ⊗ F(m)` corresponds to `δₗ`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]

namespace ModuleFunctor

/-- Bifunctoriality of the product action, in unbundled form. -/
private theorem productAction_actionHom_comp {c c' c'' : C} {F F' F'' : ModuleFunctor R C M M}
    {d d' d'' : M} (f₁ : c ⟶ c')
    (f₂ : c' ⟶ c'') (τ₁ : F ⟶ F') (τ₂ : F' ⟶ F'') (g₁ : d ⟶ d') (g₂ : d' ⟶ d'') :
    ((f₁ ≫ f₂) ⊵ₗ F.toFunctor.obj d ≫ c'' ⊴ₗ (τ₁ ≫ τ₂).val.app d) ≫
      c'' ⊴ₗ F''.toFunctor.map (g₁ ≫ g₂) =
    ((f₁ ⊵ₗ F.toFunctor.obj d ≫ c' ⊴ₗ τ₁.val.app d) ≫ c' ⊴ₗ F'.toFunctor.map g₁) ≫
      (f₂ ⊵ₗ F'.toFunctor.obj d' ≫ c'' ⊴ₗ τ₂.val.app d') ≫ c'' ⊴ₗ F''.toFunctor.map g₂ := by
  simp only [comp_actionHomLeft, comp_val, NatTrans.comp_app, actionHomRight_comp, Category.assoc,
    Functor.map_comp, action_exchange_assoc, actionHomRight_naturality_assoc]

-- associativity naturality
/-- Naturality of the product action associator, in unbundled form. -/
private theorem productAction_actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ : C}
    {F₁ F₂ F₃ F₄ : ModuleFunctor R C M M} {d₁ d₂ : M}
    (f : c₁ ⟶ c₂) (τ : F₁ ⟶ F₂) (g : c₃ ⟶ c₄) (σ : F₃ ⟶ F₄) (h : d₁ ⟶ d₂) :
    (((f ⊗ₘ g) ⊵ₗ F₁.toFunctor.obj (F₃.toFunctor.obj d₁) ≫ (c₂ ⊗ c₄) ⊴ₗ (τ ⊗ₘ σ).val.app d₁) ≫
      (c₂ ⊗ c₄) ⊴ₗ F₂.toFunctor.map (F₄.toFunctor.map h)) ≫
      ((αₗ c₂ c₄ (F₂.toFunctor.obj (F₄.toFunctor.obj d₂))).hom ≫
        c₂ ⊴ₗ μₗ F₂.toFunctor c₄ (F₄.toFunctor.obj d₂)) =
    ((αₗ c₁ c₃ (F₁.toFunctor.obj (F₃.toFunctor.obj d₁))).hom ≫
        c₁ ⊴ₗ μₗ F₁.toFunctor c₃ (F₃.toFunctor.obj d₁)) ≫
      (f ⊵ₗ F₁.toFunctor.obj (c₃ ⊙ₗ F₃.toFunctor.obj d₁) ≫
        c₂ ⊴ₗ τ.val.app (c₃ ⊙ₗ F₃.toFunctor.obj d₁)) ≫
      c₂ ⊴ₗ F₂.toFunctor.map ((g ⊵ₗ F₃.toFunctor.obj d₁ ≫ c₄ ⊴ₗ σ.val.app d₁) ≫
        c₄ ⊴ₗ F₄.toFunctor.map h) := by
  rw [tensorHom_val, NatTrans.hcomp_app]
  simp only [tensorHom_def, comp_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp,
    tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp,
    action_exchange_assoc, actionHomLeft_action, actionHomRight_μₗ_comp_app_assoc,
    actionHomRight_μₗ_naturality_left_assoc, actionHomRight_μₗ_naturality_right_assoc,
    actionHomRight_μₗ_naturality_right, actionHomRight_action_exchange_assoc, Iso.hom_inv_id_assoc]

/-- Left whiskering in `C × D` acts through the associator, in unbundled form. -/
private theorem productAction_whiskerLeft_actionHomLeft (c : C) {c' c'' : C}
    (F : ModuleFunctor R C M M) {G G' : ModuleFunctor R C M M}
    (g : c' ⟶ c'') (σ : G ⟶ G') (m : M) :
    (c ◁ g) ⊵ₗ F.toFunctor.obj (G.toFunctor.obj m) ≫ (c ⊗ c'') ⊴ₗ F.toFunctor.map (σ.val.app m) =
      ((αₗ c c' (F.toFunctor.obj (G.toFunctor.obj m))).hom ≫
        c ⊴ₗ μₗ F.toFunctor c' (G.toFunctor.obj m)) ≫
      c ⊴ₗ F.toFunctor.map (g ⊵ₗ G.toFunctor.obj m ≫ c'' ⊴ₗ σ.val.app m) ≫
      (c ⊴ₗ δₗ F.toFunctor c'' (G'.toFunctor.obj m) ≫
        (αₗ c c'' (F.toFunctor.obj (G'.toFunctor.obj m))).inv) := by
  simp only [whiskerLeft_actionHomLeft, tensor_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc, Functor.map_comp, actionHomRight_comp,
    actionHomRight_μₗ_naturality_left_assoc, actionHomRight_μₗ_naturality_right_assoc,
    actionHomRight_hom_inv_assoc c (Functor.LeftLinear.μₗIso F.toFunctor c'' (G'.toFunctor.obj m))]

/-- Right whiskering in `C × D` acts through the associator, in unbundled form. -/
private theorem productAction_whiskerRight_actionHomLeft {c c' : C} (c'' : C)
    {F F' : ModuleFunctor R C M M} (G : ModuleFunctor R C M M)
    (g : c ⟶ c') (τ : F ⟶ F') (m : M) :
    (g ▷ c'') ⊵ₗ F.toFunctor.obj (G.toFunctor.obj m) ≫ (c' ⊗ c'') ⊴ₗ τ.val.app (G.toFunctor.obj m) =
      ((αₗ c c'' (F.toFunctor.obj (G.toFunctor.obj m))).hom ≫
        c ⊴ₗ μₗ F.toFunctor c'' (G.toFunctor.obj m)) ≫
      (g ⊵ₗ F.toFunctor.obj (c'' ⊙ₗ G.toFunctor.obj m) ≫
        c' ⊴ₗ τ.val.app (c'' ⊙ₗ G.toFunctor.obj m)) ≫
      (c' ⊴ₗ δₗ F'.toFunctor c'' (G.toFunctor.obj m) ≫
        (αₗ c' c'' (F'.toFunctor.obj (G.toFunctor.obj m))).inv) := by
  simp only [tensor_actionHomRight, Category.assoc, action_exchange_assoc, actionHomLeft_action,
    actionHomRight_μₗ_comp_app_assoc,
    actionHomRight_hom_inv_assoc c' (Functor.LeftLinear.μₗIso F'.toFunctor c'' (G.toFunctor.obj m)),
    Iso.hom_inv_id_assoc]

/-- The pentagon of the product action, in unbundled form: the action pentagon of `C` and the
associativity of lineators. -/
private theorem productAction_associator_actionHom (c c' c'' : C)
    (F G H : ModuleFunctor R C M M) (m : M) :
    ((α_ c c' c'').hom ⊵ₗ F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m)) ≫
        (c ⊗ c' ⊗ c'') ⊴ₗ (α_ F G H).hom.val.app m) ≫
      ((αₗ c (c' ⊗ c'') (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m)))).hom ≫
        c ⊴ₗ μₗ F.toFunctor (c' ⊗ c'') (G.toFunctor.obj (H.toFunctor.obj m))) ≫
      c ⊴ₗ F.toFunctor.map ((αₗ c' c'' (G.toFunctor.obj (H.toFunctor.obj m))).hom ≫
        c' ⊴ₗ μₗ G.toFunctor c'' (H.toFunctor.obj m)) =
    ((αₗ (c ⊗ c') c'' (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m)))).hom ≫
        (c ⊗ c') ⊴ₗ μₗ (F ⊗ G).toFunctor c'' (H.toFunctor.obj m)) ≫
      ((αₗ c c' (F.toFunctor.obj (G.toFunctor.obj (c'' ⊙ₗ H.toFunctor.obj m)))).hom ≫
        c ⊴ₗ μₗ F.toFunctor c' (G.toFunctor.obj (c'' ⊙ₗ H.toFunctor.obj m))) := by
  rw [tensorObj_μₗ]
  simp only [associator_hom_val, Functor.associator_inv_app, Functor.comp_obj, actionHomRight_id,
    Category.comp_id, Functor.map_comp, actionHomRight_comp, Category.assoc,
    actionHomRight_μₗ_associativity_assoc, actionHomRight_μₗ_naturality_right,
    associator_actionHom_assoc, tensor_actionHomRight, Iso.inv_hom_id_assoc,
    Iso.cancel_iso_hom_left]
  -- The tensor functor object `(F ⊗ G).toFunctor.obj x` reduces to
  -- `F.toFunctor.obj (G.toFunctor.obj x)`; `erw` matches the two action associators.
  erw [Iso.inv_hom_id_assoc]

omit [Preadditive M] [Linear R M] in
/-- The left unitor of the product action, in unbundled form. -/
private theorem productAction_leftUnitor_actionHom (c : C) (x : M) :
    (λ_ c).hom ⊵ₗ x ≫ c ⊴ₗ 𝟙 _ =
      ((αₗ (𝟙_ C) c (x)).hom ≫ 𝟙_ C ⊴ₗ 𝟙 _) ≫
        (λₗ (c ⊙ₗ x)).hom := by
  simp only [leftUnitor_actionHom, actionHomRight_id, Category.comp_id]

/-- The right unitor of the product action, in unbundled form: the unitality of lineators. -/
private theorem productAction_rightUnitor_actionHom {D : Type*} [Category* D]
    [MonoidalLeftAction C D] {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
    (c : C) (F : D ⥤ D') [F.LaxLeftLinear C] (m : D) :
    (ρ_ c).hom ⊵ₗ F.obj m ≫ c ⊴ₗ 𝟙 _ =
      ((αₗ c (𝟙_ C) (F.obj m)).hom ≫ c ⊴ₗ μₗ F (𝟙_ C) m) ≫
        c ⊴ₗ F.map (λₗ m).hom := by
  simp only [rightUnitor_actionHom, μₗ_unitality, actionHomRight_id, Category.comp_id,
    Category.assoc, ← actionHomRight_comp]

variable (R C M)

/-- The left action of `C × ModuleFunctor R C M M` on `M`: `(c, F) ⊙ₗ m = c ⊙ₗ F m`, with
associator built from the action associator of `C` and the lineators of module endofunctors. -/
instance productAction : MonoidalLeftAction (C × ModuleFunctor R C M M) M where
  actionObj x m := x.1 ⊙ₗ x.2.toFunctor.obj m
  actionHomLeft {x y} f m := f.1 ⊵ₗ x.2.toFunctor.obj m ≫ y.1 ⊴ₗ f.2.val.app m
  actionHomRight x _ _ g := x.1 ⊴ₗ x.2.toFunctor.map g
  actionAssocIso x y m := αₗ x.1 y.1 (x.2.toFunctor.obj (y.2.toFunctor.obj m)) ≪≫
    (actionLeft M x.1).mapIso (Functor.LeftLinear.μₗIso x.2.toFunctor y.1 (y.2.toFunctor.obj m))
  actionUnitIso m := λₗ m
  actionHom_comp f₁ f₂ g₁ g₂ := by exact productAction_actionHom_comp f₁.1 f₂.1 f₁.2 f₂.2 g₁ g₂
  actionAssocIso_hom_naturality f g h :=
    by exact productAction_actionAssocIso_hom_naturality f.1 f.2 g.1 g.2 h
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality f
  -- The product projections reduce to the component whiskerings at default transparency.
  whiskerLeft_actionHomLeft x _ _ f m := by
    erw [whiskerLeft_val]
    exact productAction_whiskerLeft_actionHomLeft x.1 x.2 f.1 f.2 m
  whiskerRight_actionHomLeft x f m := by
    erw [whiskerRight_val]
    exact productAction_whiskerRight_actionHomLeft x.1 x.2 f.1 f.2 m
  associator_actionHom x y z m := by
    exact productAction_associator_actionHom x.1 y.1 z.1 x.2 y.2 z.2 m
  -- Use the component unitors through their public value lemmas.
  leftUnitor_actionHom x m := by
    erw [leftUnitor_hom_val]
    exact productAction_leftUnitor_actionHom x.1 (x.2.toFunctor.obj m)
  rightUnitor_actionHom x m := by
    erw [rightUnitor_hom_val]
    exact productAction_rightUnitor_actionHom x.1 x.2.toFunctor m

variable {R C M}

/-- The product action of `(c, F)` on `m` is `c ⊙ₗ F m`. -/
@[simp] theorem productAction_actionObj (c : C) (F : ModuleFunctor R C M M) (m : M) :
    (c, F) ⊙ₗ m = c ⊙ₗ F.toFunctor.obj m := (rfl)

/-- The associator of the product action is the action associator of `C` followed by the
lineator of the first module endofunctor. -/
@[simp] theorem productAction_actionAssocIso_hom (c c' : C) (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ (c, F) (c', G) m).hom = (αₗ c c' (F.toFunctor.obj (G.toFunctor.obj m))).hom ≫
      c ⊴ₗ μₗ F.toFunctor c' (G.toFunctor.obj m) := (rfl)

/-- The inverse associator of the product action. -/
@[simp] theorem productAction_actionAssocIso_inv (c c' : C) (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ (c, F) (c', G) m).inv = c ⊴ₗ δₗ F.toFunctor c' (G.toFunctor.obj m) ≫
      (αₗ c c' (F.toFunctor.obj (G.toFunctor.obj m))).inv := (rfl)

/-- A morphism `(f, τ)` of `C × ModuleFunctor R C M M` acts by `f ⊵ₗ F m ≫ c' ⊴ₗ τ m`. -/
@[simp] theorem productAction_actionHomLeft {c c' : C} {F F' : ModuleFunctor R C M M}
    (f : (c, F) ⟶ (c', F')) (m : M) :
    f ⊵ₗ m = f.1 ⊵ₗ F.toFunctor.obj m ≫ c' ⊴ₗ f.2.val.app m := (rfl)

/-- The unitor of the product action is the action unitor of `C`. -/
@[simp] theorem productAction_actionUnitIso_hom (m : M) :
    (λₗ[C × ModuleFunctor R C M M] m).hom = (λₗ[C] m).hom := (rfl)

/-- The product action on a morphism of `M` uses the functor map. -/
@[simp] theorem productAction_actionHomRight (c : C) (F : ModuleFunctor R C M M)
    {m m' : M} (g : m ⟶ m') :
    (c, F) ⊴ₗ g = c ⊴ₗ F.toFunctor.map g := (rfl)

/-- The product action on a pair of morphisms. -/
@[simp] theorem productAction_actionHom {c c' : C} {F G : ModuleFunctor R C M M}
    {m m' : M} (f : (c, F) ⟶ (c', G)) (g : m ⟶ m') :
    f ⊙ₗₘ g = (f.1 ⊵ₗ F.toFunctor.obj m ≫ c' ⊴ₗ f.2.val.app m) ≫
      c' ⊴ₗ G.toFunctor.map g := (rfl)

/-- The inverse unitor of the product action is the inverse action unitor of `C`. -/
@[simp] theorem productAction_actionUnitIso_inv (m : M) :
    (λₗ[C × ModuleFunctor R C M M] m).inv = (λₗ[C] m).inv := (rfl)

/-- The action of `(𝟙_ C, F)` is the module endofunctor `F`, through the action unitor. -/
def actionLeftUnitProdIso (F : ModuleFunctor R C M M) :
    actionLeft M ((𝟙_ C, F) : C × ModuleFunctor R C M M) ≅ F.toFunctor :=
  Functor.isoWhiskerLeft F.toFunctor (actionUnitNatIso C M)

/-- The forward unit comparison is the action unitor. -/
@[simp] theorem actionLeftUnitProdIso_hom_app (F : ModuleFunctor R C M M) (m : M) :
    (actionLeftUnitProdIso F).hom.app m = (λₗ (F.toFunctor.obj m)).hom := (rfl)

/-- The inverse unit comparison is the inverse action unitor. -/
@[simp] theorem actionLeftUnitProdIso_inv_app (F : ModuleFunctor R C M M) (m : M) :
    (actionLeftUnitProdIso F).inv.app m = (λₗ (F.toFunctor.obj m)).inv := (rfl)

/-- The identification of the action of `(𝟙_ C, F)` with `F` is natural in equivariant
transformations. -/
@[reassoc] theorem actionLeftUnitProdIso_hom_naturality {F G : ModuleFunctor R C M M}
    (τ : F ⟶ G) (m : M) :
    (Prod.mkHom (𝟙 (𝟙_ C)) τ ⊵ₗ m) ≫ (actionLeftUnitProdIso G).hom.app m =
      (actionLeftUnitProdIso F).hom.app m ≫ τ.val.app m := by
  simp only [productAction_actionHomLeft, actionLeftUnitProdIso_hom_app,
    id_actionHomLeft, Category.id_comp]
  exact (actionUnitIso_hom_naturality (C := C) (τ.val.app m)).symm

/-- The exchange of the separated actions of `c` and of `F`, in the sense of
`productActionCommute`, is the oplax lineator `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of `F`, conjugated by
action unitors.

Use this lemma for explicit rewriting to the lineator. The generic
`productActionCommute_hom_app` already provides the simp rule for the exchange. -/
theorem productAction_productActionCommute_hom_app (c : C)
    (F : ModuleFunctor R C M M) (m : M) :
    (productActionCommute M c F).hom.app m =
      (λₗ (F.toFunctor.obj (c ⊙ₗ m))).hom ≫ δₗ F.toFunctor c m ≫
        c ⊴ₗ (λₗ (F.toFunctor.obj m)).inv := by
  rw [productActionCommute_hom_app, productAction_actionAssocIso_inv,
    productAction_actionAssocIso_hom, productAction_actionHomLeft, Prod.productActorExchange_hom]
  -- The exchange component is a map of composed action functors; expose only its Hom type.
  change (_ : 𝟙_ C ⊙ₗ F.toFunctor.obj (c ⊙ₗ m) ⟶
    c ⊙ₗ (𝟙_ C ⊙ₗ F.toFunctor.obj m)) = _
  dsimp only [Prod.mkHom, prodMonoidal]
  rw [comp_val, NatTrans.comp_app, rightUnitor_hom_val, leftUnitor_inv_val,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, tensorUnit_μₗ]
  -- Normalize product-actor projections and evaluation of identity/composite module functors.
  -- Rewriting their functor equalities would also change the dependent lineator instances.
  dsimp (config := { instances := true }) only [productAction, prodMonoidal,
    ModuleFunctor.monoidalCategory, ModuleFunctor.comp, ModuleFunctor.id,
    Functor.comp_obj, Functor.id_obj]
  simp only [unit_actionHomRight, μₗ_unitality, Category.assoc, comp_actionHomLeft,
    leftUnitor_actionHom, rightUnitor_inv_actionHom, δₗ_unitality_inv, actionHomRight_comp,
    Category.comp_id, actionHomRight_id, Iso.inv_hom_id, Iso.inv_hom_id_assoc]

/-- The inverse exchange is the lax lineator, conjugated by action unitors.

Use this lemma for explicit rewriting to the lineator. The generic
`productActionCommute_inv_app` already provides the simp rule for the inverse exchange. -/
theorem productAction_productActionCommute_inv_app (c : C)
    (F : ModuleFunctor R C M M) (m : M) :
    (productActionCommute M c F).inv.app m =
      c ⊴ₗ (λₗ (F.toFunctor.obj m)).hom ≫ μₗ F.toFunctor c m ≫
        (λₗ (F.toFunctor.obj (c ⊙ₗ m))).inv := by
  -- Expose the action objects so inversion of the composite uses the same Hom type.
  let X := 𝟙_ C ⊙ₗ F.toFunctor.obj (c ⊙ₗ m)
  let Y := c ⊙ₗ (𝟙_ C ⊙ₗ F.toFunctor.obj m)
  let f : X ⟶ Y := (productActionCommute M c F).hom.app m
  let _ : IsIso f := (Iso.app (productActionCommute M c F) m).isIso_hom
  have forward : f = (λₗ[C] (F.toFunctor.obj (c ⊙ₗ m))).hom ≫ δₗ F.toFunctor c m ≫
      c ⊴ₗ (λₗ[C] (F.toFunctor.obj m)).inv :=
    productAction_productActionCommute_hom_app c F m
  have inverse : CategoryTheory.inv f =
      (c ⊴ₗ (λₗ[C] (F.toFunctor.obj m)).hom ≫ μₗ F.toFunctor c m ≫
        (λₗ[C] (F.toFunctor.obj (c ⊙ₗ m))).inv : Y ⟶ X) := by
    simpa only [IsIso.inv_comp, inv_actionHomRight, IsIso.Iso.inv_inv,
      IsIso.Iso.inv_hom, Functor.LeftLinear.inv_δₗ, Category.assoc] using
      (IsIso.inv_eq_inv.mpr forward)
  exact (NatIso.inv_hom_app (productActionCommute M c F) m).symm.trans inverse

end ModuleFunctor

end TauCeti
