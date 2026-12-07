/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

import Mathlib.CategoryTheory.Bicategory.Functor.Cat

/-!
# Descent data as coalgebras when base change holds

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` be a pseudofunctor to adjunctions: for `f : X ⟶ S` in
`C` it provides an adjunction `f^* ⊣ f_*`. For a commutative square `p ≫ f = q ≫ g`, the canonical
base change map `f^* g_* ⟶ p_* q^*` (`Pseudofunctor.descentBaseChangeMap`) is the mate, under
`g^* ⊣ g_*` and `p^* ⊣ p_*`, of the pseudofunctorial isomorphism `p^* f^* ≅ q^* g^*`.
`Pseudofunctor.HasPullbackBaseChange F` asks that it is an isomorphism for every pullback square.

Under this hypothesis, and when `C` has pullbacks, a descent datum `D` for the category-valued
pseudofunctor `F.comp Adj.forget₁` along a family `f i : X i ⟶ S` yields coactions
`D_i ⟶ f_i^* (f_j)_* D_j` (`Pseudofunctor.descentCoalgebraHom`): transpose the gluing morphism
`p^* D_i ⟶ q^* D_j` on `X_i ×_S X_j` under `p^* ⊣ p_*` and compose with the inverse of the base
change isomorphism `f_i^* (f_j)_* ≅ p_* q^*`. These satisfy the counit law
(`descentCoalgebraHom_counit`) and coassociativity (`descentCoalgebraHom_coassoc`) of Mathlib's
`Pseudofunctor.DescentDataAsCoalgebra`, and morphisms of descent data commute with them
(`descentCoalgebraHom_naturality`).

The proofs go through `Pseudofunctor.baseChangeTranspose`: for a commutative square
`a ≫ r = b ≫ g` it sends `u : B ⟶ r^* g_* M` to `a^* B ⟶ b^* M`. On a pullback square it is
injective when base change holds (`baseChangeTranspose_injective`), and it sends the coaction of
`D` at `i, j` to the gluing morphism of `D` along any pair of maps to `X i` and `X j`
(`baseChangeTranspose_descentCoalgebraHom`).

## References

* J. Bénabou, J. Roubaud, *Monades et descente*, C. R. Acad. Sci. Paris Sér. A-B 270 (1970),
  A96–A98.
* G. Janelidze, W. Tholen, *Facets of descent, I*, Appl. Categ. Structures 2 (1994), 245–281.
-/

public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Bicategory Opposite Limits LocallyDiscreteOpToCat Quiver.Hom

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})

/-- The canonical base change map `f^* g_* ⟶ p_* q^*` attached to a commutative square
`p ≫ f = q ≫ g`: the mate of the pseudofunctorial isomorphism `p^* f^* ≅ q^* g^*`. -/
noncomputable def descentBaseChangeMap {P X Y S : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S)
    (g : Y ⟶ S) (hw : p ≫ f = q ≫ g) :
    (F.map g.op.toLoc).r ≫ (F.map f.op.toLoc).l ⟶ (F.map q.op.toLoc).l ≫ (F.map p.op.toLoc).r :=
  Bicategory.mateEquiv (F.map g.op.toLoc).adj (F.map p.op.toLoc).adj
    ((F.comp Adj.forget₁).isoMapOfCommSq (t := f.op.toLoc) (r := p.op.toLoc)
      (l := g.op.toLoc) (b := q.op.toLoc) ⟨congrArg (fun h ↦ h.op.toLoc) hw⟩).hom

/-- `F` satisfies base change for pullbacks if the canonical base change map
`descentBaseChangeMap` is an isomorphism for every pullback square in `C`. -/
@[expose] def HasPullbackBaseChange : Prop :=
  ∀ ⦃P X Y S : C⦄ (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (h : IsPullback p q f g), IsIso (F.descentBaseChangeMap p q f g h.w)

/-- The right adjoint `f_*` of `F` at `f`, as a functor between the fibres of the
category-valued pseudofunctor `F.comp Adj.forget₁`. -/
@[expose] noncomputable def descentPushforward {X Y : C} (f : X ⟶ Y) :
    (F.comp Adj.forget₁).obj (.mk (op X)) ⥤ (F.comp Adj.forget₁).obj (.mk (op Y)) :=
  (F.map f.op.toLoc).r.toFunctor

/-- The adjunction `f^* ⊣ f_*` of `F` at `f`, as an adjunction between the fibres of the
category-valued pseudofunctor `F.comp Adj.forget₁`. -/
@[expose] noncomputable def descentAdjunction {X Y : C} (f : X ⟶ Y) :
    ((F.comp Adj.forget₁).map f.op.toLoc).toFunctor ⊣ F.descentPushforward f :=
  Adjunction.ofCat (F.map f.op.toLoc).adj

/-- The component at `M` of `descentBaseChangeMap`, written with the fibres and left adjoints of
`F.comp Adj.forget₁`. -/
noncomputable def descentBaseChangeApp {P X Y S : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S)
    (g : Y ⟶ S) (hw : p ≫ f = q ≫ g) (M : (F.comp Adj.forget₁).obj (.mk (op Y))) :
    ((F.comp Adj.forget₁).map f.op.toLoc).toFunctor.obj (F.descentPushforward g |>.obj M) ⟶
      (F.descentPushforward p).obj (((F.comp Adj.forget₁).map q.op.toLoc).toFunctor.obj M) :=
  (F.descentAdjunction p).unit.app _ ≫
    (F.descentPushforward p).map
      (((F.comp Adj.forget₁).mapComp' f.op.toLoc p.op.toLoc
        (p ≫ f).op.toLoc).inv.toNatTrans.app _) ≫
    (F.descentPushforward p).map
      (((F.comp Adj.forget₁).mapComp' g.op.toLoc q.op.toLoc (p ≫ f).op.toLoc
        (op_toLoc_comp_op_toLoc hw.symm)).hom.toNatTrans.app _) ≫
    (F.descentPushforward p).map
      (((F.comp Adj.forget₁).map q.op.toLoc).toFunctor.map ((F.descentAdjunction g).counit.app M))

/-- The definition of `descentBaseChangeApp`, for computing it on concrete pseudofunctors. -/
lemma descentBaseChangeApp_def {P X Y S : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S)
    (g : Y ⟶ S) (hw : p ≫ f = q ≫ g) (M : (F.comp Adj.forget₁).obj (.mk (op Y))) :
    F.descentBaseChangeApp p q f g hw M =
      (F.descentAdjunction p).unit.app _ ≫
        (F.descentPushforward p).map
          (((F.comp Adj.forget₁).mapComp' f.op.toLoc p.op.toLoc
            (p ≫ f).op.toLoc).inv.toNatTrans.app _) ≫
        (F.descentPushforward p).map
          (((F.comp Adj.forget₁).mapComp' g.op.toLoc q.op.toLoc (p ≫ f).op.toLoc
            (op_toLoc_comp_op_toLoc hw.symm)).hom.toNatTrans.app _) ≫
        (F.descentPushforward p).map
          (((F.comp Adj.forget₁).map q.op.toLoc).toFunctor.map
            ((F.descentAdjunction g).counit.app M)) :=
  (rfl)

/-- The components of `descentBaseChangeMap` are given by `descentBaseChangeApp`. -/
@[simp]
lemma descentBaseChangeMap_app {P X Y S : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S)
    (g : Y ⟶ S) (hw : p ≫ f = q ≫ g) (M : (F.obj (.mk (op Y))).obj) :
    (F.descentBaseChangeMap p q f g hw).toNatTrans.app M = F.descentBaseChangeApp p q f g hw M := by
  -- The `erw`s and the final `rfl` cross the definitional equalities between the left adjoints
  -- `(F.map _).l` of `F` and the values `(F.comp Adj.forget₁).map _` (`Adj.forget₁` sends an
  -- adjunction to its left adjoint), and between `Adjunction.ofCat` and `descentAdjunction`.
  dsimp only [descentBaseChangeMap, descentBaseChangeApp]
  erw [Bicategory.toNatTrans_mateEquiv]
  rw [isoMapOfCommSq_eq _ _ (p ≫ f).op.toLoc rfl]
  erw [mateEquiv_apply]
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Adjunction.ofCat_unit, op_comp, comp_toLoc,
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp, Adjunction.ofCat_counit,
    NatTrans.comp_app, Functor.id_obj, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.comp_map, Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp]
  erw [Functor.whiskerRight_app, NatTrans.comp_app]
  simp only [Functor.map_comp, Category.assoc]
  rfl

variable {F} in
/-- Under `HasPullbackBaseChange`, the components of the base change map of a pullback square
are isomorphisms. -/
lemma HasPullbackBaseChange.isIso_app (hBC : F.HasPullbackBaseChange) {P X Y S : C}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    (M : (F.comp Adj.forget₁).obj (.mk (op Y))) : IsIso (F.descentBaseChangeApp p q f g h.w M) := by
  have := hBC p q f g h
  rw [← descentBaseChangeMap_app F p q f g h.w M]
  exact ((Cat.Hom.toNatIso (asIso (F.descentBaseChangeMap p q f g h.w))).app M).isIso_hom

variable {F}

/-- Given a commutative square `a ≫ r = b ≫ g = s` and `u : B ⟶ r^* g_* M`, this is the
composite `a^* B ⟶ a^* r^* g_* M ≅ s^* g_* M ≅ b^* g^* g_* M ⟶ b^* M`. -/
noncomputable def baseChangeTranspose {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {M : (F.comp Adj.forget₁).obj (.mk (op W))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M)) :
    ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.obj B ⟶
      ((F.comp Adj.forget₁).map b.op.toLoc).toFunctor.obj M :=
  ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.map u ≫
    ((F.comp Adj.forget₁).mapComp' r.op.toLoc a.op.toLoc s.op.toLoc
      (op_toLoc_comp_op_toLoc ha)).inv.toNatTrans.app _ ≫
    ((F.comp Adj.forget₁).mapComp' g.op.toLoc b.op.toLoc s.op.toLoc
      (op_toLoc_comp_op_toLoc hb)).hom.toNatTrans.app _ ≫
    ((F.comp Adj.forget₁).map b.op.toLoc).toFunctor.map ((F.descentAdjunction g).counit.app M)

/-- On a square with diagonal `p ≫ f`, `baseChangeTranspose u` is the transpose under
`p^* ⊣ p_*` of `u` followed by the base change map. -/
lemma baseChangeTranspose_eq_homEquiv_symm {P X Y S : C} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (hw : p ≫ f = q ≫ g)
    {B : (F.comp Adj.forget₁).obj (.mk (op X))} {M : (F.comp Adj.forget₁).obj (.mk (op Y))}
    (u : B ⟶ ((F.comp Adj.forget₁).map f.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M)) :
    baseChangeTranspose rfl hw.symm u =
      ((F.descentAdjunction p).homEquiv _ _).symm (u ≫ F.descentBaseChangeApp p q f g hw M) := by
  simp [Adjunction.homEquiv_counit, descentBaseChangeApp, baseChangeTranspose]

/-- `baseChangeTranspose` is natural in the source object. -/
@[reassoc]
lemma baseChangeTranspose_precomp {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B B' : (F.comp Adj.forget₁).obj (.mk (op Z))} {M : (F.comp Adj.forget₁).obj (.mk (op W))}
    (k : B' ⟶ B)
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M)) :
    baseChangeTranspose ha hb (k ≫ u) =
      ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.map k ≫ baseChangeTranspose ha hb u := by
  simp [baseChangeTranspose]

/-- `baseChangeTranspose` is natural in the target object. -/
lemma baseChangeTranspose_comp_map {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {M M' : (F.comp Adj.forget₁).obj (.mk (op W))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M)) (k : M ⟶ M') :
    baseChangeTranspose ha hb (u ≫ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.map
        ((F.descentPushforward g).map k)) =
      baseChangeTranspose ha hb u ≫ ((F.comp Adj.forget₁).map b.op.toLoc).toFunctor.map k := by
  simp only [baseChangeTranspose, Functor.map_comp, Category.assoc, mapComp'_inv_naturality_assoc]
  rw [mapComp'_hom_naturality_assoc, ← Functor.map_comp, Adjunction.counit_naturality,
    Functor.map_comp]

/-- `baseChangeTranspose` of `u` followed by `r^*` of the unit of `g^* ⊣ g_*` is `a^* u`
followed by the comparison `a^* r^* ≅ b^* g^*`. -/
lemma baseChangeTranspose_comp_map_unit {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {N : (F.comp Adj.forget₁).obj (.mk (op S))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj N) :
    baseChangeTranspose ha hb (u ≫ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.map
        ((F.descentAdjunction g).unit.app N)) =
      ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.map u ≫
        ((F.comp Adj.forget₁).mapComp' r.op.toLoc a.op.toLoc s.op.toLoc
          (op_toLoc_comp_op_toLoc ha)).inv.toNatTrans.app _ ≫
        ((F.comp Adj.forget₁).mapComp' g.op.toLoc b.op.toLoc s.op.toLoc
          (op_toLoc_comp_op_toLoc hb)).hom.toNatTrans.app _ := by
  simp only [baseChangeTranspose, Functor.map_comp, Category.assoc, mapComp'_inv_naturality_assoc]
  rw [mapComp'_hom_naturality_assoc, ← Functor.map_comp, Adjunction.left_triangle_components,
    Functor.map_id]
  simp

/-- The composite of two `baseChangeTranspose`s is a `baseChangeTranspose`, provided the three
morphisms satisfy the coassociativity relation. -/
@[reassoc]
lemma baseChangeTranspose_comp_baseChangeTranspose {Y W₁ W₂ W₃ S : C} {a₁ : Y ⟶ W₁}
    {a₂ : Y ⟶ W₂} {a₃ : Y ⟶ W₃} {g₁ : W₁ ⟶ S} {g₂ : W₂ ⟶ S} {g₃ : W₃ ⟶ S} {s : Y ⟶ S}
    (h₁ : a₁ ≫ g₁ = s) (h₂ : a₂ ≫ g₂ = s) (h₃ : a₃ ≫ g₃ = s)
    {M₁ : (F.comp Adj.forget₁).obj (.mk (op W₁))} {M₂ : (F.comp Adj.forget₁).obj (.mk (op W₂))}
    {M₃ : (F.comp Adj.forget₁).obj (.mk (op W₃))}
    (c₁₂ : M₁ ⟶ ((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.obj
      ((F.descentPushforward g₂).obj M₂))
    (c₂₃ : M₂ ⟶ ((F.comp Adj.forget₁).map g₂.op.toLoc).toFunctor.obj
      ((F.descentPushforward g₃).obj M₃))
    (c₁₃ : M₁ ⟶ ((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.obj
      ((F.descentPushforward g₃).obj M₃))
    (h : c₁₂ ≫ ((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.map
        ((F.descentPushforward g₂).map c₂₃) =
      c₁₃ ≫ ((F.comp Adj.forget₁).map g₁.op.toLoc).toFunctor.map
        ((F.descentAdjunction g₂).unit.app ((F.descentPushforward g₃).obj M₃))) :
    baseChangeTranspose h₁ h₂ c₁₂ ≫ baseChangeTranspose h₂ h₃ c₂₃ =
      baseChangeTranspose h₁ h₃ c₁₃ := by
  have e := baseChangeTranspose_comp_map h₁ h₂ c₁₂ c₂₃
  rw [h, baseChangeTranspose_comp_map_unit] at e
  rw [← Category.comp_id c₂₃, baseChangeTranspose_precomp, reassoc_of% e.symm,
    ← Category.comp_id c₁₃, baseChangeTranspose_precomp h₁ h₃]
  simp [baseChangeTranspose]

/-- Pulling back `baseChangeTranspose` along `h : Y' ⟶ Y` is `baseChangeTranspose` for the
composite square. -/
lemma pullHom_baseChangeTranspose {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {M : (F.comp Adj.forget₁).obj (.mk (op W))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M))
    {Y' : C} (h : Y' ⟶ Y) (a' : Y' ⟶ Z) (b' : Y' ⟶ W) (s' : Y' ⟶ S)
    (ha' : h ≫ a = a') (hb' : h ≫ b = b') (hs' : h ≫ s = s') :
    pullHom (baseChangeTranspose ha hb u) h a' b' ha' hb' =
      baseChangeTranspose (s := s') (by rw [← ha', ← hs', Category.assoc, ha])
        (by rw [← hb', ← hs', Category.assoc, hb]) u := by
  simp only [pullHom, baseChangeTranspose, Functor.map_comp, Category.assoc,
    mapComp'_inv_naturality]
  rw [← mapComp'_hom_naturality_assoc,
    mapComp'_hom_app_comp_map_mapComp'_inv_app_assoc _ _ _ _ _ _ s'.op.toLoc _ _
      (op_toLoc_comp_op_toLoc hs')
      (op_toLoc_comp_op_toLoc (by rw [← ha', ← hs', Category.assoc, ha])),
    map_mapComp'_hom_app_comp_mapComp'_inv_app_assoc _ _ _ _ _ _ s'.op.toLoc _ _
      (op_toLoc_comp_op_toLoc hs')
      (op_toLoc_comp_op_toLoc (by rw [← hb', ← hs', Category.assoc, hb]))]
  simp

/-- `baseChangeTranspose` along the square with identity legs is the pullback along the identity
of `u` followed by the counit. -/
lemma baseChangeTranspose_id {Z S : C} {r : Z ⟶ S}
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {M : (F.comp Adj.forget₁).obj (.mk (op Z))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward r).obj M)) :
    baseChangeTranspose (a := 𝟙 Z) (b := 𝟙 Z) (s := r) (Category.id_comp r)
        (Category.id_comp r) u =
      ((F.comp Adj.forget₁).map (𝟙 Z).op.toLoc).toFunctor.map
        (u ≫ (F.descentAdjunction r).counit.app M) := by
  simp [baseChangeTranspose]

/-- `baseChangeTranspose` of a morphism pulled back along `z` is `baseChangeTranspose` for the
square whose leg is composed with `z`. -/
lemma baseChangeTranspose_map_comp_mapComp'_inv {Y Z Z' W S : C} {a' : Y ⟶ Z'} {z : Z' ⟶ Z}
    {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S} {r' : Z' ⟶ S} {g : W ⟶ S} {s : Y ⟶ S}
    (haz : a' ≫ z = a) (hr : z ≫ r = r') (ha' : a' ≫ r' = s) (hb : b ≫ g = s)
    {B : (F.comp Adj.forget₁).obj (.mk (op Z))} {M : (F.comp Adj.forget₁).obj (.mk (op W))}
    (u : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M)) :
    baseChangeTranspose ha' hb (((F.comp Adj.forget₁).map z.op.toLoc).toFunctor.map u ≫
        ((F.comp Adj.forget₁).mapComp' r.op.toLoc z.op.toLoc r'.op.toLoc
          (op_toLoc_comp_op_toLoc hr)).inv.toNatTrans.app _) =
      ((F.comp Adj.forget₁).mapComp' z.op.toLoc a'.op.toLoc a.op.toLoc
          (op_toLoc_comp_op_toLoc haz)).inv.toNatTrans.app B ≫
        baseChangeTranspose (a := a) (by rw [← haz, Category.assoc, hr, ha']) hb u := by
  have e := (F.comp Adj.forget₁).map_compIso_inv_comp_compIso_inv r.op z.op a'.op r'.op a.op s.op
    (by rw [← op_comp, hr]) (by rw [← op_comp, haz]) (by rw [← op_comp, ha'])
    (by rw [← op_comp, ← haz, Category.assoc, hr, ha'])
    ((F.descentPushforward g).obj M)
  simp only [compIso_inv] at e
  simp only [baseChangeTranspose, Functor.map_comp, Category.assoc]
  rw [reassoc_of% e]
  simp

/-- Under `HasPullbackBaseChange`, `baseChangeTranspose` along a pullback square is
injective. -/
lemma baseChangeTranspose_injective (hBC : F.HasPullbackBaseChange) {P X Y S : C} {p : P ⟶ X}
    {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    {B : (F.comp Adj.forget₁).obj (.mk (op X))} {M : (F.comp Adj.forget₁).obj (.mk (op Y))} :
    Function.Injective (baseChangeTranspose (F := F) (B := B) (M := M) rfl h.w.symm) := by
  intro u u' e
  have := hBC.isIso_app h M
  rw [baseChangeTranspose_eq_homEquiv_symm h.w, baseChangeTranspose_eq_homEquiv_symm h.w] at e
  exact (cancel_mono _).1 (((F.descentAdjunction p).homEquiv _ _).symm.injective e)

/-- `baseChangeTranspose` of a morphism satisfying the counit law, along a square with equal legs,
is the identity. -/
lemma baseChangeTranspose_self {Y Z S : C} {r : Z ⟶ S} {g : Y ⟶ Z} {q : Y ⟶ S} (hg : g ≫ r = q)
    {M : (F.comp Adj.forget₁).obj (.mk (op Z))}
    (c : M ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward r).obj M))
    (hc : c ≫ (F.descentAdjunction r).counit.app M = 𝟙 _) :
    baseChangeTranspose hg hg c = 𝟙 _ := by
  rw [← pullHom_baseChangeTranspose (a := 𝟙 _) (b := 𝟙 _) (Category.id_comp _)
    (Category.id_comp _) _ g g g q (Category.comp_id _) (Category.comp_id _) hg,
    baseChangeTranspose_id, hc, Functor.map_id]
  simp [pullHom]

/-- `baseChangeTranspose` turns a morphism of coactions into a commutative square. -/
lemma baseChangeTranspose_naturality {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B B' : (F.comp Adj.forget₁).obj (.mk (op Z))} {M M' : (F.comp Adj.forget₁).obj (.mk (op W))}
    (k : B ⟶ B') (k' : M ⟶ M')
    (c : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M))
    (c' : B' ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M'))
    (h : c ≫ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.map
        ((F.descentPushforward g).map k') = k ≫ c') :
    ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.map k ≫ baseChangeTranspose ha hb c' =
      baseChangeTranspose ha hb c ≫ ((F.comp Adj.forget₁).map b.op.toLoc).toFunctor.map k' := by
  rw [← baseChangeTranspose_precomp, ← h, baseChangeTranspose_comp_map]

variable (F) [HasPullbacks C] (hBC : F.HasPullbackBaseChange) {ι : Type t} {S : C} {X : ι → C}
  (f : ∀ i, X i ⟶ S)

/-- `descentCoalgebraHom` written with the fibres and left adjoints of `F.comp Adj.forget₁`, in
which the proofs below are carried out. -/
private noncomputable def descentCoaction (D : (F.comp Adj.forget₁).DescentData f) (i j : ι) :
    D.obj i ⟶ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.obj
      ((F.descentPushforward (f j)).obj (D.obj j)) :=
  have := hBC.isIso_app (IsPullback.of_hasPullback (f i) (f j)) (D.obj j)
  (F.descentAdjunction (pullback.fst (f i) (f j))).homEquiv _ _
      (D.hom (pullback.fst (f i) (f j) ≫ f i) _ _ rfl pullback.condition.symm) ≫
    inv (F.descentBaseChangeApp _ _ _ _ pullback.condition (D.obj j))

private lemma baseChangeTranspose_descentCoaction_pullback (D : (F.comp Adj.forget₁).DescentData f)
    (i j : ι) :
    baseChangeTranspose rfl pullback.condition.symm (descentCoaction F hBC f D i j) =
      D.hom (pullback.fst (f i) (f j) ≫ f i) _ _ rfl pullback.condition.symm := by
  rw [baseChangeTranspose_eq_homEquiv_symm pullback.condition]
  simp [descentCoaction]

private lemma baseChangeTranspose_descentCoaction (D : (F.comp Adj.forget₁).DescentData f)
    {i j : ι} {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j) (s : Y ⟶ S) (ha : a ≫ f i = s)
    (hb : b ≫ f j = s) :
    baseChangeTranspose ha hb (descentCoaction F hBC f D i j) = D.hom s a b ha hb := by
  have h1 := pullHom_baseChangeTranspose rfl pullback.condition.symm
    (descentCoaction F hBC f D i j) (pullback.lift a b (ha.trans hb.symm)) a b s (by simp)
    (by simp) (by simp [ha])
  rw [baseChangeTranspose_descentCoaction_pullback] at h1
  rw [← h1]
  exact D.pullHom_hom _ _ _ (by simp [ha]) _ _ rfl pullback.condition.symm _ _ (by simp)
    (by simp)

private lemma descentCoaction_counit (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    descentCoaction F hBC f D i i ≫ (F.descentAdjunction (f i)).counit.app (D.obj i) = 𝟙 _ := by
  apply eq_id_of_map_id _ (e := (𝟙 (X i)).op.toLoc) rfl
  rw [← baseChangeTranspose_id, baseChangeTranspose_descentCoaction, D.hom_self]
  simp

private lemma descentCoaction_naturality {D E : (F.comp Adj.forget₁).DescentData f} (φ : D ⟶ E)
    (i j : ι) :
    descentCoaction F hBC f D i j ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentPushforward (f j)).map (φ.hom j)) =
      φ.hom i ≫ descentCoaction F hBC f E i j := by
  apply baseChangeTranspose_injective hBC (IsPullback.of_hasPullback (f i) (f j))
  rw [baseChangeTranspose_comp_map, baseChangeTranspose_precomp,
    baseChangeTranspose_descentCoaction_pullback,
    baseChangeTranspose_descentCoaction_pullback]
  exact (φ.comm _ _ _ rfl pullback.condition.symm).symm

private lemma descentCoaction_coassoc (D : (F.comp Adj.forget₁).DescentData f) (i j k : ι) :
    descentCoaction F hBC f D i j ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentPushforward (f j)).map (descentCoaction F hBC f D j k)) =
      descentCoaction F hBC f D i k ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentAdjunction (f j)).unit.app ((F.descentPushforward (f k)).obj (D.obj k))) := by
  apply baseChangeTranspose_injective hBC (IsPullback.of_hasPullback (f i) (f j))
  rw [baseChangeTranspose_comp_map, baseChangeTranspose_comp_map_unit,
    baseChangeTranspose_descentCoaction_pullback]
  rw [← cancel_mono (((F.comp Adj.forget₁).mapComp' (f j).op.toLoc
    (pullback.snd (f i) (f j)).op.toLoc (pullback.fst (f i) (f j) ≫ f i).op.toLoc
    (op_toLoc_comp_op_toLoc pullback.condition.symm)).inv.toNatTrans.app _)]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  apply baseChangeTranspose_injective hBC
    (IsPullback.of_hasPullback (pullback.fst (f i) (f j) ≫ f i) (f k))
  rw [baseChangeTranspose_precomp,
    baseChangeTranspose_map_comp_mapComp'_inv rfl pullback.condition.symm rfl
      pullback.condition.symm,
    baseChangeTranspose_map_comp_mapComp'_inv rfl rfl rfl pullback.condition.symm,
    baseChangeTranspose_descentCoaction, baseChangeTranspose_descentCoaction]
  rw [map_eq_pullHom_assoc _ _ _ _ rfl rfl,
    D.pullHom_hom _ _ _ rfl _ _ rfl pullback.condition.symm _ _ rfl rfl,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc, DescentData.hom_comp]

/-- The coaction `D_i ⟶ f_i^* (f_j)_* D_j` attached to a descent datum `D` for the family `f`:
the transpose of the gluing morphism `p^* D_i ⟶ q^* D_j` on `X_i ×_S X_j` under `p^* ⊣ p_*`,
followed by the inverse of the canonical base change isomorphism `f_i^* (f_j)_* ≅ p_* q^*`. -/
noncomputable def descentCoalgebraHom (D : (F.comp Adj.forget₁).DescentData f) (i j : ι) :
    D.obj i ⟶ (F.map (f i).op.toLoc).l.toFunctor.obj
      ((F.map (f j).op.toLoc).r.toFunctor.obj (D.obj j)) :=
  -- `Adj.forget₁` sends an adjunction to its left adjoint, so the fibres and left adjoints of
  -- `F.comp Adj.forget₁` agree definitionally with those of `F` used in this statement.
  descentCoaction F hBC f D i j

/-- `baseChangeTranspose` of the coaction of `D` along any square over `X i` and `X j` is the
gluing morphism of `D` along that square. -/
@[simp]
lemma baseChangeTranspose_descentCoalgebraHom (D : (F.comp Adj.forget₁).DescentData f)
    {i j : ι} {Y : C} (a : Y ⟶ X i) (b : Y ⟶ X j) (s : Y ⟶ S) (ha : a ≫ f i = s)
    (hb : b ≫ f j = s) :
    baseChangeTranspose ha hb (descentCoalgebraHom F hBC f D i j) = D.hom s a b ha hb :=
  baseChangeTranspose_descentCoaction F hBC f D a b s ha hb

/-- The counit law of the coaction `descentCoalgebraHom`, from the normalization of `D`. -/
theorem descentCoalgebraHom_counit (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    descentCoalgebraHom F hBC f D i i ≫
      (F.map (f i).op.toLoc).adj.counit.toNatTrans.app _ = 𝟙 _ :=
  -- The statement in the fibres of `F.comp Adj.forget₁`, which agree definitionally with those
  -- of `F` (`descentAdjunction` is `Adjunction.ofCat` of `(F.map _).adj`).
  descentCoaction_counit F hBC f D i

/-- The coassociativity of the coaction `descentCoalgebraHom`, from the cocycle condition of
`D`. -/
theorem descentCoalgebraHom_coassoc (D : (F.comp Adj.forget₁).DescentData f) (i j k : ι) :
    descentCoalgebraHom F hBC f D i j ≫
      (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).r.toFunctor.map (descentCoalgebraHom F hBC f D j k)) =
    descentCoalgebraHom F hBC f D i k ≫
      (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).adj.unit.toNatTrans.app _) :=
  -- As for `descentCoalgebraHom_counit`, the fibre forms agree definitionally.
  descentCoaction_coassoc F hBC f D i j k

/-- A morphism of descent data commutes with the coactions `descentCoalgebraHom`. -/
theorem descentCoalgebraHom_naturality {D E : (F.comp Adj.forget₁).DescentData f} (φ : D ⟶ E)
    (i j : ι) :
    descentCoalgebraHom F hBC f D i j ≫
      (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).r.toFunctor.map (φ.hom j)) =
      φ.hom i ≫ descentCoalgebraHom F hBC f E i j :=
  -- As for `descentCoalgebraHom_counit`, the fibre forms agree definitionally.
  descentCoaction_naturality F hBC f φ i j

end CategoryTheory.Pseudofunctor
