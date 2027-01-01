/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Congruence and horizontal coherence in bicategories

The associator is natural simultaneously in its three arguments. We bundle this as a
natural isomorphism between the two bracketings of the horizontal-composition functor
on a product of three hom-categories. Pointwise horizontal composition of two functors from a
common category into composable hom-categories inherits this associator.

For a `1`-morphism `X : a ⟶ b` in a bicategory, `ρ_ X ≪≫ (λ_ X).symm : X ≫ 𝟙 b ≅ 𝟙 a ≫ X` is
the naturality isomorphism of an identity component. This file records the coherence
conditions it satisfies when it serves as the naturality isomorphisms of a strong
transformation with identity components, or as the components of a modification between
whiskerings of such transformations.

These conditions are equations between composites of unitors and associators, which `simp`
or `bicategory` prove for `1`-morphisms of `B`. They are stated separately for goals whose
sources and targets agree with those of `B` only after unfolding definitions, such as
`((𝟭 Γ).toPseudofunctor.comp F).obj x` and `F.obj x`; there `simp` cannot rewrite, while these
lemmas apply by unification. For the same reason the unit and composition conditions take the
comparison `2`-cells `e` and `e'` as arguments, with hypotheses that they are identities.
In the same way, `whiskerRight_comp_comp_whiskerLeft_eq` and
`whiskerLeft_comp_comp_whiskerRight_eq` remove whiskered identity comparisons on both sides of a
2-cell.

If two isomorphisms are compatible with a 2-cell after whiskering, so are their inverses
(`whiskerRight_inv_comp_eq_of_whiskerRight_hom_comp_eq`).

The formulas `Iso.inv_whiskerRight_whiskerLeft_eq_leftUnitor` and
`Iso.whiskerLeft_inv_whiskerRight_eq_rightUnitor` reduce whiskering by an arrow isomorphic to an
identity to left and right unitors.

The invertible 2-cell `pasteIso e κ₀ κ₁` pastes `e : a₀ ≫ r₀ ≅ a₁ ≫ r₁` with squares that commute a
`1`-morphism past `r₀` and `r₁`.

Endpoint transports `castHom` and `castHom₂` preserve composition, whiskering and coherence.
The whiskering, unitor and associator congruence lemmas also compare 2-cells whose boundaries
agree propositionally, without requiring explicit equality transports, and
`hom_type_eq_of_heq`, `cast_id_of_heq` and `cast_comp_of_heq` transport identity and composite
2-cells across heterogeneously equal `1`-cell boundaries.

## Main statements

* `CategoryTheory.Bicategory.associatorNatIso`: joint naturality of the associator;
* `CategoryTheory.Functor.horizontalCompose`, `CategoryTheory.Iso.horizontalComposeIso`
  and `CategoryTheory.Functor.horizontalAssociatorIso`: pointwise horizontal composition of
  functors into hom-categories, of natural isomorphisms between them, and its associator;
* `CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality`: naturality in `X`;
* `CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality_id`,
  `CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality_comp`: the unit and
  composition conditions of a strong transformation with identity components;
* `CategoryTheory.Bicategory.whiskerLeft_whiskerRight_heq`: double whiskering respects
  equalities of `1`-cells and heterogeneous equality of `2`-cells;
* `CategoryTheory.Bicategory.pasteThreeSquaresIso`: the pasting of three squares which commute up to
  isomorphism.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): strong transformations and
  modifications.
-/

public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The associator is natural jointly on the product of three hom-categories. -/
def associatorNatIso (a b c d : B) :
    (Functor.uncurry.obj (precomposing a b c)).prod (𝟭 (c ⟶ d)) ⋙
      Functor.uncurry.obj (precomposing a c d) ≅
    CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
      (𝟭 (a ⟶ b)).prod (Functor.uncurry.obj (precomposing b c d)) ⋙
        Functor.uncurry.obj (precomposing a b d) :=
  NatIso.ofComponents (fun x => α_ x.1.1 x.1.2 x.2) (by
    intro X Y η
    -- Normalize objects and maps together so the hom-category boundaries also reduce.
    dsimp only [Functor.comp, Functor.uncurry, precomposing, precomp, Functor.prod,
      prod.associator, Functor.id]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc])

/-- The forward component of the jointly natural associator. -/
@[simp]
theorem associatorNatIso_hom_app (a b c d : B)
    (x : ((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :
    (associatorNatIso a b c d).hom.app x = (α_ x.1.1 x.1.2 x.2).hom := (rfl)

/-- The inverse component of the jointly natural associator. -/
@[simp]
theorem associatorNatIso_inv_app (a b c d : B)
    (x : ((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :
    (associatorNatIso a b c d).inv.app x = (α_ x.1.1 x.1.2 x.2).inv := (rfl)

section HorizontalCompose

variable {D : Type*} [Category D]

/-- Pointwise horizontal composition of two functors into composable hom-categories.

The body is exposed because the components of `CategoryTheory.Iso.horizontalComposeIso`
and `CategoryTheory.Functor.horizontalAssociatorIso` are morphisms between its values, so
their component formulas only elaborate when it computes; its action is characterized by
`CategoryTheory.Functor.horizontalCompose_obj` and
`CategoryTheory.Functor.horizontalCompose_map`. -/
@[expose]
def _root_.CategoryTheory.Functor.horizontalCompose {a b c : B} (F : D ⥤ (a ⟶ b))
    (G : D ⥤ (b ⟶ c)) : D ⥤ (a ⟶ c) :=
  F.prod' G ⋙ Functor.uncurry.obj (precomposing a b c)

/-- Pointwise horizontal composition composes the values of the two functors. -/
@[simp]
theorem _root_.CategoryTheory.Functor.horizontalCompose_obj {a b c : B} (F : D ⥤ (a ⟶ b))
    (G : D ⥤ (b ⟶ c)) (X : D) :
    (F.horizontalCompose G).obj X = F.obj X ≫ G.obj X := rfl

/-- Pointwise horizontal composition acts on morphisms by the whiskered composite. -/
@[simp]
theorem _root_.CategoryTheory.Functor.horizontalCompose_map {a b c : B} (F : D ⥤ (a ⟶ b))
    (G : D ⥤ (b ⟶ c)) {X Y : D} (f : X ⟶ Y) :
    (F.horizontalCompose G).map f = F.map f ▷ G.obj X ≫ F.obj Y ◁ G.map f := (rfl)

/-- Pointwise horizontal composition of natural isomorphisms. -/
def _root_.CategoryTheory.Iso.horizontalComposeIso {a b c : B} {F F' : D ⥤ (a ⟶ b)}
    {G G' : D ⥤ (b ⟶ c)} (η : F ≅ F') (θ : G ≅ G') :
    F.horizontalCompose G ≅ F'.horizontalCompose G' :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (Functor.diag D) (NatIso.prod η θ))
    (Functor.uncurry.obj (precomposing a b c))

/-- The forward component of the horizontal composite of two natural isomorphisms. -/
@[simp]
theorem _root_.CategoryTheory.Iso.horizontalComposeIso_hom_app {a b c : B} {F F' : D ⥤ (a ⟶ b)}
    {G G' : D ⥤ (b ⟶ c)} (η : F ≅ F') (θ : G ≅ G') (X : D) :
    (η.horizontalComposeIso θ).hom.app X =
      η.hom.app X ▷ G.obj X ≫ F'.obj X ◁ θ.hom.app X := (rfl)

/-- The inverse component of the horizontal composite of two natural isomorphisms. -/
@[simp]
theorem _root_.CategoryTheory.Iso.horizontalComposeIso_inv_app {a b c : B} {F F' : D ⥤ (a ⟶ b)}
    {G G' : D ⥤ (b ⟶ c)} (η : F ≅ F') (θ : G ≅ G') (X : D) :
    (η.horizontalComposeIso θ).inv.app X =
      η.inv.app X ▷ G'.obj X ≫ F.obj X ◁ θ.inv.app X := (rfl)

/-- The associator of pointwise horizontal composition. -/
def _root_.CategoryTheory.Functor.horizontalAssociatorIso {a b c d : B} (F : D ⥤ (a ⟶ b))
    (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) :
    (F.horizontalCompose G).horizontalCompose H ≅ F.horizontalCompose (G.horizontalCompose H) :=
  Functor.isoWhiskerLeft ((F.prod' G).prod' H) (associatorNatIso a b c d)

/-- The forward component of the associator of pointwise horizontal composition. -/
@[simp]
theorem _root_.CategoryTheory.Functor.horizontalAssociatorIso_hom_app {a b c d : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) (X : D) :
    (F.horizontalAssociatorIso G H).hom.app X = (α_ (F.obj X) (G.obj X) (H.obj X)).hom :=
  (rfl)

/-- The inverse component of the associator of pointwise horizontal composition. -/
@[simp]
theorem _root_.CategoryTheory.Functor.horizontalAssociatorIso_inv_app {a b c d : B}
    (F : D ⥤ (a ⟶ b)) (G : D ⥤ (b ⟶ c)) (H : D ⥤ (c ⟶ d)) (X : D) :
    (F.horizontalAssociatorIso G H).inv.app X = (α_ (F.obj X) (G.obj X) (H.obj X)).inv :=
  (rfl)

end HorizontalCompose

/-- Transport a 1-morphism along equalities of its endpoints. -/
abbrev castHom {x x' y y' : B} (hx : x = x') (hy : y = y') (m : x ⟶ y) : x' ⟶ y' :=
  match hx, hy with | rfl, rfl => m

/-- Endpoint transport along reflexivity is the identity. -/
theorem castHom_rfl {x y : B} (m : x ⟶ y) : castHom rfl rfl m = m := rfl

/-- Endpoint transport preserves heterogeneous equality. -/
theorem castHom_heq {x x' y y' : B} (hx : x = x') (hy : y = y') (m : x ⟶ y) :
    castHom hx hy m ≍ m := by
  subst hx hy
  rfl

/-- Endpoint transport preserves identities. -/
theorem castHom_id {x x' : B} (hx : x = x') : castHom hx hx (𝟙 x) = 𝟙 x' := by
  subst hx
  rfl

/-- Endpoint transport preserves composition. -/
theorem castHom_comp {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z')
    (m : x ⟶ y) (n : y ⟶ z) :
    castHom hx hz (m ≫ n) = castHom hx hy m ≫ castHom hy hz n := by
  subst hx hy hz
  rfl

/-- Transport a 2-cell along equalities of its objects. -/
abbrev castHom₂ {x x' y y' : B} (hx : x = x') (hy : y = y') {m n : x ⟶ y}
    (η : m ⟶ n) : castHom hx hy m ⟶ castHom hx hy n :=
  match hx, hy with | rfl, rfl => η

/-- Endpoint transport along reflexivity is the identity. -/
theorem castHom₂_rfl {x y : B} {m n : x ⟶ y} (η : m ⟶ n) :
    castHom₂ rfl rfl η = η := rfl

/-- Endpoint transport preserves heterogeneous equality. -/
theorem castHom₂_heq {x x' y y' : B} (hx : x = x') (hy : y = y')
    {m n : x ⟶ y} (η : m ⟶ n) : castHom₂ hx hy η ≍ η := by
  subst hx hy
  rfl

/-- Endpoint transport preserves identities. -/
theorem castHom₂_id {x x' y y' : B} (hx : x = x') (hy : y = y') (m : x ⟶ y) :
    castHom₂ hx hy (𝟙 m) = 𝟙 (castHom hx hy m) := by
  subst hx hy
  rfl

/-- Endpoint transport preserves composition. -/
theorem castHom₂_comp {x x' y y' : B} (hx : x = x') (hy : y = y')
    {m n p : x ⟶ y} (η : m ⟶ n) (θ : n ⟶ p) :
    castHom₂ hx hy (η ≫ θ) = castHom₂ hx hy η ≫ castHom₂ hx hy θ := by
  subst hx hy
  rfl

/-- Endpoint transport commutes with left whiskering. -/
theorem castHom₂_whiskerLeft {x x' y y' z z' : B} (hx : x = x') (hy : y = y')
    (hz : z = z') (m : x ⟶ y) {n n' : y ⟶ z} (η : n ⟶ n') :
    castHom₂ hx hz (m ◁ η) =
      eqToHom (castHom_comp hx hy hz m n) ≫ castHom hx hy m ◁ castHom₂ hy hz η ≫
        eqToHom (castHom_comp hx hy hz m n').symm := by
  subst hx hy hz
  simp

/-- Endpoint transport commutes with right whiskering. -/
theorem castHom₂_whiskerRight {x x' y y' z z' : B} (hx : x = x') (hy : y = y')
    (hz : z = z') {m m' : x ⟶ y} (η : m ⟶ m') (n : y ⟶ z) :
    castHom₂ hx hz (η ▷ n) =
      eqToHom (castHom_comp hx hy hz m n) ≫ castHom₂ hx hy η ▷ castHom hy hz n ≫
        eqToHom (castHom_comp hx hy hz m' n).symm := by
  subst hx hy hz
  simp

/-- Endpoint transport preserves the left unitor. -/
theorem castHom₂_left_unitor {x x' y y' : B} (hx : x = x') (hy : y = y') (m : x ⟶ y) :
    castHom₂ hx hy (λ_ m).hom =
      eqToHom (by rw [castHom_comp hx hx hy, castHom_id hx]) ≫ (λ_ (castHom hx hy m)).hom := by
  subst hx hy
  simp

/-- Endpoint transport preserves the right unitor. -/
theorem castHom₂_right_unitor {x x' y y' : B} (hx : x = x') (hy : y = y') (m : x ⟶ y) :
    castHom₂ hx hy (ρ_ m).hom =
      eqToHom (by rw [castHom_comp hx hy hy, castHom_id hy]) ≫ (ρ_ (castHom hx hy m)).hom := by
  subst hx hy
  simp

/-- Endpoint transport preserves the associator. -/
theorem castHom₂_associator {x x' y y' z z' w w' : B}
    (hx : x = x') (hy : y = y') (hz : z = z') (hw : w = w')
    (m : x ⟶ y) (n : y ⟶ z) (p : z ⟶ w) :
    castHom₂ hx hw (α_ m n p).hom =
      eqToHom (by simp only [castHom_comp hx hz hw, castHom_comp hx hy hz]) ≫
        (α_ (castHom hx hy m) (castHom hy hz n) (castHom hz hw p)).hom ≫
        eqToHom (by simp only [castHom_comp hx hy hw, castHom_comp hy hz hw]) := by
  subst hx hy hz hw
  simp

/-- Double whiskering in a bicategory respects equalities of `1`-cells and heterogeneous
equality of `2`-cells. -/
theorem whiskerLeft_whiskerRight_heq {a b c d : B}
    {l₁ l₂ : a ⟶ b} {u₁ v₁ u₂ v₂ : b ⟶ c} {r₁ r₂ : c ⟶ d}
    {α₁ : u₁ ⟶ v₁} {α₂ : u₂ ⟶ v₂}
    (hl : l₁ = l₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hα : α₁ ≍ α₂) (hr : r₁ = r₂) :
    (l₁ ◁ α₁) ▷ r₁ ≍ (l₂ ◁ α₂) ▷ r₂ := by
  subst hl hu hv hr
  obtain rfl := eq_of_heq hα
  rfl

/-- Transporting the unitor comparison for `u` to a comparison from `v ≫ 𝟙 b` to `𝟙 a ≫ w`
inserts the isomorphism induced by `v = w` between the two unitors. -/
lemma cast_rightUnitor_trans_leftUnitor_symm {a b : B} {u v w : a ⟶ b}
    (hv : u = v) (hw : u = w) :
    cast (by subst hv hw; rfl) (ρ_ u ≪≫ (λ_ u).symm) =
      ρ_ v ≪≫ eqToIso (hv.symm.trans hw) ≪≫ (λ_ w).symm := by
  subst hv hw
  simp

/-- The isomorphisms `ρ_ X ≪≫ (λ_ X).symm : X ≫ 𝟙 b ≅ 𝟙 a ≫ X` are natural in `X`. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality {a b : B} {X Y : a ⟶ b} (Θ : X ⟶ Y) :
    Θ ▷ 𝟙 b ≫ (ρ_ Y ≪≫ (λ_ Y).symm).hom = (ρ_ X ≪≫ (λ_ X).symm).hom ≫ 𝟙 a ◁ Θ := by
  simp

/-- The unit condition of a strong transformation with identity components and naturality
isomorphisms `ρ_ ≪≫ (λ_).symm`, for unit comparisons `e` and `e'` that are identities. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_id {a : B} (e e' : 𝟙 a ⟶ 𝟙 a)
    (he : e = 𝟙 _) (he' : e' = 𝟙 _) :
    (ρ_ (𝟙 a) ≪≫ (λ_ (𝟙 a)).symm).hom ≫ 𝟙 a ◁ e =
      e' ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  subst he he'
  simp [unitors_equal]

/-- The composition condition of a strong transformation with identity components and
naturality isomorphisms `ρ_ ≪≫ (λ_).symm`, for composition comparisons `e` and `e'` that are
identities. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_comp {a b c : B} (u : a ⟶ b) (v : b ⟶ c)
    (e e' : u ≫ v ⟶ u ≫ v) (he : e = 𝟙 _) (he' : e' = 𝟙 _) :
    (ρ_ (u ≫ v) ≪≫ (λ_ (u ≫ v)).symm).hom ≫ 𝟙 a ◁ e =
      e' ▷ 𝟙 c ≫ (α_ u v (𝟙 c)).hom ≫ u ◁ (ρ_ v ≪≫ (λ_ v).symm).hom ≫ (α_ u (𝟙 b) v).inv ≫
        (ρ_ u ≪≫ (λ_ u).symm).hom ▷ v ≫ (α_ (𝟙 a) u v).hom := by
  subst he he'
  simp

/-- The isomorphisms `ρ_ ≪≫ (λ_).symm` are compatible with a `2`-morphism
`N : X ≫ v ⟶ u ≫ Y` whiskered by identities: this is the naturality condition of the
modification with these components between whiskerings by strong transformations with
identity components. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_whisker {a b a' b' : B} (X : a ⟶ b)
    (Y : a' ⟶ b') (u : a ⟶ a') (v : b ⟶ b') (N : X ≫ v ⟶ u ≫ Y) :
    X ◁ (ρ_ v ≪≫ (λ_ v).symm).hom ≫ ((α_ _ _ _).inv ≫ (ρ_ X ≪≫ (λ_ X).symm).hom ▷ v ≫
        (α_ _ _ _).hom ≫ 𝟙 a ◁ N ≫ (α_ _ _ _).inv) =
      ((α_ _ _ _).inv ≫ N ▷ 𝟙 b' ≫ (α_ _ _ _).hom ≫ u ◁ (ρ_ Y ≪≫ (λ_ Y).symm).hom ≫
        (α_ _ _ _).inv) ≫ (ρ_ u ≪≫ (λ_ u).symm).hom ▷ Y := by
  simp

/-- The isomorphisms `ρ_ ≪≫ (λ_).symm` are compatible with `(λ_ (𝟙 _)).inv`: this is the
naturality condition of the modification `𝟙 _ ≅ τ ≫ σ` with components `(λ_ (𝟙 _)).symm`, for
strong transformations `τ` and `σ` with identity components. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv {a b : B} (X : a ⟶ b) :
    X ◁ (λ_ (𝟙 b)).inv ≫ ((α_ _ _ _).inv ≫ (ρ_ X ≪≫ (λ_ X).symm).hom ▷ 𝟙 b ≫
        (α_ _ _ _).hom ≫ 𝟙 a ◁ (ρ_ X ≪≫ (λ_ X).symm).hom ≫ (α_ _ _ _).inv) =
      (ρ_ X ≪≫ (λ_ X).symm).hom ≫ (λ_ (𝟙 a)).inv ▷ X := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  bicategory

/-- The isomorphisms `ρ_ ≪≫ (λ_).symm` are compatible with `(λ_ (𝟙 _)).hom`: this is the
naturality condition of the modification `σ ≫ τ ≅ 𝟙 _` with components `λ_ (𝟙 _)`, for
strong transformations `τ` and `σ` with identity components. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor {a b : B} (X : a ⟶ b) :
    X ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ X ≪≫ (λ_ X).symm).hom =
      ((α_ _ _ _).inv ≫ (ρ_ X ≪≫ (λ_ X).symm).hom ▷ 𝟙 b ≫
        (α_ _ _ _).hom ≫ 𝟙 a ◁ (ρ_ X ≪≫ (λ_ X).symm).hom ≫ (α_ _ _ _).inv) ≫
        (λ_ (𝟙 a)).hom ▷ X := by
  simp

/-- The isomorphisms `ρ_ ≪≫ (λ_).symm` are compatible with pastings of squares: if the
`2`-morphisms `s₁` and `s₂` of two vertically adjacent squares paste to `s`, along `cl` and `cr`,
then the same holds with `cl` and `cr` preceded by right unitors, and with `s` whiskered as in the
naturality isomorphism of a composite with a strong transformation with identity components. -/
lemma rightUnitor_trans_leftUnitor_symm_naturality_pasting {X₁ Y₁ X₂ Y₂ X₃ Y₃ : B}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₃} {r : Y₁ ⟶ Y₃} {l₁ : X₁ ⟶ X₂} {l₂ : X₂ ⟶ X₃} {r₁ : Y₁ ⟶ Y₂}
    {r₂ : Y₂ ⟶ Y₃} {b : X₃ ⟶ Y₃} {m : X₂ ⟶ Y₂} (s : t ≫ r ⟶ l ≫ b) (s₁ : t ≫ r₁ ⟶ l₁ ≫ m)
    (s₂ : m ≫ r₂ ⟶ l₂ ≫ b) (cl : l ⟶ l₁ ≫ l₂) (cr : r ⟶ r₁ ≫ r₂)
    (hs : s ≫ cl ▷ b = t ◁ cr ≫ (α_ _ _ _).inv ≫ s₁ ▷ r₂ ≫
      (α_ _ _ _).hom ≫ l₁ ◁ s₂ ≫ (α_ _ _ _).inv) :
    t ◁ ((ρ_ r).hom ≫ cr) ≫ (α_ _ _ _).inv ≫ s₁ ▷ r₂ ≫ (α_ _ _ _).hom ≫
        l₁ ◁ s₂ ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ s ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫ l ◁ (ρ_ b ≪≫ (λ_ b).symm).hom ≫
        (α_ _ _ _).inv) ≫ ((ρ_ l).hom ≫ cl) ▷ b := by
  simp only [whiskerLeft_comp, Category.assoc, ← hs]
  simp

/-- Left whiskering respects heterogeneous equality, including equal object boundaries. -/
theorem whiskerLeft_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ h₁ : b₁ ⟶ c₁} {g₂ h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : g₁ ⟶ h₁} {α₂ : g₂ ⟶ h₂} (hα : HEq α₁ α₂) :
    HEq (f₁ ◁ α₁) (f₂ ◁ α₂) := by
  subst ha hb hc
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hα
  rfl

/-- Right whiskering respects heterogeneous equality, including equal object boundaries. -/
theorem whiskerRight_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂} {h₁ : b₁ ⟶ c₁} {h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) :
    HEq (α₁ ▷ h₁) (α₂ ▷ h₂) := by
  subst ha hb hc
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hα
  rfl

/-- Left unitor homs respect heterogeneous equality of arrows and equal object boundaries. -/
theorem leftUnitor_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (λ_ f₁).hom (λ_ f₂).hom := by
  subst ha hb
  cases eq_of_heq hf
  rfl

/-- Right unitor homs respect heterogeneous equality of arrows and equal object boundaries. -/
theorem rightUnitor_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (ρ_ f₁).hom (ρ_ f₂).hom := by
  subst ha hb
  cases eq_of_heq hf
  rfl

/-- Associator homs respect heterogeneous equality of arrows and equal object boundaries. -/
theorem associator_hom_heq {X : Type*} [Bicategory X]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂}
    {h₁ : c₁ ⟶ d₁} {h₂ : c₂ ⟶ d₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂) :
    HEq (α_ f₁ g₁ h₁).hom (α_ f₂ g₂ h₂).hom := by
  subst ha hb hc hd
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  rfl

/-- Hom-types of `2`-cells are equal when their object endpoints and bounding `1`-cells agree
heterogeneously. -/
theorem hom_type_eq_of_heq {C : Type*} [Bicategory C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    {g₁ : a₁ ⟶ b₁} {g₂ : a₂ ⟶ b₂} (hg : HEq g₁ g₂) :
    (f₁ ⟶ g₁) = (f₂ ⟶ g₂) := by
  subst ha hb; cases hf; cases hg; rfl

/-- Casting an identity `2`-cell across heterogeneously equal `1`-cell boundaries yields the
corresponding identity `2`-cell. -/
theorem cast_id_of_heq {C : Type*} [Bicategory C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂)
    (hh : (f₁ ⟶ f₁) = (f₂ ⟶ f₂)) :
    cast hh (𝟙 f₁) = 𝟙 f₂ := by
  subst ha hb; cases hf; rfl

/-- Casting a vertical composite of `2`-cells across heterogeneously equal `1`-cell boundaries
distributes over composition. -/
theorem cast_comp_of_heq {C : Type*} [Bicategory C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ g₁ k₁ : a₁ ⟶ b₁} {f₂ g₂ k₂ : a₂ ⟶ b₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂)
    (h₁ : (f₁ ⟶ g₁) = (f₂ ⟶ g₂)) (h₂ : (g₁ ⟶ k₁) = (g₂ ⟶ k₂))
    (h₃ : (f₁ ⟶ k₁) = (f₂ ⟶ k₂)) (α' : f₁ ⟶ g₁) (β' : g₁ ⟶ k₁) :
    cast h₃ (α' ≫ β') = cast h₁ α' ≫ cast h₂ β' := by
  subst ha hb; cases hf; cases hg; cases hk; rfl

/-- Identities of heterogeneously equal 1-morphisms are heterogeneously equal. -/
theorem id₂_heq {C : Type*} [Bicategory C] {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) : HEq (𝟙 f₁) (𝟙 f₂) := by
  exact heq_of_cast_eq (hom_type_eq_of_heq ha hb hf hf) (cast_id_of_heq ha hb hf _)

/-- Vertical composition respects heterogeneous equality of boundaries and factors. -/
theorem comp₂_heq {C : Type*} [Bicategory C] {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ h₁ : a₁ ⟶ b₁} {f₂ g₂ h₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (hh : HEq h₁ h₂) {η₁ : f₁ ⟶ g₁}
    {η₂ : f₂ ⟶ g₂} {θ₁ : g₁ ⟶ h₁} {θ₂ : g₂ ⟶ h₂} (hη : HEq η₁ η₂) (hθ : HEq θ₁ θ₂) :
    HEq (η₁ ≫ θ₁) (η₂ ≫ θ₂) := by
  exact heq_of_cast_eq (hom_type_eq_of_heq ha hb hf hh)
    ((cast_comp_of_heq ha hb hf hg hh (hom_type_eq_of_heq ha hb hf hg)
      (hom_type_eq_of_heq ha hb hg hh) _ η₁ θ₁).trans
      (congrArg₂ (· ≫ ·) (cast_eq_iff_heq.2 hη) (cast_eq_iff_heq.2 hθ)))

/-- Composition of `1`-morphisms respects heterogeneous equality of their boundaries
and factors. This applies without strict associativity of the bicategory. -/
theorem comp_heq {C : Type*} [Bicategory C] {X Y Z X' Y' Z' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

/-- Flanking isomorphisms with unitors respects heterogeneous equality at either endpoint. -/
theorem rightUnitor_trans_iso_trans_leftUnitor_symm_congr_heq
    {C : Type*} [Bicategory C] {a b : C} {S₁ S₂ T₁ T₂ : a ⟶ b}
    (hS : S₁ = S₂) (hT : T₁ = T₂) {σ₁ : S₁ ≅ T₁} {σ₂ : S₂ ≅ T₂}
    (hσ : HEq σ₁ σ₂) :
    HEq (ρ_ S₁ ≪≫ σ₁ ≪≫ (λ_ T₁).symm) (ρ_ S₂ ≪≫ σ₂ ≪≫ (λ_ T₂).symm) := by
  subst hS hT
  cases eq_of_heq hσ
  rfl

section pasteIso

variable {K M₀ M₁ M₀' M₁' R R' : B} {a₀ : K ⟶ M₀} {a₁ : K ⟶ M₁} {r₀ : M₀ ⟶ R} {r₁ : M₁ ⟶ R}
  {r₀' : M₀' ⟶ R'} {r₁' : M₁' ⟶ R'} (e : a₀ ≫ r₀ ≅ a₁ ≫ r₁) {a : M₀ ⟶ M₀'} {a' : M₁ ⟶ M₁'}
  {b : R ⟶ R'} (κ₀ : r₀ ≫ b ≅ a ≫ r₀') (κ₁ : r₁ ≫ b ≅ a' ≫ r₁')

/-- An invertible `2`-cell `e : a₀ ≫ r₀ ≅ a₁ ≫ r₁` followed by `b : R ⟶ R'`, and pasted with
invertible `2`-cells `κ₀` and `κ₁` which commute `b` past `r₀` and `r₁`. -/
def pasteIso : (a₀ ≫ a) ≫ r₀' ≅ (a₁ ≫ a') ≫ r₁' :=
  α_ a₀ a r₀' ≪≫ whiskerLeftIso a₀ κ₀.symm ≪≫ (α_ a₀ r₀ b).symm ≪≫ whiskerRightIso e b ≪≫
    α_ a₁ r₁ b ≪≫ whiskerLeftIso a₁ κ₁ ≪≫ (α_ a₁ a' r₁').symm

/-- The `2`-cell of `pasteIso e κ₀ κ₁` as a composite of whiskerings. This is not a `simp` lemma, so
that `simp` can evaluate the components of `pasteIso` between strong transformations
(`CategoryTheory.Pseudofunctor.StrongTrans.pasteIso_hom_as_app_toNatTrans_app`). -/
lemma pasteIso_hom :
    (pasteIso e κ₀ κ₁).hom = (α_ a₀ a r₀').hom ≫ a₀ ◁ κ₀.inv ≫ (α_ a₀ r₀ b).inv ≫ e.hom ▷ b ≫
      (α_ a₁ r₁ b).hom ≫ a₁ ◁ κ₁.hom ≫ (α_ a₁ a' r₁').inv := by
  simp [pasteIso]

/-- The inverse of `pasteIso e κ₀ κ₁` is the pasting of the inverse of `e` with `κ₁` and `κ₀`. -/
@[simp]
lemma pasteIso_symm : (pasteIso e κ₀ κ₁).symm = pasteIso e.symm κ₁ κ₀ := by
  ext
  simp [pasteIso]

end pasteIso

/-- Whiskered identity comparisons disappear around a 2-cell `X ≫ g ⟶ f ≫ Z`. -/
theorem whiskerRight_comp_comp_whiskerLeft_eq {a b c d : B} {g : b ⟶ d} {f : a ⟶ c}
    {X : a ⟶ b} {Z : c ⟶ d} {φ₁ : X ⟶ X} {φ₂ : Z ⟶ Z} (γ : X ≫ g ⟶ f ≫ Z)
    (h₁ : φ₁ = 𝟙 X) (h₂ : φ₂ = 𝟙 Z) : φ₁ ▷ g ≫ γ ≫ f ◁ φ₂ = γ := by
  -- The comparisons `φ₁`, `φ₂` are arguments, with hypotheses that they are identities, so that
  -- the lemma applies by unification when the boundaries agree with `X`, `Z` only after
  -- unfolding definitions; there `simp` cannot rewrite `𝟙 _ ▷ g` and `f ◁ 𝟙 _`.
  subst h₁ h₂
  simp

/-- Whiskered identity comparisons disappear around a 2-cell `f ≫ X ⟶ Y ≫ g`. -/
theorem whiskerLeft_comp_comp_whiskerRight_eq {a b c d : B} {f : a ⟶ b} {g : c ⟶ d}
    {X : b ⟶ d} {Y : a ⟶ c} {φ₁ : X ⟶ X} {φ₂ : Y ⟶ Y} (γ : f ≫ X ⟶ Y ≫ g)
    (h₁ : φ₁ = 𝟙 X) (h₂ : φ₂ = 𝟙 Y) : f ◁ φ₁ ≫ γ ≫ φ₂ ▷ g = γ := by
  -- As for `whiskerRight_comp_comp_whiskerLeft_eq`, the comparisons are arguments so that the
  -- lemma applies by unification.
  subst h₁ h₂
  simp

/-- An isomorphism `e : f ≫ g' ≅ k`, composed with an equality `g = g'` whiskered by `f`, is `e`
regarded as an isomorphism `f ≫ g ≅ k`. -/
lemma whiskerLeftIso_eqToIso_trans {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (h : g = g') {k : a ⟶ c}
    {e : f ≫ g' ≅ k} {e' : f ≫ g ≅ k} (he : HEq e e') :
    whiskerLeftIso f (eqToIso h) ≪≫ e = e' := by
  subst h
  obtain rfl := eq_of_heq he
  ext
  simp

/-- The pasting of three squares which commute up to isomorphism: the squares `i : v' ≫ q ≅ u ≫ v₁`
and `j : v₁ ≫ r ≅ r' ≫ v₂` are pasted along `v₁`, and the result with
`e : π' ≫ b ≅ q ≫ r ≫ w` along `q ≫ r`. -/
def pasteThreeSquaresIso {V' X' H' V₁ X₁ V₂ X₂ K : B} {v' : V' ⟶ X'} {π' : X' ⟶ H'} {b : H' ⟶ K}
    {q : X' ⟶ X₁} {r : X₁ ⟶ X₂} {w : X₂ ⟶ K} {u : V' ⟶ V₁} {v₁ : V₁ ⟶ X₁} {r' : V₁ ⟶ V₂}
    {v₂ : V₂ ⟶ X₂} (e : π' ≫ b ≅ q ≫ r ≫ w) (i : v' ≫ q ≅ u ≫ v₁) (j : v₁ ≫ r ≅ r' ≫ v₂) :
    (v' ≫ π') ≫ b ≅ u ≫ r' ≫ v₂ ≫ w :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso j w ≪≫ α_ _ _ _)

/-- The 2-cell of `pasteThreeSquaresIso`, as a composite of whiskered 2-cells and associators. -/
lemma pasteThreeSquaresIso_hom {V' X' H' V₁ X₁ V₂ X₂ K : B} {v' : V' ⟶ X'} {π' : X' ⟶ H'}
    {b : H' ⟶ K} {q : X' ⟶ X₁} {r : X₁ ⟶ X₂} {w : X₂ ⟶ K} {u : V' ⟶ V₁} {v₁ : V₁ ⟶ X₁}
    {r' : V₁ ⟶ V₂} {v₂ : V₂ ⟶ X₂} (e : π' ≫ b ≅ q ≫ r ≫ w) (i : v' ≫ q ≅ u ≫ v₁)
    (j : v₁ ≫ r ≅ r' ≫ v₂) :
    (pasteThreeSquaresIso e i j).hom = (α_ _ _ _).hom ≫ v' ◁ e.hom ≫ (α_ _ _ _).inv ≫
      i.hom ▷ (r ≫ w) ≫ (α_ _ _ _).hom ≫ u ◁ ((α_ _ _ _).inv ≫ j.hom ▷ w ≫ (α_ _ _ _).hom) :=
  (rfl)

/-- If isomorphisms `e₁ : φ ≫ p ≅ ψ ≫ p` and `e₂ : φ ≫ q ≅ ψ ≫ q` are compatible with a `2`-cell
`γ : p ≫ α ⟶ q ≫ β`, then so are their inverses. -/
lemma whiskerRight_inv_comp_eq_of_whiskerRight_hom_comp_eq {a b c d e : B} {φ ψ : a ⟶ b}
    {p : b ⟶ c} {q : b ⟶ d} {α : c ⟶ e} {β : d ⟶ e} (γ : p ≫ α ⟶ q ≫ β)
    (e₁ : φ ≫ p ≅ ψ ≫ p) (e₂ : φ ≫ q ≅ ψ ≫ q)
    (w : e₁.hom ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ γ ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ γ ≫ (α_ _ _ _).inv ≫ e₂.hom ▷ β) :
    e₁.inv ▷ α ≫ (α_ _ _ _).hom ≫ φ ◁ γ ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ ψ ◁ γ ≫ (α_ _ _ _).inv ≫ e₂.inv ▷ β := by
  rw [← cancel_epi (e₁.hom ▷ α), ← cancel_mono (e₂.hom ▷ β)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
  exact w.symm

end CategoryTheory.Bicategory

namespace CategoryTheory.Iso

open Bicategory

/-- Transporting left whiskering along an isomorphism `e : i ≅ 𝟙 a` reduces to left unitors. -/
theorem inv_whiskerRight_whiskerLeft_eq_leftUnitor {B : Type*} [Bicategory B] {a d : B}
    {i : a ⟶ a} (e : i ≅ 𝟙 a) {x y : a ⟶ d} (θ : x ⟶ y) :
    e.inv ▷ x ≫ i ◁ θ ≫ e.hom ▷ y =
      (λ_ x).hom ≫ θ ≫ (λ_ y).inv := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id]
  bicategory

/-- Transporting right whiskering along an isomorphism `e : i ≅ 𝟙 d` reduces to right unitors. -/
theorem whiskerLeft_inv_whiskerRight_eq_rightUnitor {B : Type*} [Bicategory B] {a d : B}
    {i : d ⟶ d} (e : i ≅ 𝟙 d) {x y : a ⟶ d} (θ : x ⟶ y) :
    x ◁ e.inv ≫ θ ▷ i ≫ y ◁ e.hom =
      (ρ_ x).hom ≫ θ ≫ (ρ_ y).inv := by
  rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.inv_hom_id]
  bicategory

end CategoryTheory.Iso
