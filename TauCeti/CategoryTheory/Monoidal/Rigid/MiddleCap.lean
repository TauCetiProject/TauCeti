/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Cups and caps in the middle of a tensor product

An exact pairing `(X, Y)` in a monoidal category has a coevaluation `η : 𝟙 ⟶ X ⊗ Y` and an
evaluation `ε : Y ⊗ X ⟶ 𝟙`. This file inserts them between two further objects `A` and `B`:

* the middle cap `(A ⊗ Y) ⊗ (X ⊗ B) ⟶ A ⊗ B` applies `ε` to the two inner factors;
* the middle cup `A ⊗ B ⟶ (A ⊗ X) ⊗ (Y ⊗ B)` creates two inner factors by `η`.

Both are natural in `A` and `B`. When `(Y, X)` is an exact pairing as well, a morphism `f ⊗ g`
between a middle cup and a middle cap can be computed in two cases: if `f` is the identity on the
inner factor, the composite is a tensor product with a partial trace of `g`; if `f` is a cap
followed by a cup, the zigzag identities replace the composite by `g` itself. Together they compute
the composite when `f` and `g` satisfy a recursion of the kind satisfied by the Jones–Wenzl
projections.

## Main definitions

* `CategoryTheory.ExactPairing.capMid X Y A B`: the middle cap.
* `CategoryTheory.ExactPairing.cupMid X Y A B`: the middle cup.

## Main results

* `CategoryTheory.ExactPairing.capMid_naturality`,
  `CategoryTheory.ExactPairing.cupMid_naturality`: naturality in the outer factors.
* `CategoryTheory.ExactPairing.cupMid_comp_whiskerRight_tensorHom_comp_capMid`,
  `CategoryTheory.ExactPairing.cupMid_comp_capCup_tensorHom_comp_capMid`: the two composites above.
* `CategoryTheory.ExactPairing.cupMid_comp_tensorHom_comp_capMid_of_recursion`: the composite for
  two morphisms given by a recursion.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ExactPairing
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section
variable (X Y A B : C) [ExactPairing X Y]

/-- The **middle cap** `(A ⊗ Y) ⊗ (X ⊗ B) ⟶ A ⊗ B` of an exact pairing `(X, Y)`: the evaluation
`Y ⊗ X ⟶ 𝟙` applied to the two inner factors. -/
def capMid : (A ⊗ Y) ⊗ (X ⊗ B) ⟶ A ⊗ B :=
  (α_ A Y (X ⊗ B)).hom ≫ A ◁ ((α_ Y X B).inv ≫ ε_ X Y ▷ B ≫ (λ_ B).hom)

/-- The **middle cup** `A ⊗ B ⟶ (A ⊗ X) ⊗ (Y ⊗ B)` of an exact pairing `(X, Y)`: the coevaluation
`𝟙 ⟶ X ⊗ Y` inserted between `A` and `B`. -/
def cupMid : A ⊗ B ⟶ (A ⊗ X) ⊗ (Y ⊗ B) :=
  A ◁ ((λ_ B).inv ≫ η_ X Y ▷ B ≫ (α_ X Y B).hom) ≫ (α_ A X (Y ⊗ B)).inv

theorem capMid_def : capMid X Y A B =
    (α_ A Y (X ⊗ B)).hom ≫ A ◁ ((α_ Y X B).inv ≫ ε_ X Y ▷ B ≫ (λ_ B).hom) := (rfl)

theorem cupMid_def : cupMid X Y A B =
    A ◁ ((λ_ B).inv ≫ η_ X Y ▷ B ≫ (α_ X Y B).hom) ≫ (α_ A X (Y ⊗ B)).inv := (rfl)
end

variable {X Y A A' B B' : C}

/-- The middle cap is natural in the outer factors. -/
@[reassoc]
theorem capMid_naturality [ExactPairing X Y] (x : A ⟶ A') (y : B ⟶ B') :
    ((x ▷ Y) ⊗ₘ (X ◁ y)) ≫ capMid X Y A' B' = capMid X Y A B ≫ (x ⊗ₘ y) := by
  calc _ = 𝟙 _ ⊗≫ x ▷ (Y ⊗ X ⊗ B) ⊗≫ A' ◁ ((Y ⊗ X) ◁ y ≫ ε_ X Y ▷ B') ⊗≫ 𝟙 _ := by
        simp only [capMid_def, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (x ▷ ((Y ⊗ X) ⊗ B) ≫ A' ◁ (ε_ X Y ▷ B)) ⊗≫ A' ◁ y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [capMid_def, tensorHom_def]; monoidal

/-- The middle cup is natural in the outer factors. -/
@[reassoc]
theorem cupMid_naturality [ExactPairing X Y] (x : A ⟶ A') (y : B ⟶ B') :
    cupMid X Y A B ≫ ((x ▷ X) ⊗ₘ (Y ◁ y)) = (x ⊗ₘ y) ≫ cupMid X Y A' B' := by
  calc _ = 𝟙 _ ⊗≫ (A ◁ (η_ X Y ▷ B) ≫ x ▷ ((X ⊗ Y) ⊗ B)) ⊗≫ A' ◁ ((X ⊗ Y) ◁ y) ⊗≫ 𝟙 _ := by
        simp only [cupMid_def, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ x ▷ B ⊗≫ A' ◁ (η_ X Y ▷ B ≫ (X ⊗ Y) ◁ y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [cupMid_def, tensorHom_def]; monoidal

variable [ExactPairing X Y] [ExactPairing Y X]

/-- Between a middle cup and a middle cap, a morphism `x ▷ X ⊗ g` becomes the tensor product of `x`
with the partial trace of `g` over the inner factor. -/
@[reassoc]
theorem cupMid_comp_whiskerRight_tensorHom_comp_capMid (x : A ⟶ A') (g : Y ⊗ B ⟶ Y ⊗ B') :
    cupMid X Y A B ≫ ((x ▷ X) ⊗ₘ g) ≫ capMid Y X A' B' =
      x ⊗ₘ ((λ_ B).inv ≫ η_ X Y ▷ B ≫ (α_ X Y B).hom ≫ X ◁ g ≫ (α_ X Y B').inv ≫ ε_ Y X ▷ B' ≫
        (λ_ B').hom) := by
  have h : ((x ▷ X) ⊗ₘ g) = (x ▷ X ⊗ₘ Y ◁ 𝟙 B) ≫ (A' ⊗ X) ◁ g := by simp [tensorHom_def]
  rw [h, Category.assoc, ← Category.assoc, cupMid_naturality]
  simp only [capMid_def, cupMid_def, tensorHom_def]
  monoidal

omit [ExactPairing Y X] in
/-- The zigzag identity for `Y`, with a further factor `B` on the right: a coevaluation created
between `Y` and `B`, followed by the evaluation of its first factor with `Y`. -/
@[reassoc]
theorem whiskerLeft_coevaluation_comp_evaluation_whiskerRight (B : C) :
    Y ◁ ((λ_ B).inv ≫ η_ X Y ▷ B ≫ (α_ X Y B).hom) ≫ (α_ Y X (Y ⊗ B)).inv ≫
      ε_ X Y ▷ (Y ⊗ B) = (λ_ (Y ⊗ B)).inv := by
  calc _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [ExactPairing X Y] in
/-- The zigzag identity for `Y`, with a further factor `B` on the right: a coevaluation created to
the left of `Y`, followed by the evaluation of its second factor with `Y`. -/
@[reassoc]
theorem coevaluation_whiskerRight_comp_whiskerLeft_evaluation (B : C) :
    η_ Y X ▷ (Y ⊗ B) ≫ (α_ Y X (Y ⊗ B)).hom ≫ Y ◁ ((α_ X Y B).inv ≫ ε_ Y X ▷ B ≫ (λ_ B).hom) =
      (λ_ (Y ⊗ B)).hom := by
  calc _ = 𝟙 _ ⊗≫ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Between a middle cup and a middle cap, the morphism `(A ◁ (ε ≫ η)) ⊗ g` straightens to `g`, by
the zigzag identities. -/
@[reassoc]
theorem cupMid_comp_capCup_tensorHom_comp_capMid (g : Y ⊗ B ⟶ Y ⊗ B') :
    cupMid X Y (A ⊗ Y) B ≫
        (((α_ A Y X).hom ≫ A ◁ (ε_ X Y ≫ η_ Y X) ≫ (α_ A Y X).inv) ⊗ₘ g) ≫
      capMid Y X (A ⊗ Y) B' = (α_ A Y B).hom ≫ A ◁ g ≫ (α_ A Y B').inv := by
  calc _ = (α_ A Y B).hom ≫ A ◁ ((Y ◁ ((λ_ B).inv ≫ η_ X Y ▷ B ≫ (α_ X Y B).hom) ≫
        (α_ Y X (Y ⊗ B)).inv ≫ ε_ X Y ▷ (Y ⊗ B)) ≫ (η_ Y X ▷ (Y ⊗ B) ≫ (Y ⊗ X) ◁ g) ≫
          (α_ Y X (Y ⊗ B')).hom ≫ Y ◁ ((α_ X Y B').inv ≫ ε_ Y X ▷ B' ≫ (λ_ B').hom)) ≫
            (α_ A Y B').inv := by simp only [capMid_def, cupMid_def, tensorHom_def]; monoidal
    _ = _ := by
        rw [whiskerLeft_coevaluation_comp_evaluation_whiskerRight, ← whisker_exchange,
          Category.assoc, coevaluation_whiskerRight_comp_whiskerLeft_evaluation]
        monoidal

/-- The composite of `cupMid_comp_capCup_tensorHom_comp_capMid`, with `p` on both sides. -/
private theorem cupMid_comp_sandwich_tensorHom_comp_capMid (p : A ⊗ Y ⟶ A ⊗ Y)
    (g : Y ⊗ B ⟶ Y ⊗ B') :
    cupMid X Y (A ⊗ Y) B ≫ ((p ▷ X ≫ ((α_ A Y X).hom ≫
      A ◁ (ε_ X Y ≫ η_ Y X) ≫ (α_ A Y X).inv) ≫ p ▷ X) ⊗ₘ g) ≫ capMid Y X (A ⊗ Y) B' =
      p ▷ B ≫ ((α_ A Y B).hom ≫ A ◁ g ≫ (α_ A Y B').inv) ≫ p ▷ B' := by
  have split : ((p ▷ X ≫ ((α_ A Y X).hom ≫ A ◁ (ε_ X Y ≫ η_ Y X) ≫
      (α_ A Y X).inv) ≫ p ▷ X) ⊗ₘ g) = (p ▷ X ⊗ₘ Y ◁ 𝟙 B) ≫ (((α_ A Y X).hom ≫
        A ◁ (ε_ X Y ≫ η_ Y X) ≫ (α_ A Y X).inv) ⊗ₘ g) ≫ (p ▷ X ⊗ₘ Y ◁ 𝟙 B') := by
    simp only [tensorHom_comp_tensorHom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  rw [split, ← cupMid_comp_capCup_tensorHom_comp_capMid (X := X) (A := A) g]
  simp only [Category.assoc]
  rw [capMid_naturality, cupMid_naturality_assoc, tensorHom_id, tensorHom_id]

/-- **Two recursions between a middle cup and a middle cap.** Let `p` be an idempotent
endomorphism of `A ⊗ V` and `q` an endomorphism of `V ⊗ B`, where `V` is paired with itself.
Suppose that `p₂ = p ⊗ 1 - c (p ⊗ 1) ≫ (1 ⊗ (ε ≫ η)) ≫ (p ⊗ 1)`, that `q₂` is the mirror image of
this with `q` and `d`, and that the partial trace of `q₂` over its first factor is `r q`. Then the
composite of `p₂ ⊗ q₂` with a middle cup and a middle cap is
`r (p ⊗ q) - c (p ⊗ q - d (p ⊗ q) ≫ cap ≫ cup ≫ (p ⊗ q))`, with a middle cap and cup on `A ⊗ B`. -/
theorem cupMid_comp_tensorHom_comp_capMid_of_recursion
    {R : Type*} [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] {V : C} [ExactPairing V V] {p : A ⊗ V ⟶ A ⊗ V} {q : V ⊗ B ⟶ V ⊗ B}
    {p₂ : (A ⊗ V) ⊗ V ⟶ (A ⊗ V) ⊗ V} {q₂ : V ⊗ (V ⊗ B) ⟶ V ⊗ (V ⊗ B)}
    (hp : p ≫ p = p) {c d r : R}
    (hp₂ : p₂ = p ▷ V - c • (p ▷ V ≫ ((α_ A V V).hom ≫ A ◁ (ε_ V V ≫ η_ V V) ≫
      (α_ A V V).inv) ≫ p ▷ V))
    (hq₂ : q₂ = V ◁ q - d • (V ◁ q ≫ ((α_ V V B).inv ≫ (ε_ V V ≫ η_ V V) ▷ B ≫
      (α_ V V B).hom) ≫ V ◁ q))
    (hr : (λ_ (V ⊗ B)).inv ≫ η_ V V ▷ (V ⊗ B) ≫ (α_ V V (V ⊗ B)).hom ≫ V ◁ q₂ ≫
      (α_ V V (V ⊗ B)).inv ≫ ε_ V V ▷ (V ⊗ B) ≫ (λ_ (V ⊗ B)).hom = r • q) :
    cupMid V V (A ⊗ V) (V ⊗ B) ≫ (p₂ ⊗ₘ q₂) ≫ capMid V V (A ⊗ V) (V ⊗ B) =
      r • (p ⊗ₘ q) - c • ((p ⊗ₘ q) - d • ((p ⊗ₘ q) ≫ (capMid V V A B ≫ cupMid V V A B) ≫
        (p ⊗ₘ q))) := by
  have hl : p ▷ (V ⊗ B) ≫ (A ⊗ V) ◁ q = p ⊗ₘ q := (tensorHom_def p q).symm
  have hl' : (A ⊗ V) ◁ q ≫ p ▷ (V ⊗ B) = p ⊗ₘ q := (tensorHom_def' p q).symm
  have hpp : p ▷ (V ⊗ B) ≫ (p ⊗ₘ q) = p ⊗ₘ q := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, hp]
  have hE : (α_ A V (V ⊗ B)).hom ≫ A ◁ (V ◁ q ≫ ((α_ V V B).inv ≫ (ε_ V V ≫ η_ V V) ▷ B ≫
      (α_ V V B).hom) ≫ V ◁ q) ≫ (α_ A V (V ⊗ B)).inv =
      (A ⊗ V) ◁ q ≫ (capMid V V A B ≫ cupMid V V A B) ≫ (A ⊗ V) ◁ q := by
    simp only [capMid_def, cupMid_def]; monoidal
  have h2 : (α_ A V (V ⊗ B)).hom ≫ A ◁ q₂ ≫ (α_ A V (V ⊗ B)).inv = (A ⊗ V) ◁ q -
      d • ((A ⊗ V) ◁ q ≫ (capMid V V A B ≫ cupMid V V A B) ≫ (A ⊗ V) ◁ q) := by
    rw [hq₂, whiskerLeft_sub, MonoidalLinear.whiskerLeft_smul, Preadditive.sub_comp,
      Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, hE, tensor_whiskerLeft]
  have h1 : (p₂ ⊗ₘ q₂) = (p ▷ V ⊗ₘ q₂) - c • ((p ▷ V ≫ ((α_ A V V).hom ≫
      A ◁ (ε_ V V ≫ η_ V V) ≫ (α_ A V V).inv) ≫ p ▷ V) ⊗ₘ q₂) := by
    rw [hp₂]
    simp only [tensorHom_def, sub_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sub_comp, Linear.smul_comp]
  rw [h1, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    cupMid_comp_sandwich_tensorHom_comp_capMid,
    cupMid_comp_whiskerRight_tensorHom_comp_capMid, hr, h2]
  congr 1
  · exact tensorHom_smul r p q
  · simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, hl', reassoc_of% hl, hpp]

end CategoryTheory.ExactPairing
