/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Conjugating morphisms by isomorphisms with shifted objects

Let `C` be a category with a shift by an additive commutative group `A`, and let
`D₁ : Y₁ ≅ X₁⟦d₁⟧` and `D₀ : Y₀ ≅ X₀⟦d₀⟧` be isomorphisms with shifted objects. A morphism
`r : X₁ ⟶ X₀` has the *shifted conjugate*
`CategoryTheory.Iso.shiftedConjugate D₁ D₀ r : Y₁ ⟶ Y₀⟦d₁ - d₀⟧`, the composite

`Y₁ ≅ X₁⟦d₁⟧ ⟶ X₀⟦d₁⟧ ≅ X₀⟦d₀⟧⟦d₁ - d₀⟧ ≅ Y₀⟦d₁ - d₀⟧`

of `D₁`, the shift of `r`, the isomorphism `shiftFunctorAdd'` and the shift of the inverse of
`D₀`. With `D₁` and `D₀` Poincaré dualities and `r` a pullback in cohomology, this is how an Umkehr
map is formed. This file defines it and proves its identity law and five compatibilities:

* `CategoryTheory.Iso.shiftedConjugate_id`: the shifted conjugate of the identity by `D` and `D`
  is the identification of `Y` with its shift by `d - d = 0`;
* `CategoryTheory.Iso.shiftedConjugate_eq_comp_shiftFunctorZero'_inv_app`: for `D₁` and `D₀` with
  the same shift `d`, the shifted conjugate of `r` is any morphism `s` with
  `s ≫ D₀.hom = D₁.hom ≫ r⟦d⟧'`, read through the identification of `Y₀` with its shift by `0`;
* `CategoryTheory.Iso.shiftedConjugate_comp_shift_map`: followed by the shift of a morphism `b`
  which the isomorphisms intertwine with a morphism `a`, the shifted conjugate of `r` is that of
  `r ≫ a`;
* `CategoryTheory.Iso.comp_shiftedConjugate`: preceded by a morphism `b` which the isomorphisms
  intertwine with a morphism `a`, the shifted conjugate of `r` is that of `a ≫ r`;
* `CategoryTheory.Iso.comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map`: shifted conjugation
  carries commutative squares to commutative squares;
* `CategoryTheory.Iso.shiftedConjugate_comp_shift_shiftedConjugate`: the shifted conjugate of `p`
  followed by the shift of that of `q` is the shifted conjugate of `p ≫ q`, read through
  `Y₀⟦d₁ - d₀⟧⟦d₂ - d₁⟧ ≅ Y₀⟦d₂ - d₀⟧`, by the associativity of the shift isomorphisms
  (`CategoryTheory.shiftFunctorAdd'_assoc_hom_app`).

It also proves two identities for composites whose factors are shifted morphisms, which compare such
composites after conjugation by isomorphisms:

* `CategoryTheory.comp_shift_map_comp_shiftFunctorAdd'_hom_app_of_comp_eq`: a commutative square
  is moved through a shift by `a + b` and the isomorphism `shiftFunctorAdd'`;
* `CategoryTheory.comp_shift_map_comp_shift_map_of_comp_eq`: in a composite of two shifted
  morphisms, an isomorphism in the middle cancels against its inverse.
-/

public section

namespace CategoryTheory.Iso

variable {C : Type*} [Category C] {A : Type*} [AddCommGroup A] [HasShift C A]

/-- The **shifted conjugate** of `r : X₁ ⟶ X₀` by the isomorphisms `D₁ : Y₁ ≅ X₁⟦d₁⟧` and
`D₀ : Y₀ ≅ X₀⟦d₀⟧`: the morphism `Y₁ ⟶ Y₀⟦d₁ - d₀⟧` composed of `D₁`, the shift of `r` by `d₁`,
the isomorphism `X₀⟦d₁⟧ ≅ X₀⟦d₀⟧⟦d₁ - d₀⟧` of `shiftFunctorAdd'` and the shift of the inverse of
`D₀` by `d₁ - d₀`. -/
def shiftedConjugate {d₀ d₁ : A} {Y₁ X₁ Y₀ X₀ : C} (D₁ : Y₁ ≅ X₁⟦d₁⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧)
    (r : X₁ ⟶ X₀) : Y₁ ⟶ Y₀⟦d₁ - d₀⟧ :=
  D₁.hom ≫ r⟦d₁⟧' ≫ (shiftFunctorAdd' C d₀ (d₁ - d₀) d₁ (add_sub_cancel _ _)).hom.app X₀ ≫
    D₀.inv⟦d₁ - d₀⟧'

/-- The shifted conjugate unfolded into its four factors. -/
theorem shiftedConjugate_def {d₀ d₁ : A} {Y₁ X₁ Y₀ X₀ : C} (D₁ : Y₁ ≅ X₁⟦d₁⟧)
    (D₀ : Y₀ ≅ X₀⟦d₀⟧) (r : X₁ ⟶ X₀) :
    shiftedConjugate D₁ D₀ r =
      D₁.hom ≫ r⟦d₁⟧' ≫ (shiftFunctorAdd' C d₀ (d₁ - d₀) d₁ (add_sub_cancel _ _)).hom.app X₀ ≫
        D₀.inv⟦d₁ - d₀⟧' :=
  (rfl)

/-- **The shifted conjugate of the identity.** The shifted conjugate of `𝟙 X` by `D : Y ≅ X⟦d⟧`
and `D` itself is the identification `Y ≅ Y⟦d - d⟧` of the shift by `d - d = 0` with the
identity. -/
@[reassoc]
theorem shiftedConjugate_id {d : A} {Y X : C} (D : Y ≅ X⟦d⟧) :
    shiftedConjugate D D (𝟙 X) = (shiftFunctorZero' C (d - d) (sub_self d)).inv.app Y := by
  rw [shiftedConjugate_def, Functor.map_id, Category.id_comp]
  -- Generalize the shift `d - d` to a shift by an element equal to `0`, to rewrite with
  -- `shiftFunctorAdd'_add_zero_hom_app`.
  suffices ∀ (b : A) (hb : b = 0) (hd : d + b = d), D.hom ≫
      (shiftFunctorAdd' C d b d hd).hom.app X ≫ D.inv⟦b⟧' = (shiftFunctorZero' C b hb).inv.app Y
    from this _ (sub_self d) _
  rintro b rfl hd
  rw [shiftFunctorAdd'_add_zero_hom_app, shiftFunctorZero'_eq_shiftFunctorZero,
    ← (shiftFunctorZero C A).inv.naturality D.inv, Functor.id_map, Iso.hom_inv_id_assoc]

/-- **The shifted conjugate of an intertwined morphism.** For isomorphisms `D₁ : Y₁ ≅ X₁⟦d⟧` and
`D₀ : Y₀ ≅ X₀⟦d⟧` with the same shift `d`, if `s : Y₁ ⟶ Y₀` satisfies
`s ≫ D₀.hom = D₁.hom ≫ r⟦d⟧'`, then the shifted conjugate of `r` by `D₁` and `D₀` is `s` followed
by the identification `Y₀ ≅ Y₀⟦d - d⟧` of the shift by `d - d = 0` with the identity. -/
theorem shiftedConjugate_eq_comp_shiftFunctorZero'_inv_app {d : A} {Y₁ X₁ Y₀ X₀ : C}
    (D₁ : Y₁ ≅ X₁⟦d⟧) (D₀ : Y₀ ≅ X₀⟦d⟧) (r : X₁ ⟶ X₀) (s : Y₁ ⟶ Y₀)
    (h : s ≫ D₀.hom = D₁.hom ≫ r⟦d⟧') :
    shiftedConjugate D₁ D₀ r = s ≫ (shiftFunctorZero' C (d - d) (sub_self d)).inv.app Y₀ := by
  rw [← shiftedConjugate_id D₀, shiftedConjugate_def, shiftedConjugate_def, Functor.map_id,
    Category.id_comp, ← Category.assoc, ← h, Category.assoc]

/-- **Shifted conjugates absorb intertwined morphisms.** If the isomorphisms `D₀' : Y₀' ≅ X₀'⟦d₀⟧`
and `D₀ : Y₀ ≅ X₀⟦d₀⟧` intertwine `a : X₀' ⟶ X₀` with `b : Y₀' ⟶ Y₀`, then the shifted conjugate
of `r` by `D₂` and `D₀'`, followed by the shift of `b`, is the shifted conjugate of `r ≫ a` by `D₂`
and `D₀`. -/
@[reassoc]
theorem shiftedConjugate_comp_shift_map {d₀ d₂ : A} {Y₂ X₂ Y₀' X₀' Y₀ X₀ : C}
    (D₂ : Y₂ ≅ X₂⟦d₂⟧) (D₀' : Y₀' ≅ X₀'⟦d₀⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) (r : X₂ ⟶ X₀') (a : X₀' ⟶ X₀)
    (b : Y₀' ⟶ Y₀) (hab : a⟦d₀⟧' ≫ D₀.inv = D₀'.inv ≫ b) :
    shiftedConjugate D₂ D₀' r ≫ b⟦d₂ - d₀⟧' = shiftedConjugate D₂ D₀ (r ≫ a) := by
  simp only [shiftedConjugate_def, Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp (shiftFunctor C (d₂ - d₀)) D₀'.inv b, ← hab, Functor.map_comp]
  congr 2
  exact ((shiftFunctorAdd' C d₀ (d₂ - d₀) d₂ (add_sub_cancel _ _)).hom.naturality_assoc a _).symm

/-- **Shifted conjugates absorb intertwined morphisms at the source.** If the isomorphisms
`D₁' : Y₁' ≅ X₁'⟦d₁⟧` and `D₁ : Y₁ ≅ X₁⟦d₁⟧` intertwine `a : X₁' ⟶ X₁` with `b : Y₁' ⟶ Y₁`, then `b`
followed by the shifted conjugate of `r` by `D₁` and `D₀` is the shifted conjugate of `a ≫ r` by
`D₁'` and `D₀`. -/
@[reassoc]
theorem comp_shiftedConjugate {d₀ d₁ : A} {Y₁' X₁' Y₁ X₁ Y₀ X₀ : C} (D₁' : Y₁' ≅ X₁'⟦d₁⟧)
    (D₁ : Y₁ ≅ X₁⟦d₁⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) (a : X₁' ⟶ X₁) (r : X₁ ⟶ X₀) (b : Y₁' ⟶ Y₁)
    (hab : D₁'.hom ≫ a⟦d₁⟧' = b ≫ D₁.hom) :
    b ≫ shiftedConjugate D₁ D₀ r = shiftedConjugate D₁' D₀ (a ≫ r) := by
  simp only [shiftedConjugate_def, Functor.map_comp, Category.assoc, reassoc_of% hab]

/-- **Shifted conjugation preserves commutative squares.** Let `a₁ ≫ r = r' ≫ a₀` be a commutative
square, and suppose that the isomorphisms with shifted objects intertwine `a₁` with `b₁` and `a₀`
with `b₀`. Then the shifted conjugates of `r` and `r'` form a commutative square with `b₁` and the
shift of `b₀`. -/
@[reassoc]
theorem comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map {d₀ d₁ : A}
    {Y₁' X₁' Y₁ X₁ Y₀' X₀' Y₀ X₀ : C} (D₁' : Y₁' ≅ X₁'⟦d₁⟧) (D₁ : Y₁ ≅ X₁⟦d₁⟧)
    (D₀' : Y₀' ≅ X₀'⟦d₀⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) {a₁ : X₁' ⟶ X₁} {a₀ : X₀' ⟶ X₀} {r' : X₁' ⟶ X₀'}
    {r : X₁ ⟶ X₀} {b₁ : Y₁' ⟶ Y₁} {b₀ : Y₀' ⟶ Y₀} (h₁ : D₁'.hom ≫ a₁⟦d₁⟧' = b₁ ≫ D₁.hom)
    (h₀ : D₀'.hom ≫ a₀⟦d₀⟧' = b₀ ≫ D₀.hom) (h : a₁ ≫ r = r' ≫ a₀) :
    b₁ ≫ shiftedConjugate D₁ D₀ r = shiftedConjugate D₁' D₀' r' ≫ b₀⟦d₁ - d₀⟧' := by
  rw [comp_shiftedConjugate D₁' D₁ D₀ a₁ r b₁ h₁, h,
    shiftedConjugate_comp_shift_map D₁' D₀' D₀ r' a₀ b₀
      (by rw [Iso.comp_inv_eq, Category.assoc, ← h₀, Iso.inv_hom_id_assoc])]

/-- **Shifted conjugates compose.** The shifted conjugate of `p : X₂ ⟶ X₁` by `D₂` and `D₁`,
followed by the shift by `d₂ - d₁` of the shifted conjugate of `q : X₁ ⟶ X₀` by `D₁` and `D₀`, is
the shifted conjugate of `p ≫ q` by `D₂` and `D₀` followed by the isomorphism
`Y₀⟦d₂ - d₀⟧ ≅ Y₀⟦d₁ - d₀⟧⟦d₂ - d₁⟧` of `shiftFunctorAdd'`. -/
@[reassoc]
theorem shiftedConjugate_comp_shift_shiftedConjugate {d₀ d₁ d₂ : A} {Y₂ X₂ Y₁ X₁ Y₀ X₀ : C}
    (D₂ : Y₂ ≅ X₂⟦d₂⟧) (D₁ : Y₁ ≅ X₁⟦d₁⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) (p : X₂ ⟶ X₁) (q : X₁ ⟶ X₀) :
    shiftedConjugate D₂ D₁ p ≫ (shiftedConjugate D₁ D₀ q)⟦d₂ - d₁⟧' =
      shiftedConjugate D₂ D₀ (p ≫ q) ≫
        (shiftFunctorAdd' C (d₁ - d₀) (d₂ - d₁) (d₂ - d₀)
          (sub_add_sub_cancel' _ _ _)).hom.app Y₀ := by
  simp only [shiftedConjugate_def, Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc (shiftFunctor C (d₂ - d₁)) D₁.inv D₁.hom, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp]
  congr 2
  rw [(shiftFunctorAdd' C (d₁ - d₀) (d₂ - d₁) (d₂ - d₀)
      (sub_add_sub_cancel' _ _ _)).hom.naturality D₀.inv,
    ← shiftFunctorAdd'_assoc_hom_app_assoc d₀ (d₁ - d₀) (d₂ - d₁) d₁ (d₂ - d₀) d₂
      (add_sub_cancel _ _) (sub_add_sub_cancel' _ _ _)
      (by rw [add_sub_cancel, add_sub_cancel]),
    (shiftFunctorAdd' C d₁ (d₂ - d₁) d₂ (add_sub_cancel _ _)).hom.naturality_assoc q,
    Functor.comp_map, Functor.comp_map]

end CategoryTheory.Iso

namespace CategoryTheory

variable {C : Type*} [Category C] {A : Type*} [AddMonoid A] [HasShift C A]

/-- **Conjugating a shifted composite through `shiftFunctorAdd'`.** Let `t ≫ j ≫ k = α ≫ s`. Then
the composite of `e ≫ u` with the shifts by `c = a + b` of `t ≫ j` and of `k`, followed by the
isomorphism `Z'⟦c⟧ ≅ Z'⟦a⟧⟦b⟧`, is the composite of `e ≫ u` with the shift of `α` by `c`, the
isomorphism `P'⟦c⟧ ≅ P'⟦a⟧⟦b⟧` and the shift of `s` by `a` and then `b`. -/
theorem comp_shift_map_comp_shiftFunctorAdd'_hom_app_of_comp_eq {a b c : A} (h : a + b = c)
    {X₂ Y₂ P Q P' Q' Z' : C} (e : X₂ ⟶ Y₂) (u : Y₂ ⟶ P⟦c⟧) (t : P ⟶ Q) (j : Q ⟶ Q')
    (k : Q' ⟶ Z') (α : P ⟶ P') (s : P' ⟶ Z') (w : t ≫ j ≫ k = α ≫ s) :
    (e ≫ u ≫ (t ≫ j)⟦c⟧') ≫ k⟦c⟧' ≫ (shiftFunctorAdd' C a b c h).hom.app Z' =
      e ≫ (u ≫ α⟦c⟧' ≫ (shiftFunctorAdd' C a b c h).hom.app P') ≫ s⟦a⟧'⟦b⟧' := by
  have := (shiftFunctorAdd' C a b c h).hom.naturality s
  dsimp at this
  simp only [Category.assoc, ← this, ← Functor.map_comp_assoc, w]

/-- **Composites of shifted morphisms conjugated by isomorphisms.** Let `t ≫ v' = v ≫ β⟦a⟧'`. In the
composite of `e ≫ u ≫ (t ≫ j)⟦b⟧'` with the shift by `b` of `j⁻¹ ≫ v' ≫ s⟦a⟧'`, the isomorphism `j`
cancels against its inverse, and what remains is `e ≫ u ≫ v⟦b⟧'` followed by the shift of `β ≫ s`
by `a` and then `b`. -/
theorem comp_shift_map_comp_shift_map_of_comp_eq {a b : A}
    {X₂ Y₂ P P' X₁ W W' Z : C} (e : X₂ ⟶ Y₂) (u : Y₂ ⟶ P⟦b⟧) (t : P ⟶ P') (j : P' ≅ X₁)
    (v' : P' ⟶ W'⟦a⟧) (s : W' ⟶ Z) (v : P ⟶ W⟦a⟧) (β : W ⟶ W') (w : t ≫ v' = v ≫ β⟦a⟧') :
    (e ≫ u ≫ (t ≫ j.hom)⟦b⟧') ≫ (j.inv ≫ v' ≫ s⟦a⟧')⟦b⟧' =
      e ≫ (u ≫ v⟦b⟧') ≫ (β ≫ s)⟦a⟧'⟦b⟧' := by
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, reassoc_of% w]

end CategoryTheory
