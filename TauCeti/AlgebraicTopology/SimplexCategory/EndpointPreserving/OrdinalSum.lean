/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving

/-!
# Ordinal sum on endpoint-preserving ordinals

Appending an arbitrary finite ordinal to a bottom-preserving ordinal preserves the
bottom; prepending one to a top-preserving ordinal preserves the top. These give
functors `Δ_⊥ × Δ₊ ⥤ Δ_⊥` and `Δ₊ × Δ_⊤ ⥤ Δ_⊤`, including the empty ordinal in
the unrestricted factor. They are the ordinal-sum operations used for horizontal
composition involving an endomorphism at `+` in the simplex model of the free
adjunction. Factor order matters: vertices of the bottom-preserving factor come
first, and those of the top-preserving factor come last. The functor definitions
compute on objects so that their maps have these concrete ordinal boundaries;
the underlying maps are characterized by the exported formulas.

The underlying ordinal sums are restrictions of Robin Carlier's monoidal structure
on `AugmentedSimplexCategory` in Mathlib.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), pp. 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory MonoidalCategory Simplicial AugmentedSimplexCategory
open scoped CategoryTheory.Prod

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- Ordinal sum preserves the bottom whenever its left map does. -/
lemma preservesBot_tensorHomOf {X Y A B : SimplexCategory} {f : X ⟶ Y}
    (hf : preservesBot f) (g : A ⟶ B) : preservesBot (tensorHomOf f g) := by
  rw [preservesBot_iff] at hf ⊢
  have h := tensorHomOf_apply_castAdd f g 0
  have hi : ((0 : Fin (X.len + 1)).castAdd (A.len + 1)).cast
      (Nat.succ_add X.len (A.len + 1)) = 0 := Fin.ext (by simp)
  rw [hi, hf] at h
  exact h.trans (Fin.ext (by simp))

/-- Ordinal sum preserves the top whenever its right map does. -/
lemma preservesTop_tensorHomOf {X Y A B : SimplexCategory} {g : A ⟶ B}
    (hg : preservesTop g) (f : X ⟶ Y) : preservesTop (tensorHomOf f g) := by
  rw [preservesTop_iff] at hg ⊢
  have h := tensorHomOf_apply_natAdd f g (Fin.last A.len)
  have hi : ((Fin.last A.len).natAdd (X.len + 1)).cast
      (Nat.succ_add X.len (A.len + 1)) = Fin.last (tensorObjOf X A).len := by
    ext
    simp [tensorObjOf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hi, hg] at h
  exact h.trans (by ext; simp [tensorObjOf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

/-- Appending a possibly empty ordinal preserves the bottom of the left factor. -/
lemma preservesBot_ordinalSumRight_map {X Y : SimplexCategory} {f : X ⟶ Y}
    (hf : preservesBot f) {A B : AugmentedSimplexCategory} (g : A ⟶ B) :
    preservesBot (ordinalSumRight.map (f ×ₘ g)) := by
  cases A with
  | of A =>
    cases B with
    | of B =>
      rw [ordinalSumRight_map_of]
      exact preservesBot_tensorHomOf hf _
    | star => exact g.elim
  | star =>
    cases B with
    | of B =>
      rw [ordinalSumRight_map_fromStar]
      -- Specify the literal ordinal boundaries when applying the endpoint criterion.
      refine (preservesBot_iff (f ≫ inl' Y B)).2 ?_
      rw [preservesBot_iff] at hf
      apply Fin.ext
      simp [hf, inl'_eval]
    | star =>
      rw [ordinalSumRight_map_star]
      exact hf

/-- Prepending a possibly empty ordinal preserves the top of the right factor. -/
lemma preservesTop_ordinalSumLeft_map {X Y : SimplexCategory} {g : X ⟶ Y}
    (hg : preservesTop g) {A B : AugmentedSimplexCategory} (f : A ⟶ B) :
    preservesTop (ordinalSumLeft.map (f ×ₘ g)) := by
  cases A with
  | of A =>
    cases B with
    | of B =>
      rw [ordinalSumLeft_map_of]
      exact preservesTop_tensorHomOf hg _
    | star => exact f.elim
  | star =>
    cases B with
    | of B =>
      rw [ordinalSumLeft_map_fromStar]
      -- Specify the literal ordinal boundaries when applying the endpoint criterion.
      refine (preservesTop_iff (g ≫ inr' B Y)).2 ?_
      rw [preservesTop_iff] at hg
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hg, inr'_eval]
      ext
      simp [Nat.add_comm, Nat.add_assoc]
    | star =>
      rw [ordinalSumLeft_map_star]
      exact hg

namespace BotPreserving

/-- Ordinal sum on the right by an arbitrary augmented ordinal. -/
@[expose]
noncomputable def ordinalSum : BotPreserving × AugmentedSimplexCategory ⥤ BotPreserving where
  obj X := ⟨ordinalSumRightObj X.1.obj X.2⟩
  map f := ⟨ordinalSumRight.map (f.1.hom ×ₘ f.2),
    preservesBot_ordinalSumRight_map f.1.property f.2⟩
  map_id X := WideSubcategory.hom_ext _ (ordinalSumRight.map_id (X.1.obj, X.2))
  map_comp f g := WideSubcategory.hom_ext _
    (ordinalSumRight.map_comp (f.1.hom ×ₘ f.2) (g.1.hom ×ₘ g.2))

@[simp]
lemma ordinalSum_obj (X : BotPreserving) (A : AugmentedSimplexCategory) :
    (ordinalSum.obj (X, A)).obj = ordinalSumRightObj X.obj A := (rfl)

/-- The dimension of a right ordinal sum adds the cardinality of the augmented factor. -/
lemma len_ordinalSum_obj (X : BotPreserving) (A : AugmentedSimplexCategory) :
    (ordinalSum.obj (X, A)).obj.len = X.obj.len + A.card :=
  len_ordinalSumRightObj X.obj A

/-- A vertex index in a bottom-preserving right ordinal sum is strictly less than
`X.obj.len + A.card + 1`. -/
lemma val_lt_of_ordinalSum_obj {X : BotPreserving} {A : AugmentedSimplexCategory}
    (i : Fin ((ordinalSum.obj (X, A)).obj.len + 1)) :
    i.val < X.obj.len + A.card + 1 :=
  val_lt_of_ordinalSumRightObj i

@[simp]
lemma ordinalSum_map_hom {X Y : BotPreserving} {A B : AugmentedSimplexCategory}
    (p : (X, A) ⟶ (Y, B)) :
    (ordinalSum.map p).hom = ordinalSumRight.map (p.1.hom ×ₘ p.2) := (rfl)

/-- On vertices in the bottom-preserving block, `BotPreserving.ordinalSum.map` evaluates
the first factor for any morphism of augmented ordinals. -/
lemma ordinalSum_map_toOrderHom_val_of_le {X Y : BotPreserving}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((ordinalSum.obj (X, A)).obj.len + 1)) (hi : i.val ≤ X.obj.len) :
    ((ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g)).hom.toOrderHom i).val =
      (f.hom.toOrderHom ⟨i.val, by omega⟩).val := by
  rw [ordinalSum_map_hom]
  exact ordinalSumRight_map_toOrderHom_val_of_le f.hom g i hi

/-- On vertices strictly after the bottom-preserving block, `BotPreserving.ordinalSum.map`
evaluates the shifted augmented-ordinal map. -/
lemma ordinalSum_map_toOrderHom_val_of_lt {X Y : BotPreserving}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((ordinalSum.obj (X, A)).obj.len + 1)) (hi : X.obj.len < i.val) :
    ((ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g)).hom.toOrderHom i).val =
      Y.obj.len + 1 + (_root_.AugmentedSimplexCategory.toOrderHom g
        ⟨i.val - (X.obj.len + 1), by have := val_lt_of_ordinalSum_obj i; omega⟩).val := by
  rw [ordinalSum_map_hom]
  exact ordinalSumRight_map_toOrderHom_val_of_lt f.hom g i hi

@[simp]
lemma ordinalSum_star (X : BotPreserving) : ordinalSum.obj (X, .star) = X := by
  cases X
  rfl

/-- The empty ordinal acts as the identity functor on bottom-preserving ordinals. -/
lemma ordinalSum_unit :
    (𝟭 BotPreserving).prod' ((Functor.const BotPreserving).obj
      (.star : AugmentedSimplexCategory)) ⋙ ordinalSum = 𝟭 BotPreserving := by
  refine Functor.hext ordinalSum_star fun X Y f ↦ ?_
  exact heq_of_eq (WideSubcategory.hom_ext _ (ordinalSumRight_map_star f.hom (𝟙 _)))

/-- Reassociation of the objects of the bottom-preserving ordinal-sum functor. -/
lemma ordinalSum_assoc_obj (X : BotPreserving) (A B : AugmentedSimplexCategory) :
    ordinalSum.obj (ordinalSum.obj (X, A), B) = ordinalSum.obj (X, A ⊗ B) :=
  WideSubcategory.ext (ordinalSumRightObj_assoc X.obj A B)

end BotPreserving

namespace TopPreserving

/-- Ordinal sum on the left by an arbitrary augmented ordinal. -/
@[expose]
noncomputable def ordinalSum : AugmentedSimplexCategory × TopPreserving ⥤ TopPreserving where
  obj X := ⟨ordinalSumLeftObj X.2.obj X.1⟩
  map f := ⟨ordinalSumLeft.map (f.1 ×ₘ f.2.hom),
    preservesTop_ordinalSumLeft_map f.2.property f.1⟩
  map_id X := WideSubcategory.hom_ext _ (ordinalSumLeft.map_id (X.1, X.2.obj))
  map_comp f g := WideSubcategory.hom_ext _
    (ordinalSumLeft.map_comp (f.1 ×ₘ f.2.hom) (g.1 ×ₘ g.2.hom))

@[simp]
lemma ordinalSum_obj (X : TopPreserving) (A : AugmentedSimplexCategory) :
    (ordinalSum.obj (A, X)).obj = ordinalSumLeftObj X.obj A := (rfl)

@[simp]
lemma ordinalSum_map_hom {X Y : TopPreserving} {A B : AugmentedSimplexCategory}
    (p : (A, X) ⟶ (B, Y)) :
    (ordinalSum.map p).hom = ordinalSumLeft.map (p.1 ×ₘ p.2.hom) := (rfl)

/-- The dimension of a left ordinal sum adds the cardinality of the augmented factor. -/
lemma len_ordinalSum_obj (A : AugmentedSimplexCategory) (X : TopPreserving) :
    (ordinalSum.obj (A, X)).obj.len = A.card + X.obj.len :=
  len_ordinalSumLeftObj X.obj A

/-- A vertex index in a top-preserving left ordinal sum is strictly less than
`A.card + X.obj.len + 1`. -/
lemma val_lt_of_ordinalSum_obj {A : AugmentedSimplexCategory} {X : TopPreserving}
    (i : Fin ((ordinalSum.obj (A, X)).obj.len + 1)) :
    i.val < A.card + X.obj.len + 1 :=
  val_lt_of_ordinalSumLeftObj i

/-- On vertices strictly before the top-preserving block, `TopPreserving.ordinalSum.map`
evaluates the augmented-ordinal map. -/
lemma ordinalSum_map_toOrderHom_val_of_lt {A B : AugmentedSimplexCategory}
    {X Y : TopPreserving} (f : A ⟶ B) (g : X ⟶ Y)
    (i : Fin ((ordinalSum.obj (A, X)).obj.len + 1)) (hi : i.val < A.card) :
    ((ordinalSum.map (X := (A, X)) (Y := (B, Y)) (f ×ₘ g)).hom.toOrderHom i).val =
      (_root_.AugmentedSimplexCategory.toOrderHom f ⟨i.val, hi⟩).val := by
  rw [ordinalSum_map_hom]
  exact ordinalSumLeft_map_toOrderHom_val_of_lt f g.hom i hi

/-- On vertices in the top-preserving block, `TopPreserving.ordinalSum.map` evaluates the
shifted second factor for any morphism of augmented ordinals. -/
lemma ordinalSum_map_toOrderHom_val_of_ge {A B : AugmentedSimplexCategory}
    {X Y : TopPreserving} (f : A ⟶ B) (g : X ⟶ Y)
    (i : Fin ((ordinalSum.obj (A, X)).obj.len + 1)) (hi : A.card ≤ i.val) :
    ((ordinalSum.map (X := (A, X)) (Y := (B, Y)) (f ×ₘ g)).hom.toOrderHom i).val =
      B.card + (g.hom.toOrderHom
        ⟨i.val - A.card, by have := val_lt_of_ordinalSum_obj i; omega⟩).val := by
  rw [ordinalSum_map_hom]
  exact ordinalSumLeft_map_toOrderHom_val_of_ge f g.hom i hi

/-- Including top-preserving ordinal sum into `AugmentedSimplexCategory` gives the
augmented tensor product of maps, up to the object boundary identifications. -/
lemma inclusion_map_ordinalSum_heq {A B : AugmentedSimplexCategory} {X Y : TopPreserving}
    (f : A ⟶ B) (g : X ⟶ Y) :
    (wideSubcategoryInclusion preservesTop ⋙ inclusion).map (ordinalSum.map (f ×ₘ g)) ≍
      f ⊗ₘ inclusion.map g.hom :=
  (conj_eqToHom_iff_heq _ _ (inclusion_obj_ordinalSumLeftObj X.obj A)
    (inclusion_obj_ordinalSumLeftObj Y.obj B)).mp (inclusion_map_ordinalSumLeft g.hom f)

@[simp]
lemma ordinalSum_star (X : TopPreserving) : ordinalSum.obj (.star, X) = X := by
  cases X
  rfl

/-- The empty ordinal acts as the identity functor on top-preserving ordinals. -/
lemma ordinalSum_unit :
    ((Functor.const TopPreserving).obj (.star : AugmentedSimplexCategory)).prod'
      (𝟭 TopPreserving) ⋙ ordinalSum = 𝟭 TopPreserving := by
  refine Functor.hext ordinalSum_star fun X Y f ↦ ?_
  exact heq_of_eq (WideSubcategory.hom_ext _ (ordinalSumLeft_map_star f.hom (𝟙 _)))

/-- Reassociation of the objects of the top-preserving ordinal-sum functor. -/
lemma ordinalSum_assoc_obj (X : TopPreserving) (A B : AugmentedSimplexCategory) :
    ordinalSum.obj (A, ordinalSum.obj (B, X)) = ordinalSum.obj (A ⊗ B, X) :=
  WideSubcategory.ext (ordinalSumLeftObj_assoc X.obj A B)

end TopPreserving

end TauCeti.SimplexCategory
