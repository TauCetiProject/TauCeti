/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum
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
  cases A with
  | star =>
    cases B with
    | star =>
      simp only [ordinalSum_map_hom, ordinalSumRight_map_star]
      exact congrArg (fun x ↦ (f.hom.toOrderHom x).val) (Fin.ext rfl)
    | of B₀ =>
      let i₀ : Fin (X.obj.len + 1) := ⟨i.val, by omega⟩
      have hi₀ : (Fin.cast (by simp [ordinalSum_obj]) i₀ :
          Fin ((ordinalSum.obj (X, .star)).obj.len + 1)) = i := Fin.ext rfl
      have h : ((ordinalSumRight.map (f.hom ×ₘ g)).toOrderHom i₀).val =
          ((f.hom ≫ inl' Y.obj B₀).toOrderHom i₀).val :=
        congrArg (fun k ↦ (k.toOrderHom i₀).val) (ordinalSumRight_map_fromStar f.hom g)
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_eval,
        Fin.val_cast, Fin.val_castAdd] at h
      rw [ordinalSum_map_hom]
      exact (congrArg (fun x ↦ ((ordinalSumRight.map (f.hom ×ₘ g)).toOrderHom x).val)
        hi₀.symm).trans h
  | of A₀ =>
    cases B with
    | star => exact g.elim
    | of B₀ =>
      simp only [ordinalSum_map_hom, ordinalSumRight_map_of]
      have h := congrArg Fin.val (tensorHomOf_apply_castAdd f.hom (WithInitial.down g)
        ⟨i.val, by omega⟩)
      have hi₀ : ((⟨i.val, by omega⟩ : Fin (X.obj.len + 1)).castAdd (A₀.len + 1)).cast
          (Nat.succ_add X.obj.len (A₀.len + 1)) = i := Fin.ext rfl
      rw [hi₀] at h
      exact h.trans (Fin.val_cast _ _)

/-- On vertices strictly after the bottom-preserving block, `BotPreserving.ordinalSum.map`
evaluates the shifted augmented-ordinal map. -/
lemma ordinalSum_map_toOrderHom_val_of_lt {X Y : BotPreserving}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((ordinalSum.obj (X, A)).obj.len + 1)) (hi : X.obj.len < i.val) :
    ((ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g)).hom.toOrderHom i).val =
      Y.obj.len + 1 + (_root_.AugmentedSimplexCategory.toOrderHom g
        ⟨i.val - (X.obj.len + 1), by
          have hilt : i.val < X.obj.len + A.card + 1 := by
            simpa [ordinalSum_obj, len_ordinalSumRightObj] using i.isLt
          omega⟩).val := by
  cases A with
  | star =>
    have hilt : i.val < X.obj.len + 1 := by
      simpa [ordinalSum_obj, len_ordinalSumRightObj] using i.isLt
    omega
  | of A₀ =>
    cases B with
    | star => exact g.elim
    | of B₀ =>
      have hilt : i.val < X.obj.len + A₀.len + 1 + 1 := by
        simpa [ordinalSum_obj, Nat.add_assoc] using i.isLt
      simp only [ordinalSum_map_hom, ordinalSumRight_map_of]
      let i₁ : Fin (A₀.len + 1) := ⟨i.val - (X.obj.len + 1), by omega⟩
      have h := congrArg Fin.val (tensorHomOf_apply_natAdd f.hom (WithInitial.down g) i₁)
      have hi₁ : (i₁.natAdd (X.obj.len + 1)).cast (Nat.succ_add X.obj.len (A₀.len + 1)) = i :=
        Fin.ext (by dsimp [i₁]; omega)
      rw [hi₁] at h
      simp only [Fin.val_cast, Fin.val_natAdd] at h
      refine h.trans ?_
      simp only [_root_.AugmentedSimplexCategory.toOrderHom_of]
      rfl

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
