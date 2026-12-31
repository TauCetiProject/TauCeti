/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented

/-!
# Ordinal sums with a nonempty factor

Ordinal sum is nonempty whenever either factor is nonempty. Restrict Robin Carlier's
monoidal structure on `AugmentedSimplexCategory` to obtain functors with codomain
`SimplexCategory`. The comparison with the augmented tensor product characterizes
their maps, including maps out of the empty ordinal. The object and functor
definitions compute so that vertex formulas have literal finite ordinals as their
domains and codomains; their map formulas are also exported explicitly.
Ordinal sum also preserves finite-order Galois connections, keeping the same
order of the two blocks in both adjoints.
-/

public section

open CategoryTheory MonoidalCategory Simplicial AugmentedSimplexCategory
open scoped CategoryTheory.Prod

namespace SimplexCategory.Hom

/-- Whiskering an included simplex map by the empty left ordinal leaves it unchanged. -/
@[simp]
theorem star_whiskerLeft_inclusion_map {X Y : SimplexCategory} (f : X ⟶ Y) :
    (.star : AugmentedSimplexCategory) ◁ inclusion.map f = inclusion.map f := rfl

/-- Whiskering an included simplex map by the empty right ordinal leaves it unchanged. -/
@[simp]
theorem inclusion_map_whiskerRight_star {X Y : SimplexCategory} (f : X ⟶ Y) :
    inclusion.map f ▷ (.star : AugmentedSimplexCategory) = inclusion.map f := rfl

end SimplexCategory.Hom

namespace SimplexCategory

/-- Left whiskering an included simplex map is ordinal sum with an identity map. -/
@[simp]
theorem of_whiskerLeft_inclusion_map (A : SimplexCategory) {X Y : SimplexCategory}
    (f : X ⟶ Y) :
    WithInitial.of A ◁ inclusion.map f = inclusion.map (tensorHomOf (𝟙 A) f) := rfl

/-- Right whiskering an included simplex map is ordinal sum with an identity map. -/
@[simp]
theorem inclusion_map_whiskerRight_of (A : SimplexCategory) {X Y : SimplexCategory}
    (f : X ⟶ Y) :
    inclusion.map f ▷ WithInitial.of A = inclusion.map (tensorHomOf f (𝟙 A)) := rfl

end SimplexCategory

namespace AugmentedSimplexCategory

/-- On the first vertex block, ordinal sum applies the first map. -/
@[simp]
lemma tensorHomOf_apply_castAdd {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (X.len + 1)) :
    (tensorHomOf f g).toOrderHom
        ((i.castAdd (A.len + 1)).cast (Nat.succ_add X.len (A.len + 1))) =
      ((f.toOrderHom i).castAdd (B.len + 1)).cast (Nat.succ_add Y.len (B.len + 1)) := by
  ext
  simp [tensorHomOf, Fin.addCases]

/-- On the second vertex block, ordinal sum applies the second map. -/
@[simp]
lemma tensorHomOf_apply_natAdd {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (A.len + 1)) :
    (tensorHomOf f g).toOrderHom
        ((i.natAdd (X.len + 1)).cast (Nat.succ_add X.len (A.len + 1))) =
      ((g.toOrderHom i).natAdd (Y.len + 1)).cast (Nat.succ_add Y.len (B.len + 1)) := by
  ext
  simp [tensorHomOf, Fin.addCases]

/-- Ordinal sum of two finite-order Galois connections is a Galois connection.
The left and right adjoints keep the same order of the two vertex blocks. -/
theorem galoisConnection_tensorHomOf {X Y A B : SimplexCategory}
    {f : X ⟶ Y} {f' : Y ⟶ X} {g : A ⟶ B} {g' : B ⟶ A}
    (hf : GaloisConnection f.toOrderHom f'.toOrderHom)
    (hg : GaloisConnection g.toOrderHom g'.toOrderHom) :
    GaloisConnection (tensorHomOf f g).toOrderHom (tensorHomOf f' g').toOrderHom := by
  intro i j
  obtain ⟨i, rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add X.len (A.len + 1))).surjective i
  obtain ⟨j, rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add Y.len (B.len + 1))).surjective j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [tensorHomOf_apply_castAdd, Fin.le_def, Fin.val_cast, Fin.val_castAdd]
    exact hf _ _
  · simp only [tensorHomOf_apply_castAdd, tensorHomOf_apply_natAdd,
      Fin.le_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor <;> intro <;> omega
  · simp only [tensorHomOf_apply_castAdd, tensorHomOf_apply_natAdd,
      Fin.le_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor <;> intro h <;> omega
  · simpa only [tensorHomOf_apply_natAdd, Fin.le_def, Fin.val_cast,
      Fin.val_natAdd, Nat.add_le_add_iff_left] using hg _ _

end AugmentedSimplexCategory

namespace SimplexCategory

/-- The ordinal sum of a nonempty ordinal and a possibly empty ordinal. -/
@[expose]
def ordinalSumRightObj (X : SimplexCategory) : AugmentedSimplexCategory → SimplexCategory
  | .star => X
  | .of Y => tensorObjOf X Y

/-- Including a right ordinal sum recovers the augmented tensor product. -/
lemma inclusion_obj_ordinalSumRightObj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    inclusion.obj (ordinalSumRightObj X Y) = inclusion.obj X ⊗ Y := by
  cases Y <;> rfl

@[simp]
lemma ordinalSumRightObj_star (X : SimplexCategory) : ordinalSumRightObj X .star = X := (rfl)

@[simp]
lemma ordinalSumRightObj_of (X Y : SimplexCategory) :
    ordinalSumRightObj X (.of Y) = tensorObjOf X Y := (rfl)

/-- The ordinal sum of a possibly empty ordinal and a nonempty ordinal. -/
@[expose]
def ordinalSumLeftObj (Y : SimplexCategory) : AugmentedSimplexCategory → SimplexCategory
  | .star => Y
  | .of X => tensorObjOf X Y

/-- Including a left ordinal sum recovers the augmented tensor product. -/
lemma inclusion_obj_ordinalSumLeftObj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    inclusion.obj (ordinalSumLeftObj Y X) = X ⊗ inclusion.obj Y := by
  cases X <;> rfl

@[simp]
lemma ordinalSumLeftObj_star (Y : SimplexCategory) : ordinalSumLeftObj Y .star = Y := (rfl)

@[simp]
lemma ordinalSumLeftObj_of (X Y : SimplexCategory) :
    ordinalSumLeftObj Y (.of X) = tensorObjOf X Y := (rfl)

/-- Ordinal sum with a right factor of cardinality `n` adds `n` vertices. -/
@[simp]
lemma len_ordinalSumRightObj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    (ordinalSumRightObj X Y).len = X.len + Y.card := by
  cases Y <;> simp [ordinalSumRightObj, tensorObjOf, Nat.add_assoc]

/-- Ordinal sum with a left factor of cardinality `n` adds `n` vertices. -/
@[simp]
lemma len_ordinalSumLeftObj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    (ordinalSumLeftObj Y X).len = X.card + Y.len := by
  cases X <;> simp [ordinalSumLeftObj, tensorObjOf, Nat.add_right_comm]

end SimplexCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- Ordinal sum, with a nonempty left factor and a possibly empty right factor. -/
@[expose]
noncomputable def ordinalSumRight :
    SimplexCategory × AugmentedSimplexCategory ⥤ SimplexCategory :=
  Functor.Faithful.div ((inclusion.prod (𝟭 _)) ⋙ tensor _) inclusion
    (fun X ↦ ordinalSumRightObj X.1 X.2)
    (fun X ↦ inclusion_obj_ordinalSumRightObj X.1 X.2)
    (fun {X Y} f ↦ inclusion.preimage (eqToHom (inclusion_obj_ordinalSumRightObj X.1 X.2) ≫
      (inclusion.map f.1 ⊗ₘ f.2) ≫ eqToHom (inclusion_obj_ordinalSumRightObj Y.1 Y.2).symm))
    (fun {X Y} {_} ↦ (conj_eqToHom_iff_heq _ _
      (inclusion_obj_ordinalSumRightObj X.1 X.2)
      (inclusion_obj_ordinalSumRightObj Y.1 Y.2)).mp (Functor.map_preimage _ _))

/-- Including ordinal sum on maps gives the augmented tensor map, after the
specified boundary identifications. -/
lemma inclusion_map_ordinalSumRight {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    inclusion.map (ordinalSumRight.map (f ×ₘ g)) =
      eqToHom (inclusion_obj_ordinalSumRightObj X A) ≫ (inclusion.map f ⊗ₘ g) ≫
        eqToHom (inclusion_obj_ordinalSumRightObj Y B).symm :=
  Functor.map_preimage _ _

@[simp]
lemma ordinalSumRight_map_star {X Y : SimplexCategory} (f : X ⟶ Y)
    (g : (.star : AugmentedSimplexCategory) ⟶ .star) :
    ordinalSumRight.map (f ×ₘ g) = f := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumRight f g).trans ?_
  -- At the empty factor the boundary maps are identities and tensorHom returns f.
  -- Normalize both reductions together so rewriting sees the literal ordinal boundaries.
  change (𝟙 (inclusion.obj X) ≫ inclusion.map f ≫ 𝟙 (inclusion.obj Y)) = inclusion.map f
  simp only [Category.id_comp, Category.comp_id]

@[simp]
lemma ordinalSumRight_map_of {X Y A B : SimplexCategory} (f : X ⟶ Y)
    (g : WithInitial.of A ⟶ WithInitial.of B) :
    ordinalSumRight.map (f ×ₘ g) = tensorHomOf f (WithInitial.down g) := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumRight f g).trans ?_
  -- The boundary maps are identities; tensorHom computes as tensorHomOf here.
  rfl

/-- Ordinal sum, with a possibly empty left factor and a nonempty right factor. -/
@[expose]
noncomputable def ordinalSumLeft :
    AugmentedSimplexCategory × SimplexCategory ⥤ SimplexCategory :=
  Functor.Faithful.div (((𝟭 _).prod inclusion) ⋙ tensor _) inclusion
    (fun X ↦ ordinalSumLeftObj X.2 X.1)
    (fun X ↦ inclusion_obj_ordinalSumLeftObj X.2 X.1)
    (fun {X Y} f ↦ inclusion.preimage (eqToHom (inclusion_obj_ordinalSumLeftObj X.2 X.1) ≫
      (f.1 ⊗ₘ inclusion.map f.2) ≫ eqToHom (inclusion_obj_ordinalSumLeftObj Y.2 Y.1).symm))
    (fun {X Y} {_} ↦ (conj_eqToHom_iff_heq _ _
      (inclusion_obj_ordinalSumLeftObj X.2 X.1)
      (inclusion_obj_ordinalSumLeftObj Y.2 Y.1)).mp (Functor.map_preimage _ _))

/-- Including ordinal sum on maps gives the augmented tensor map, after the
specified boundary identifications. -/
lemma inclusion_map_ordinalSumLeft {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (g : X ⟶ Y) (f : A ⟶ B) :
    inclusion.map (ordinalSumLeft.map (f ×ₘ g)) =
      eqToHom (inclusion_obj_ordinalSumLeftObj X A) ≫ (f ⊗ₘ inclusion.map g) ≫
        eqToHom (inclusion_obj_ordinalSumLeftObj Y B).symm :=
  Functor.map_preimage _ _

@[simp]
lemma ordinalSumLeft_map_star {X Y : SimplexCategory} (f : X ⟶ Y)
    (g : (.star : AugmentedSimplexCategory) ⟶ .star) :
    ordinalSumLeft.map (g ×ₘ f) = f := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumLeft f g).trans ?_
  -- At the empty factor the boundary maps are identities and tensorHom returns f.
  -- Normalize both reductions together so rewriting sees the literal ordinal boundaries.
  change (𝟙 (inclusion.obj X) ≫ inclusion.map f ≫ 𝟙 (inclusion.obj Y)) = inclusion.map f
  simp only [Category.id_comp, Category.comp_id]

@[simp]
lemma ordinalSumLeft_map_of {X Y A B : SimplexCategory}
    (f : WithInitial.of X ⟶ WithInitial.of Y) (g : A ⟶ B) :
    ordinalSumLeft.map (f ×ₘ g) = tensorHomOf (WithInitial.down f) g := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumLeft g f).trans ?_
  -- The boundary maps are identities; tensorHom computes as tensorHomOf here.
  rfl

/-- A map from an empty right factor includes the left summand. -/
@[simp]
lemma ordinalSumRight_map_fromStar {X Y : SimplexCategory} (f : X ⟶ Y)
    {B : SimplexCategory} (g : (.star : AugmentedSimplexCategory) ⟶ .of B) :
    ordinalSumRight.map (f ×ₘ g) = f ≫ inl' Y B := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumRight f g).trans ?_
  -- Here tensorHom reduces to f followed by inl'; the right unitor and boundary maps
  -- are identities.
  rfl

/-- A map from an empty left factor includes the right summand. -/
@[simp]
lemma ordinalSumLeft_map_fromStar {X Y : SimplexCategory} (f : X ⟶ Y)
    {B : SimplexCategory} (g : (.star : AugmentedSimplexCategory) ⟶ .of B) :
    ordinalSumLeft.map (g ×ₘ f) = f ≫ inr' B Y := by
  apply inclusion.map_injective
  refine (inclusion_map_ordinalSumLeft f g).trans ?_
  -- Here tensorHom reduces to f followed by inr'; the left unitor and boundary maps
  -- are identities.
  rfl

/-- On vertices in the left summand block, `ordinalSumRight.map` evaluates the first factor
for any morphism of augmented ordinals. -/
lemma ordinalSumRight_map_toOrderHom_val_of_le {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((ordinalSumRightObj X A).len + 1)) (hi : i.val ≤ X.len) :
    ((ordinalSumRight.map (f ×ₘ g)).toOrderHom i).val =
      (f.toOrderHom ⟨i.val, by omega⟩).val := by
  cases A with
  | star =>
    -- `ordinalSumRightObj X .star` is definitionally `X`, so `i` has type `Fin (X.len + 1)`.
    cases B with
    | star =>
      simp only [ordinalSumRight_map_star]
      exact congrArg (fun x ↦ (f.toOrderHom x).val) (Fin.ext rfl)
    | of B₀ =>
      let i₀ : Fin (X.len + 1) := ⟨i.val, by omega⟩
      have h : ((f ≫ inl' Y B₀).toOrderHom i₀).val = (f.toOrderHom i₀).val := by
        simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_eval,
          Fin.val_cast, Fin.val_castAdd]
      exact (congrArg (fun x ↦ ((ordinalSumRight.map (f ×ₘ g)).toOrderHom x).val)
        (Fin.ext rfl : (i : Fin (X.len + 1)) = i₀)).trans
        ((congrArg (fun k ↦ (k.toOrderHom i₀).val)
          (ordinalSumRight_map_fromStar f g)).trans h)
  | of A₀ =>
    cases B with
    | star => exact g.elim
    | of B₀ =>
      -- `ordinalSumRightObj X (.of A₀)` is definitionally
      -- `tensorObjOf X A₀ = ⦋X.len + A₀.len + 1⦌`, so `i` has type
      -- `Fin (X.len + (A₀.len + 1) + 1)`.
      simp only [ordinalSumRight_map_of]
      have h := congrArg Fin.val (tensorHomOf_apply_castAdd f (WithInitial.down g)
        ⟨i.val, by omega⟩)
      have hi₀ : ((⟨i.val, by omega⟩ : Fin (X.len + 1)).castAdd (A₀.len + 1)).cast
          (Nat.succ_add X.len (A₀.len + 1)) = i := Fin.ext rfl
      rw [hi₀] at h
      exact h.trans (Fin.val_cast _ _)

/-- A vertex index in a right ordinal sum is strictly less than `X.len + A.card + 1`. -/
lemma val_lt_of_ordinalSumRightObj {X : SimplexCategory} {A : AugmentedSimplexCategory}
    (i : Fin ((ordinalSumRightObj X A).len + 1)) :
    i.val < X.len + A.card + 1 :=
  lt_of_lt_of_eq i.isLt (congrArg (· + 1) (len_ordinalSumRightObj X A))

/-- On vertices strictly after the left summand block, `ordinalSumRight.map` evaluates
the shifted augmented-ordinal map. -/
lemma ordinalSumRight_map_toOrderHom_val_of_lt {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((ordinalSumRightObj X A).len + 1)) (hi : X.len < i.val) :
    ((ordinalSumRight.map (f ×ₘ g)).toOrderHom i).val =
      Y.len + 1 + (_root_.AugmentedSimplexCategory.toOrderHom g
        ⟨i.val - (X.len + 1), by have := val_lt_of_ordinalSumRightObj i; omega⟩).val := by
  have hilt := val_lt_of_ordinalSumRightObj i
  cases A with
  | star =>
    simp only [card_star] at hilt
    omega
  | of A₀ =>
    cases B with
    | star => exact g.elim
    | of B₀ =>
      -- `ordinalSumRightObj X (.of A₀)` is definitionally
      -- `tensorObjOf X A₀ = ⦋X.len + A₀.len + 1⦌`, so `i` has type
      -- `Fin (X.len + (A₀.len + 1) + 1)`.
      simp only [card_of] at hilt
      simp only [ordinalSumRight_map_of]
      let i₁ : Fin (A₀.len + 1) := ⟨i.val - (X.len + 1), by omega⟩
      have h := congrArg Fin.val (tensorHomOf_apply_natAdd f (WithInitial.down g) i₁)
      have hi₁ : (i₁.natAdd (X.len + 1)).cast (Nat.succ_add X.len (A₀.len + 1)) = i :=
        Fin.ext (by dsimp [i₁]; omega)
      rw [hi₁] at h
      simp only [Fin.val_cast, Fin.val_natAdd] at h
      refine h.trans ?_
      rw [_root_.AugmentedSimplexCategory.toOrderHom_of]
      exact congrArg (fun x ↦ Y.len + 1 + ((WithInitial.down g).toOrderHom x).val)
        (Fin.ext (by dsimp [i₁]))

/-- A vertex index in a left ordinal sum is strictly less than `A.card + X.len + 1`. -/
lemma val_lt_of_ordinalSumLeftObj {X : SimplexCategory} {A : AugmentedSimplexCategory}
    (i : Fin ((ordinalSumLeftObj X A).len + 1)) :
    i.val < A.card + X.len + 1 :=
  lt_of_lt_of_eq i.isLt (congrArg (· + 1) (len_ordinalSumLeftObj X A))

/-- On vertices strictly before the right summand block, `ordinalSumLeft.map` evaluates
the augmented-ordinal map. -/
lemma ordinalSumLeft_map_toOrderHom_val_of_lt {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : A ⟶ B) (g : X ⟶ Y)
    (i : Fin ((ordinalSumLeftObj X A).len + 1)) (hi : i.val < A.card) :
    ((ordinalSumLeft.map (f ×ₘ g)).toOrderHom i).val =
      (_root_.AugmentedSimplexCategory.toOrderHom f ⟨i.val, hi⟩).val := by
  cases A with
  | star =>
    simp only [card_star] at hi
    omega
  | of A₀ =>
    cases B with
    | star => exact f.elim
    | of B₀ =>
      simp only [ordinalSumLeft_map_of]
      let i₀ : Fin (A₀.len + 1) := ⟨i.val, hi⟩
      have h := congrArg Fin.val (tensorHomOf_apply_castAdd (WithInitial.down f) g i₀)
      have hi₀ : (i₀.castAdd (X.len + 1)).cast (Nat.succ_add A₀.len (X.len + 1)) = i :=
        Fin.ext rfl
      rw [hi₀] at h
      refine h.trans ?_
      simp only [Fin.val_cast, Fin.val_castAdd, _root_.AugmentedSimplexCategory.toOrderHom_of]
      exact congrArg (fun x ↦ ((WithInitial.down f).toOrderHom x).val) (Fin.ext rfl)

/-- On vertices in the right summand block, `ordinalSumLeft.map` evaluates the shifted
nonempty-ordinal map for any morphism of augmented ordinals. -/
lemma ordinalSumLeft_map_toOrderHom_val_of_ge {X Y : SimplexCategory}
    {A B : AugmentedSimplexCategory} (f : A ⟶ B) (g : X ⟶ Y)
    (i : Fin ((ordinalSumLeftObj X A).len + 1)) (hi : A.card ≤ i.val) :
    ((ordinalSumLeft.map (f ×ₘ g)).toOrderHom i).val =
      B.card + (g.toOrderHom
        ⟨i.val - A.card, by have := val_lt_of_ordinalSumLeftObj i; omega⟩).val := by
  have hilt := val_lt_of_ordinalSumLeftObj i
  cases A with
  | star =>
    -- `ordinalSumLeftObj X .star` is definitionally `X`, so `i` has type `Fin (X.len + 1)`.
    cases B with
    | star =>
      simp only [ordinalSumLeft_map_star, card_star, Nat.zero_add, Nat.sub_zero]
      exact congrArg (fun x ↦ (g.toOrderHom x).val) (Fin.ext rfl)
    | of B₀ =>
      let i₀ : Fin (X.len + 1) := ⟨i.val, by simp only [card_star] at hilt; omega⟩
      have h : ((g ≫ inr' B₀ Y).toOrderHom i₀).val =
          (B₀.len + 1) + (g.toOrderHom i₀).val := by
        simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inr'_eval,
          Fin.val_cast, Fin.val_natAdd]
      calc
        ((ordinalSumLeft.map (f ×ₘ g)).toOrderHom i).val
          = ((ordinalSumLeft.map (f ×ₘ g)).toOrderHom i₀).val :=
              congrArg (fun x ↦ ((ordinalSumLeft.map (f ×ₘ g)).toOrderHom x).val) (Fin.ext rfl)
        _ = ((g ≫ inr' B₀ Y).toOrderHom i₀).val :=
              congrArg (fun k ↦ (k.toOrderHom i₀).val) (ordinalSumLeft_map_fromStar g f)
        _ = (B₀.len + 1) + (g.toOrderHom i₀).val := h
        _ = _ := by
              simp only [card_of, card_star, Nat.sub_zero]
              exact congrArg (fun x ↦ (B₀.len + 1) + (g.toOrderHom x).val) (Fin.ext rfl)
  | of A₀ =>
    cases B with
    | star => exact f.elim
    | of B₀ =>
      simp only [card_of] at hilt hi ⊢
      simp only [ordinalSumLeft_map_of]
      let i₁ : Fin (X.len + 1) := ⟨i.val - (A₀.len + 1), by omega⟩
      have h := congrArg Fin.val (tensorHomOf_apply_natAdd (WithInitial.down f) g i₁)
      have hi₁ : (i₁.natAdd (A₀.len + 1)).cast (Nat.succ_add A₀.len (X.len + 1)) = i :=
        Fin.ext (by dsimp [i₁]; omega)
      rw [hi₁] at h
      exact h.trans (by simp [i₁])

end TauCeti.SimplexCategory

namespace AugmentedSimplexCategory

/-- The cardinality of an ordinal sum is the sum of the cardinalities, including
when a factor is empty. -/
@[simp]
lemma card_tensorObj (A B : AugmentedSimplexCategory) : (A ⊗ B).card = A.card + B.card := by
  cases A <;> cases B <;> simp [MonoidalCategoryStruct.tensorObj, tensorObj, tensorObjOf,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end AugmentedSimplexCategory

namespace SimplexCategory

@[simp]
lemma ordinalSumRight_obj (X : SimplexCategory) (Y : AugmentedSimplexCategory) :
    TauCeti.SimplexCategory.ordinalSumRight.obj (X, Y) = ordinalSumRightObj X Y := (rfl)

@[simp]
lemma ordinalSumLeft_obj (Y : SimplexCategory) (X : AugmentedSimplexCategory) :
    TauCeti.SimplexCategory.ordinalSumLeft.obj (X, Y) = ordinalSumLeftObj Y X := (rfl)

/-- Reassociation of an ordinal sum with a nonempty first factor. -/
lemma ordinalSumRightObj_assoc (X : SimplexCategory) (A B : AugmentedSimplexCategory) :
    ordinalSumRightObj (ordinalSumRightObj X A) B = ordinalSumRightObj X (A ⊗ B) := by
  ext
  simp [Nat.add_assoc]

/-- Reassociation of an ordinal sum with a nonempty last factor. -/
lemma ordinalSumLeftObj_assoc (X : SimplexCategory) (A B : AugmentedSimplexCategory) :
    ordinalSumLeftObj (ordinalSumLeftObj X B) A = ordinalSumLeftObj X (A ⊗ B) := by
  ext
  simp [Nat.add_assoc]

end SimplexCategory

namespace AugmentedSimplexCategory

/-- The right summand inclusion shifts a vertex by the cardinality of the left summand. -/
@[simp]
lemma toOrderHom_inr_val (X Y : AugmentedSimplexCategory) (i : Fin Y.card) :
    (toOrderHom (inr X Y) i).val = X.card + i.val := by
  cases Y with
  | star => exact i.elim0
  | of Y =>
    cases X with
    | star =>
      simp only [inr, MonoidalCategoryStruct.whiskerRight,
        MonoidalCategoryStruct.leftUnitor, tensorHom, leftUnitor, Iso.refl_inv]
      -- `erw` unfolds the augmented tensor and inclusion wrappers to expose the identity.
      erw [Category.id_comp, toOrderHom_id]
      simp only [card_star, Nat.zero_add]
      -- The remaining coercion is the identity order hom on the nonempty ordinal.
      erw [OrderHom.id_coe]
      rfl
    | of X =>
      -- `erw` unfolds the augmented inclusion to Mathlib's nonempty simplex inclusion.
      -- The resulting Fin casts and natAdd compute to the sum of the vertex values.
      erw [toOrderHom_of, inr'_eval]
      rfl

/-- Left ordinal sum with a sum is the composite of the two left-sum functors,
with the right summand applied first. This is an equality of functors. -/
lemma tensorLeft_tensor (X Y : AugmentedSimplexCategory) :
    tensorLeft (X ⊗ Y) = tensorLeft Y ⋙ tensorLeft X := by
  refine Functor.ext_of_iso (tensorLeftTensor X Y) (fun Z ↦ ?_) (fun Z ↦ ?_)
  · -- Evaluate the left-tensor functors to compare the cardinalities of their objects.
    change (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
    rw [← ofCard_card ((X ⊗ Y) ⊗ Z), ← ofCard_card (X ⊗ (Y ⊗ Z))]
    simp only [card_tensorObj, Nat.add_assoc]
  · -- The associator is eqToHom on three nonempty ordinals and the identity otherwise.
    cases X <;> cases Y <;> cases Z <;> rfl

end AugmentedSimplexCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- Concatenate two nonempty ordinals by restricting the right ordinal sum. -/
@[expose]
noncomputable def ordinalSum : SimplexCategory × SimplexCategory ⥤ SimplexCategory :=
  (𝟭 SimplexCategory).prod inclusion ⋙ TauCeti.SimplexCategory.ordinalSumRight

@[simp]
lemma ordinalSum_obj (X : SimplexCategory × SimplexCategory) :
    ordinalSum.obj X = tensorObjOf X.1 X.2 :=
  ordinalSumRightObj_of X.1 X.2

/-- The number of vertices of an ordinal sum is the sum of the two numbers of vertices. -/
lemma len_ordinalSum_obj (X : SimplexCategory × SimplexCategory) :
    (ordinalSum.obj X).len = X.1.len + X.2.len + 1 :=
  congrArg len (ordinalSum_obj X)

@[simp]
lemma ordinalSum_map {X Y : SimplexCategory × SimplexCategory} (f : X ⟶ Y) :
    ordinalSum.map f = tensorHomOf f.1 f.2 :=
  TauCeti.SimplexCategory.ordinalSumRight_map_of f.1 (inclusion.map f.2)

end TauCeti.SimplexCategory
