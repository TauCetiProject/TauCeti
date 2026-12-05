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
-/

public section

open CategoryTheory MonoidalCategory Simplicial AugmentedSimplexCategory
open scoped CategoryTheory.Prod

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

private lemma hom_heq_of_len_eq {X₁ Y₁ X₂ Y₂ : SimplexCategory}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (h : ∀ k : Fin (X₁.len + 1),
      (f.toOrderHom k).val = (g.toOrderHom (Fin.cast (congrArg (fun T ↦ T.len + 1) hX) k)).val) :
    HEq f g := by
  subst hX hY
  apply heq_of_eq
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k; apply Fin.ext
  exact h k

private lemma δ_toOrderHom_val {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom k).val = if k.val < i.val then k.val else k.val + 1 := by
  have hdef : (SimplexCategory.δ i).toOrderHom k = i.succAbove k := rfl
  rw [hdef]
  by_cases h : k.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i k h]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc i k (not_lt.mp h)]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]

private lemma σ_toOrderHom_val {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    ((SimplexCategory.σ i).toOrderHom k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  have hdef : (SimplexCategory.σ i).toOrderHom k = i.predAbove k := rfl
  rw [hdef]
  by_cases h : k ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc i k h]
    simp only [Fin.le_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.predAbove_of_castSucc_lt i k (not_le.mp h)]
    simp only [Fin.le_def, Fin.val_castSucc] at h
    simp [h]

/-- Appending an identity ordinal to a coface preserves its skipped vertex index. -/
lemma ordinalSumRight_map_δ_id {a : ℕ} (i : Fin (a + 2)) (A : AugmentedSimplexCategory) :
    ordinalSumRight.map (X := (⦋a⦌, A)) (Y := (⦋a + 1⦌, A))
        (SimplexCategory.δ i ×ₘ 𝟙 A) =
      eqToHom (by ext; simp) ≫
        SimplexCategory.δ (n := a + A.card) ⟨i.val, by omega⟩ ≫
        eqToHom (by ext; simp; omega) := by
  cases A with
  | star =>
    rw [ordinalSumRight_map_star]
    apply eq_of_heq
    -- Strip boundary transports so both sides reduce to the same face map at `a + 0 = a`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rfl
  | of B =>
    rw [ordinalSumRight_map_of]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares `tensorHomOf` directly with `δ`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp; omega) (by ext; simp; omega) fun k ↦ ?_
    rw [δ_toOrderHom_val]
    simp only [WithInitial.down_id, Fin.val_cast]
    by_cases hk : k.val < a + 1
    · have hk' : k = ((⟨k.val, hk⟩ : Fin (a + 1)).castAdd (B.len + 1)).cast
          (Nat.succ_add a (B.len + 1)) := Fin.ext rfl
      conv_lhs => rw [hk', tensorHomOf_apply_castAdd]
      erw [Fin.val_cast, Fin.val_castAdd, δ_toOrderHom_val]
    · have hk_lt : k.val < a + 1 + (B.len + 1) := by
        have := k.isLt
        simp only [tensorObjOf, SimplexCategory.len_mk] at this
        omega
      have hk' : k = ((⟨k.val - (a + 1), by omega⟩ : Fin (B.len + 1)).natAdd
          (a + 1)).cast (Nat.succ_add a (B.len + 1)) := Fin.ext (by simp; omega)
      conv_lhs => rw [hk', tensorHomOf_apply_natAdd]
      erw [Fin.val_cast, Fin.val_natAdd]
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      split_ifs <;> omega

/-- Appending an identity ordinal to a codegeneracy preserves its collapsed vertex index. -/
lemma ordinalSumRight_map_σ_id {a : ℕ} (i : Fin (a + 1)) (A : AugmentedSimplexCategory) :
    ordinalSumRight.map (X := (⦋a + 1⦌, A)) (Y := (⦋a⦌, A))
        (SimplexCategory.σ i ×ₘ 𝟙 A) =
      eqToHom (by ext; simp; omega) ≫
        SimplexCategory.σ (n := a + A.card) ⟨i.val, by omega⟩ ≫
        eqToHom (by ext; simp) := by
  cases A with
  | star =>
    rw [ordinalSumRight_map_star]
    apply eq_of_heq
    -- Strip boundary transports so both sides reduce to the same degeneracy at `a + 0 = a`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rfl
  | of B =>
    rw [ordinalSumRight_map_of]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares `tensorHomOf` directly with `σ`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp; omega) (by ext; simp; omega) fun k ↦ ?_
    rw [σ_toOrderHom_val]
    simp only [WithInitial.down_id, Fin.val_cast]
    by_cases hk : k.val < a + 2
    · have hk' : k = ((⟨k.val, hk⟩ : Fin (a + 2)).castAdd (B.len + 1)).cast
          (Nat.succ_add (a + 1) (B.len + 1)) := Fin.ext rfl
      conv_lhs => rw [hk', tensorHomOf_apply_castAdd]
      erw [Fin.val_cast, Fin.val_castAdd, σ_toOrderHom_val]
    · have hk_lt : k.val < a + 2 + (B.len + 1) := by
        have := k.isLt
        simp only [tensorObjOf, SimplexCategory.len_mk] at this
        omega
      have hk' : k = ((⟨k.val - (a + 2), by omega⟩ : Fin (B.len + 1)).natAdd
          (a + 2)).cast (Nat.succ_add (a + 1) (B.len + 1)) := Fin.ext (by simp; omega)
      conv_lhs => rw [hk', tensorHomOf_apply_natAdd]
      erw [Fin.val_cast, Fin.val_natAdd]
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      split_ifs <;> omega

/-- Prepending an identity ordinal to a coface shifts its skipped vertex index by the
left ordinal's cardinality. -/
lemma ordinalSumLeft_map_id_δ (A : AugmentedSimplexCategory) {a : ℕ} (i : Fin (a + 2)) :
    ordinalSumLeft.map (X := (A, ⦋a⦌)) (Y := (A, ⦋a + 1⦌))
        (𝟙 A ×ₘ SimplexCategory.δ i) =
      eqToHom (by ext; simp) ≫
        SimplexCategory.δ (n := A.card + a) ⟨A.card + i.val, by omega⟩ ≫
        eqToHom (by ext; simp [Nat.add_assoc]) := by
  cases A with
  | star =>
    rw [ordinalSumLeft_map_star]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares both sides at `0 + a = a`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp) (by ext; simp) fun k ↦ ?_
    rw [δ_toOrderHom_val, δ_toOrderHom_val]
    have hcast : (Fin.cast (congrArg (fun T : _root_.SimplexCategory ↦ T.len + 1)
        (by ext; simp : ⦋a⦌ = ⦋AugmentedSimplexCategory.card .star + a⦌)) k).val = k.val := rfl
    rw [hcast]
    simp [AugmentedSimplexCategory.card_star]
  | of B =>
    rw [ordinalSumLeft_map_of]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares `tensorHomOf` directly with `δ`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp; omega) (by ext; simp; omega) fun k ↦ ?_
    rw [δ_toOrderHom_val]
    have hkcast : (Fin.cast (congrArg (fun T : _root_.SimplexCategory ↦ T.len + 1)
        (by ext; simp; omega :
          tensorObjOf B ⦋a⦌ = ⦋AugmentedSimplexCategory.card (WithInitial.of B) + a⦌)) k).val =
        k.val := rfl
    rw [hkcast]
    simp only [WithInitial.down_id, AugmentedSimplexCategory.card_of]
    by_cases hk : k.val < B.len + 1
    · have hk' : k = ((⟨k.val, hk⟩ : Fin (B.len + 1)).castAdd (a + 1)).cast
          (Nat.succ_add B.len (a + 1)) := Fin.ext rfl
      conv_lhs => rw [hk', tensorHomOf_apply_castAdd]
      erw [Fin.val_cast, Fin.val_castAdd]
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      split_ifs <;> omega
    · have hk_lt : k.val < B.len + 1 + (a + 1) := by
        have := k.isLt
        simp only [tensorObjOf, SimplexCategory.len_mk] at this
        omega
      have hk' : k = ((⟨k.val - (B.len + 1), by omega⟩ : Fin (a + 1)).natAdd
          (B.len + 1)).cast (Nat.succ_add B.len (a + 1)) := Fin.ext (by simp; omega)
      conv_lhs => rw [hk', tensorHomOf_apply_natAdd]
      erw [Fin.val_cast, Fin.val_natAdd, δ_toOrderHom_val]
      have hcmp_iff : k.val - (B.len + 1) < i.val ↔ k.val < B.len + 1 + i.val := by omega
      by_cases hcmp : k.val < B.len + 1 + i.val <;>
        simp [hcmp, hcmp_iff] <;> omega

/-- Prepending an identity ordinal to a codegeneracy shifts its collapsed vertex index by the
left ordinal's cardinality. -/
lemma ordinalSumLeft_map_id_σ (A : AugmentedSimplexCategory) {a : ℕ} (i : Fin (a + 1)) :
    ordinalSumLeft.map (X := (A, ⦋a + 1⦌)) (Y := (A, ⦋a⦌))
        (𝟙 A ×ₘ SimplexCategory.σ i) =
      eqToHom (by ext; simp [Nat.add_assoc]) ≫
        SimplexCategory.σ (n := A.card + a) ⟨A.card + i.val, by omega⟩ ≫
        eqToHom (by ext; simp) := by
  cases A with
  | star =>
    rw [ordinalSumLeft_map_star]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares both sides at `0 + a = a`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp) (by ext; simp) fun k ↦ ?_
    rw [σ_toOrderHom_val, σ_toOrderHom_val]
    have hcast : (Fin.cast (congrArg (fun T : _root_.SimplexCategory ↦ T.len + 1)
        (by ext; simp : ⦋a + 1⦌ = ⦋AugmentedSimplexCategory.card .star + a + 1⦌)) k).val =
        k.val := rfl
    rw [hcast]
    simp [AugmentedSimplexCategory.card_star]
  | of B =>
    rw [ordinalSumLeft_map_of]
    apply eq_of_heq
    -- Strip boundary transports so `hom_heq_of_len_eq` compares `tensorHomOf` directly with `σ`.
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine hom_heq_of_len_eq (by ext; simp; omega) (by ext; simp; omega) fun k ↦ ?_
    rw [σ_toOrderHom_val]
    have hkcast : (Fin.cast (congrArg (fun T : _root_.SimplexCategory ↦ T.len + 1)
        (by ext; simp; omega :
          tensorObjOf B ⦋a + 1⦌ =
            ⦋AugmentedSimplexCategory.card (WithInitial.of B) + a + 1⦌)) k).val =
        k.val := rfl
    rw [hkcast]
    simp only [WithInitial.down_id, AugmentedSimplexCategory.card_of]
    by_cases hk : k.val < B.len + 1
    · have hk' : k = ((⟨k.val, hk⟩ : Fin (B.len + 1)).castAdd (a + 2)).cast
          (Nat.succ_add B.len (a + 2)) := Fin.ext rfl
      conv_lhs => rw [hk', tensorHomOf_apply_castAdd]
      erw [Fin.val_cast, Fin.val_castAdd]
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      split_ifs <;> omega
    · have hk_lt : k.val < B.len + 1 + (a + 2) := by
        have := k.isLt
        simp only [tensorObjOf, SimplexCategory.len_mk] at this
        omega
      have hk' : k = ((⟨k.val - (B.len + 1), by omega⟩ : Fin (a + 2)).natAdd
          (B.len + 1)).cast (Nat.succ_add B.len (a + 2)) := Fin.ext (by simp; omega)
      conv_lhs => rw [hk', tensorHomOf_apply_natAdd]
      erw [Fin.val_cast, Fin.val_natAdd, σ_toOrderHom_val]
      have hcmp_iff : k.val - (B.len + 1) ≤ i.val ↔ k.val ≤ B.len + 1 + i.val := by omega
      by_cases hcmp : k.val ≤ B.len + 1 + i.val <;>
        simp [hcmp, hcmp_iff] <;> omega

end TauCeti.SimplexCategory
