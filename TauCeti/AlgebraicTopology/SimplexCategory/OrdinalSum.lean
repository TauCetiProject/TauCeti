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
order of the two blocks in both adjoints. The file also exports strict-monoidal
associator, left-unitor, and whiskering reassociation formulas for
`AugmentedSimplexCategory`.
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

/-- On the first vertex block, the numerical value of `tensorHomOf f g` equals that of `f`,
for any proof casting the block index into the ordinal sum. -/
lemma tensorHomOf_apply_castAdd_val {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (X.len + 1)) {h : (X.len + 1) + (A.len + 1) = (tensorObjOf X A).len + 1} :
    ((tensorHomOf f g).toOrderHom (Fin.cast h (i.castAdd (A.len + 1)))).val =
      (f.toOrderHom i).val :=
  congrArg Fin.val (tensorHomOf_apply_castAdd f g i)

/-- On the second vertex block, the numerical value of `tensorHomOf f g` shifts that of `g`
by `Y.len + 1`, for any proof casting the block index into the ordinal sum. -/
lemma tensorHomOf_apply_natAdd_val {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin (A.len + 1)) {h : (X.len + 1) + (A.len + 1) = (tensorObjOf X A).len + 1} :
    ((tensorHomOf f g).toOrderHom (Fin.cast h (i.natAdd (X.len + 1)))).val =
      Y.len + 1 + (g.toOrderHom i).val :=
  congrArg Fin.val (tensorHomOf_apply_natAdd f g i)

/-- Case split on a vertex of an ordinal sum `tensorObjOf A B`, separating the left block
`Fin (A.len + 1)` from the right block `Fin (B.len + 1)`. -/
lemma tensorObjOf_fin_cases {A B : SimplexCategory}
    {motive : Fin ((tensorObjOf A B).len + 1) → Prop}
    (left : ∀ k : Fin (A.len + 1),
      motive (Fin.cast (Nat.succ_add A.len (B.len + 1)) (k.castAdd (B.len + 1))))
    (right : ∀ k : Fin (B.len + 1),
      motive (Fin.cast (Nat.succ_add A.len (B.len + 1)) (k.natAdd (A.len + 1))))
    (i : Fin ((tensorObjOf A B).len + 1)) : motive i := by
  obtain ⟨i', rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add A.len (B.len + 1))).surjective i
  exact Fin.addCases left right i'

/-- Including `tensorHomOf f g` into `AugmentedSimplexCategory` is the monoidal tensor product
of the included morphisms. -/
lemma inclusion_map_tensorHomOf {X Y A B : SimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    inclusion.map (tensorHomOf f g) = inclusion.map f ⊗ₘ inclusion.map g := rfl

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

/-- Ordinal sums associate strictly on objects of `AugmentedSimplexCategory`. -/
lemma tensorObj_assoc (X Y Z : AugmentedSimplexCategory) :
    (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  card_injective (by simp only [card_tensorObj, Nat.add_assoc])

/-- Ordinal sums commute on objects of `AugmentedSimplexCategory`. -/
lemma tensorObj_comm (X Y : AugmentedSimplexCategory) :
    X ⊗ Y = Y ⊗ X :=
  card_injective (by simp only [card_tensorObj, Nat.add_comm])

/-- Tensoring on the left with the empty ordinal is the identity on objects. -/
@[simp]
lemma star_tensorObj (X : AugmentedSimplexCategory) :
    (.star : AugmentedSimplexCategory) ⊗ X = X := by
  cases X <;> rfl

/-- The monoidal associator in `AugmentedSimplexCategory` is an equality transport. -/
lemma associator_hom_eq_eqToHom (X Y Z : AugmentedSimplexCategory) :
    (α_ X Y Z).hom = eqToHom (tensorObj_assoc X Y Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- The monoidal left unitor in `AugmentedSimplexCategory` is an equality transport. -/
lemma leftUnitor_hom_eq_eqToHom (X : AugmentedSimplexCategory) :
    (λ_ X).hom = eqToHom (star_tensorObj X) := by
  cases X <;> rfl

/-- Left whiskering by the empty ordinal is conjugation by object transports. -/
lemma star_whiskerLeft {X Y : AugmentedSimplexCategory} (φ : X ⟶ Y) :
    (.star : AugmentedSimplexCategory) ◁ φ =
      eqToHom (star_tensorObj X) ≫ φ ≫ eqToHom (star_tensorObj Y).symm := by
  have hnat : ((.star : AugmentedSimplexCategory) ◁ φ) ≫ (λ_ Y).hom = (λ_ X).hom ≫ φ :=
    leftUnitor_naturality φ
  rw [leftUnitor_hom_eq_eqToHom, leftUnitor_hom_eq_eqToHom, comp_eqToHom_iff, Category.assoc]
    at hnat
  exact hnat

/-- Reassociating left whiskering inside right whiskering in `AugmentedSimplexCategory`. -/
lemma whiskerLeft_whiskerRight (X : AugmentedSimplexCategory)
    {Y Z : AugmentedSimplexCategory} (h : Y ⟶ Z) (W : AugmentedSimplexCategory) :
    (X ◁ h) ▷ W =
      eqToHom (tensorObj_assoc X Y W) ≫ (X ◁ (h ▷ W)) ≫
        eqToHom (tensorObj_assoc X Z W).symm := by
  have hnat := associator_naturality_middle X h W
  rw [associator_hom_eq_eqToHom, associator_hom_eq_eqToHom, comp_eqToHom_iff, Category.assoc]
    at hnat
  exact hnat

/-- Reassociating nested right whiskering in `AugmentedSimplexCategory`. -/
lemma whiskerRight_whiskerRight {X Y : AugmentedSimplexCategory} (h : X ⟶ Y)
    (Z W : AugmentedSimplexCategory) :
    (h ▷ Z) ▷ W =
      eqToHom (tensorObj_assoc X Z W) ≫ (h ▷ (Z ⊗ W)) ≫
        eqToHom (tensorObj_assoc Y Z W).symm := by
  have hnat := associator_naturality_left h Z W
  rw [associator_hom_eq_eqToHom, associator_hom_eq_eqToHom, comp_eqToHom_iff, Category.assoc]
    at hnat
  exact hnat

/-- Left ordinal sum with a sum is the composite of the two left-sum functors,
with the right summand applied first. This is an equality of functors. -/
lemma tensorLeft_tensor (X Y : AugmentedSimplexCategory) :
    tensorLeft (X ⊗ Y) = tensorLeft Y ⋙ tensorLeft X :=
  Functor.ext_of_iso (tensorLeftTensor X Y)
    (fun Z ↦ tensorObj_assoc X Y Z)
    (fun Z ↦ associator_hom_eq_eqToHom X Y Z)

end AugmentedSimplexCategory
