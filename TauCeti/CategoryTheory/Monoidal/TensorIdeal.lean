/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough

/-!
# Classes of objects that absorb tensor factors

Let `P` be a class of objects of a monoidal category that is closed under isomorphisms and under
left tensoring by arbitrary objects, that is, `TensorLE ⊤ P P`. Then `P` is the whole category
exactly when it contains the tensor unit. In a braided category, `P` is also closed under right
tensoring by arbitrary objects. With an object, `P` contains its nonzero tensor powers. Thick tensor
ideals are the main example.

The class `P₁.tensorProduct P₂` of the objects isomorphic to a tensor product `X₁ ⊗ X₂`, with `X₁`
in `P₁` and `X₂` in `P₂`, is the smallest class `Q` closed under isomorphisms with
`TensorLE P₁ P₂ Q`.

## Main declarations

* `CategoryTheory.ObjectProperty.tensorLE_inverseImage_unmopFunctor`: `TensorLE` in the monoidal
  opposite;
* `CategoryTheory.ObjectProperty.prop_tensor_right`: absorption on the right in a braided category;
* `CategoryTheory.ObjectProperty.eq_top_iff_prop_unit`: the criterion for the whole category;
* `CategoryTheory.ObjectProperty.prop_tensorPow_succ`: a class closed under tensor products contains
  the positive tensor powers of its objects;
* `CategoryTheory.ObjectProperty.prop_tensorPow`: closure under nonzero tensor powers;
* `CategoryTheory.ObjectProperty.prop_tensorPow_iff_of_prop_tensor_tensor` and
  `CategoryTheory.ObjectProperty.prop_iff_exists_prop_tensorPow`: detection of an object by its
  tensor powers;
* `CategoryTheory.ObjectProperty.FactorsThrough.whiskerLeft_tensorHom_left` and
  `CategoryTheory.ObjectProperty.FactorsThrough.whiskerLeft_tensorHom_right`: in a braided category,
  the morphisms that act on an object as a morphism factoring through `P` absorb tensor factors;
* `CategoryTheory.ObjectProperty.tensorLE_swap`: `TensorLE` is symmetric in a braided category;
* `CategoryTheory.ObjectProperty.isZero_tensorObj_of_rightOrthogonal`: in a braided category, if `P`
  and its right orthogonal are tensor ideals, then `E ⊗ F = 0` for `E` in `P` and `F` in the right
  orthogonal;
* `CategoryTheory.ObjectProperty.tensorProduct`: the class of tensor products of two classes, with
  its universal property `CategoryTheory.ObjectProperty.tensorProduct_le_iff`.
-/

public section

namespace CategoryTheory.ObjectProperty

open MonoidalCategory TauCeti

universe w

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- In the monoidal opposite the tensor products of two classes are taken in the other order. -/
instance tensorLE_inverseImage_unmopFunctor (P₁ P₂ Q : ObjectProperty C) [TensorLE P₁ P₂ Q] :
    TensorLE (P₂.inverseImage (unmopFunctor C)) (P₁.inverseImage (unmopFunctor C))
      (Q.inverseImage (unmopFunctor C)) :=
  -- `unmop (X ⊗ Y)` unfolds to `unmop Y ⊗ unmop X`.
  ⟨fun _ _ h₂ h₁ ↦ prop_tensor (P₁ := P₁) (P₂ := P₂) h₁ h₂⟩

/-- In a braided category, if left tensoring by arbitrary objects carries `P` into `Q`, then so
does right tensoring by arbitrary objects. -/
lemma prop_tensor_right [BraidedCategory C] {P Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P Q] {X : C} (hX : P X) (Y : C) : Q (X ⊗ Y) :=
  Q.prop_of_iso (β_ Y X) (prop_tensor_of_tensorLE_top Y hX)

/-- A class closed under isomorphisms and arbitrary left tensoring is the entire category
exactly when it contains the tensor unit. -/
lemma eq_top_iff_prop_unit (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P P] : P = ⊤ ↔ P (𝟙_ C) :=
  ⟨fun h ↦ h ▸ trivial, P.eq_top_of_prop_unit⟩

/-- A class closed under isomorphisms and tensor products contains the positive tensor powers of
its objects. -/
lemma prop_tensorPow_succ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [TensorLE P P P]
    {X : C} (hX : P X) (n : ℕ) : P (tensorPow X (n + 1)) := by
  induction n with
  | zero => exact P.prop_of_iso (ρ_ X).symm hX
  | succ n ih => exact prop_tensor hX ih

/-- A class closed under isomorphisms and arbitrary left tensoring contains the `n`-th tensor power
of each of its objects, for `n ≠ 0`. -/
lemma prop_tensorPow (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P P] {X : C} (hX : P X) {n : ℕ} (hn : n ≠ 0) :
    P (tensorPow X n) := by
  have : TensorLE P P P := ⟨fun _ _ _ h ↦ prop_tensor (P₁ := ⊤) trivial h⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact P.prop_tensorPow_succ hX n

/-- Let `P` be closed under isomorphisms and arbitrary left tensoring, and suppose that `P` contains
`X ⊗ Z` as soon as it contains `(X ⊗ Z) ⊗ Z`. For `n ≠ 0`, `P` contains the `n`-th tensor power of
`Z` exactly when it contains `Z`. -/
lemma prop_tensorPow_iff_of_prop_tensor_tensor (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P P] {Z : C} (h : ∀ X, P ((X ⊗ Z) ⊗ Z) → P (X ⊗ Z)) {n : ℕ}
    (hn : n ≠ 0) : P (tensorPow Z n) ↔ P Z := by
  refine ⟨fun hP ↦ ?_, fun hZ ↦ P.prop_tensorPow hZ hn⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => exact P.prop_of_iso (ρ_ Z) hP
  | succ n ih =>
    let e := tensorPowSuccIso Z n
    exact ih (P.prop_of_iso e (h _ (P.prop_of_iso
      (whiskerRightIso e Z ≪≫ tensorPowSuccIso Z (n + 1)).symm hP)))

/-- Let `P` be closed under isomorphisms and arbitrary left tensoring, and suppose that `P` contains
`X ⊗ Z` as soon as it contains `(X ⊗ Z) ⊗ Z`. Then `P` contains `Z` exactly when it contains a
tensor power of `Z`. -/
lemma prop_iff_exists_prop_tensorPow (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [TensorLE (⊤ : ObjectProperty C) P P] {Z : C} (h : ∀ X, P ((X ⊗ Z) ⊗ Z) → P (X ⊗ Z)) :
    P Z ↔ ∃ n : ℕ, P (tensorPow Z n) := by
  refine ⟨fun hZ ↦ ⟨1, P.prop_tensorPow hZ one_ne_zero⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  obtain rfl | hn₀ := eq_or_ne n 0
  · exact (P.eq_top_of_prop_unit hn).ge Z trivial
  · exact (P.prop_tensorPow_iff_of_prop_tensor_tensor h hn₀).1 hn

/-- If left tensoring by objects of `P` carries `Q₁ i` into `Q₂ i` for each `i`, then it carries the
intersection of the classes `Q₁ i` into that of the classes `Q₂ i`. -/
instance tensorLE_iInf {ι : Sort*} (P : ObjectProperty C) (Q₁ Q₂ : ι → ObjectProperty C)
    [∀ i, TensorLE P (Q₁ i) (Q₂ i)] : TensorLE P (⨅ i, Q₁ i) (⨅ i, Q₂ i) where
  prop_tensor X Y hX hY := by
    simp only [iInf_apply, iInf_Prop_eq] at hY ⊢
    exact fun i ↦ prop_tensor hX (hY i)

/-- If left tensoring by objects of `P` carries `Q₁` into `Q₂` and `Q₁'` into `Q₂'`, then it carries
the intersection of `Q₁` and `Q₁'` into that of `Q₂` and `Q₂'`. -/
instance tensorLE_inf (P Q₁ Q₂ Q₁' Q₂' : ObjectProperty C) [TensorLE P Q₁ Q₂]
    [TensorLE P Q₁' Q₂'] : TensorLE P (Q₁ ⊓ Q₁') (Q₂ ⊓ Q₂') where
  prop_tensor _ _ hX hY := ⟨prop_tensor hX hY.1, prop_tensor hX hY.2⟩

/-- In a braided category, the order of the two tensor factors does not matter for `TensorLE`. -/
lemma tensorLE_swap [BraidedCategory C] (P₁ P₂ Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    [TensorLE P₁ P₂ Q] : TensorLE P₂ P₁ Q where
  prop_tensor X₂ X₁ h₂ h₁ := Q.prop_of_iso (β_ X₁ X₂) (prop_tensor h₁ h₂)

/-- In a braided category, let `P` and its right orthogonal both be closed under left tensoring by
arbitrary objects. Then `E ⊗ F` is zero for each `E` in `P` and each `F` right orthogonal to `P`. -/
lemma isZero_tensorObj_of_rightOrthogonal [BraidedCategory C] [Limits.HasZeroMorphisms C]
    {P : ObjectProperty C} [TensorLE (⊤ : ObjectProperty C) P P]
    [TensorLE (⊤ : ObjectProperty C) P.rightOrthogonal P.rightOrthogonal] {E F : C} (hE : P E)
    (hF : P.rightOrthogonal F) : Limits.IsZero (E ⊗ F) := by
  -- The braiding `F ⊗ E ⟶ E ⊗ F` goes from an object of `P` to a right orthogonal object.
  have hEF : P.rightOrthogonal (E ⊗ F) := prop_tensor_of_tensorLE_top E hF
  have h : (β_ F E).hom = 0 := hEF _ (prop_tensor_of_tensorLE_top F hE)
  rw [Limits.IsZero.iff_id_eq_zero, ← (β_ F E).inv_hom_id, h, Limits.comp_zero]

namespace FactorsThrough

variable {P : ObjectProperty C} {X A A' B B' : C} {a : A ⟶ A'} {b : B ⟶ B'}

/-- If `a` acts on `X` as a morphism that factors through `P`, then so does `i ≫ a ≫ j`. -/
lemma whiskerLeft_comp_comp (ha : P.FactorsThrough (X ◁ a)) (i : B ⟶ A) (j : A' ⟶ B') :
    P.FactorsThrough (X ◁ (i ≫ a ≫ j)) := by
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  exact (ha.comp_right _).comp_left _

variable [BraidedCategory C] [P.IsClosedUnderIsomorphisms] [TensorLE (⊤ : ObjectProperty C) P P]

/-- In a braided category, let `P` be closed under isomorphisms and arbitrary left tensoring. If `a`
acts on `X` as a morphism that factors through `P`, then so does `a ⊗ b`. -/
lemma whiskerLeft_tensorHom_left (ha : P.FactorsThrough (X ◁ a)) (b : B ⟶ B') :
    P.FactorsThrough (X ◁ (a ⊗ₘ b)) := by
  obtain ⟨K, hK, i, p, h⟩ := (P.factorsThrough_iff _).1 ha
  have : X ◁ (a ⊗ₘ b) =
      ((α_ X A B).inv ≫ i ▷ B) ≫ p ▷ B ≫ (α_ X A' B).hom ≫ X ◁ A' ◁ b := by
    simp [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, ← h]
  exact this ▸ factorsThrough_comp P (prop_tensor_right hK B) _ _

/-- In a braided category, let `P` be closed under isomorphisms and arbitrary left tensoring. If `b`
acts on `X` as a morphism that factors through `P`, then so does `a ⊗ b`. -/
lemma whiskerLeft_tensorHom_right (hb : P.FactorsThrough (X ◁ b)) (a : A ⟶ A') :
    P.FactorsThrough (X ◁ (a ⊗ₘ b)) := by
  have : a ⊗ₘ b = (β_ A B).hom ≫ (b ⊗ₘ a) ≫ (β_ A' B').inv := by
    rw [← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  exact this ▸ (hb.whiskerLeft_tensorHom_left a).whiskerLeft_comp_comp _ _

end FactorsThrough

section TensorProduct

variable (P₁ P₂ : ObjectProperty C)

/-- The class of the objects isomorphic to a tensor product `X₁ ⊗ X₂` with `X₁` in `P₁` and `X₂` in
`P₂`. -/
def tensorProduct : ObjectProperty C :=
  fun Z ↦ ∃ X₁ X₂, P₁ X₁ ∧ P₂ X₂ ∧ Nonempty (X₁ ⊗ X₂ ≅ Z)

lemma tensorProduct_iff (Z : C) :
    P₁.tensorProduct P₂ Z ↔ ∃ X₁ X₂, P₁ X₁ ∧ P₂ X₂ ∧ Nonempty (X₁ ⊗ X₂ ≅ Z) := Iff.rfl

instance : TensorLE P₁ P₂ (P₁.tensorProduct P₂) where
  prop_tensor X₁ X₂ h₁ h₂ := ⟨X₁, X₂, h₁, h₂, ⟨Iso.refl _⟩⟩

instance : (P₁.tensorProduct P₂).IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨X₁, X₂, h₁, h₂, ⟨e'⟩⟩ ↦ ⟨X₁, X₂, h₁, h₂, ⟨e' ≪≫ e⟩⟩

instance [P₁.Nonempty] [P₂.Nonempty] : (P₁.tensorProduct P₂).Nonempty :=
  nonempty_of_prop (prop_tensor P₁.prop_arbitrary P₂.prop_arbitrary)

/-- The universal property of the class of tensor products. -/
lemma tensorProduct_le_iff {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms] :
    P₁.tensorProduct P₂ ≤ Q ↔ TensorLE P₁ P₂ Q := by
  refine ⟨fun h ↦ ⟨fun X₁ X₂ h₁ h₂ ↦ h _ (prop_tensor h₁ h₂)⟩, ?_⟩
  rintro h Z ⟨X₁, X₂, h₁, h₂, ⟨e⟩⟩
  exact Q.prop_of_iso e (h.prop_tensor _ _ h₁ h₂)

variable {P₁ P₂} in
@[gcongr]
lemma tensorProduct_mono {Q₁ Q₂ : ObjectProperty C} (h₁ : P₁ ≤ Q₁) (h₂ : P₂ ≤ Q₂) :
    P₁.tensorProduct P₂ ≤ Q₁.tensorProduct Q₂ :=
  (tensorProduct_le_iff _ _).2 ⟨fun _ _ hX₁ hX₂ ↦ prop_tensor (h₁ _ hX₁) (h₂ _ hX₂)⟩

/-- The tensor products of two essentially small classes form an essentially small class. -/
instance [ObjectProperty.EssentiallySmall.{w} P₁] [ObjectProperty.EssentiallySmall.{w} P₂] :
    ObjectProperty.EssentiallySmall.{w} (P₁.tensorProduct P₂) := by
  obtain ⟨Q₁, _, hQ₁⟩ := EssentiallySmall.exists_small_le' P₁
  obtain ⟨Q₂, _, hQ₂⟩ := EssentiallySmall.exists_small_le' P₂
  refine ⟨.ofObj fun X : Subtype Q₁ × Subtype Q₂ ↦ X.1.val ⊗ X.2.val, inferInstance, ?_⟩
  refine (tensorProduct_le_iff _ _).2 ⟨fun X₁ X₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨Y₁, hY₁, ⟨e₁⟩⟩ := hQ₁ X₁ h₁
  obtain ⟨Y₂, hY₂, ⟨e₂⟩⟩ := hQ₂ X₂ h₂
  exact ⟨_, ⟨(⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩)⟩, ⟨e₁ ⊗ᵢ e₂⟩⟩

end TensorProduct

end CategoryTheory.ObjectProperty
