/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Isomorphisms out of a tensor product with a fixed object

Let `L` be an object of a monoidal category. An isomorphism `L ⊗ T ≅ K` can be multiplied on the
right by an object `E`: for `T ⊗ E ≅ T'` and `K ⊗ E ≅ K'` it gives an isomorphism `L ⊗ T' ≅ K'`.
This construction commutes with isomorphisms of `L`, and multiplying by `P` and then by `Q` is
multiplying by `P ⊗ Q`.

If tensoring on the right with `T` is fully faithful, for instance if `T` is invertible, an object
`L` with an isomorphism `L ⊗ T ≅ K` is determined by `T` and `K` up to a canonical isomorphism.

## Main declarations

* `TauCeti.extendTensorIso`: the isomorphism `L ⊗ T' ≅ K'` induced by `L ⊗ T ≅ K`, characterized by
  `TauCeti.whiskerLeft_comp_extendTensorIso_hom`.
* `TauCeti.extendTensorIso_trans`: extending twice is extending once.
* `TauCeti.isoOfTensorIso`: the isomorphism `L₁ ≅ L₂` that intertwines isomorphisms `L₁ ⊗ T ≅ K` and
  `L₂ ⊗ T ≅ K`. It is characterized by `TauCeti.whiskerRightIso_isoOfTensorIso` and
  `TauCeti.eq_isoOfTensorIso`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

section Extend

variable {L L₂ T K E T' K' : C}

/-- For isomorphisms `T ⊗ E ≅ T'` and `K ⊗ E ≅ K'`, an isomorphism `L ⊗ T ≅ K` induces the
isomorphism `L ⊗ T' ≅ L ⊗ T ⊗ E ≅ K ⊗ E ≅ K'`. -/
def extendTensorIso (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K') (e : L ⊗ T ≅ K) : L ⊗ T' ≅ K' :=
  whiskerLeftIso L γ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e E ≪≫ κ

/-- The defining square of `extendTensorIso`. -/
@[reassoc]
theorem whiskerLeft_comp_extendTensorIso_hom (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K') (e : L ⊗ T ≅ K) :
    L ◁ γ.hom ≫ (extendTensorIso γ κ e).hom = (α_ _ _ _).inv ≫ e.hom ▷ E ≫ κ.hom := by
  simp [extendTensorIso]

/-- `extendTensorIso` commutes with changing `L` by an isomorphism. -/
theorem extendTensorIso_whiskerRightIso (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K') (θ : L ≅ L₂)
    (e : L₂ ⊗ T ≅ K) :
    extendTensorIso γ κ (whiskerRightIso θ T ≪≫ e) =
      whiskerRightIso θ T' ≪≫ extendTensorIso γ κ e := by
  ext1
  simp [extendTensorIso, ← whisker_exchange_assoc]

/-- **Transitivity of `extendTensorIso`.** Extending an isomorphism `L ⊗ T ≅ K` by `P` and then by
`Q` agrees with extending it by `G ≅ P ⊗ Q`, if the isomorphisms used for `T` and for `K` are
associative. -/
theorem extendTensorIso_trans {P Q G T₁ T₂ K₁ K₂ : C} {γ₁ : T ⊗ P ≅ T₁} {γ₂ : T₁ ⊗ Q ≅ T₂}
    {γ₃ : T ⊗ G ≅ T₂} {κ₁ : K ⊗ P ≅ K₁} {κ₂ : K₁ ⊗ Q ≅ K₂} {κ₃ : K ⊗ G ≅ K₂} {g : P ⊗ Q ≅ G}
    (hγ : γ₁.hom ▷ Q ≫ γ₂.hom = (α_ _ _ _).hom ≫ T ◁ g.hom ≫ γ₃.hom)
    (hκ : κ₁.hom ▷ Q ≫ κ₂.hom = (α_ _ _ _).hom ≫ K ◁ g.hom ≫ κ₃.hom) (e : L ⊗ T ≅ K) :
    extendTensorIso γ₂ κ₂ (extendTensorIso γ₁ κ₁ e) = extendTensorIso γ₃ κ₃ e := by
  have h₁ := congrArg (fun f ↦ f ▷ Q) (whiskerLeft_comp_extendTensorIso_hom γ₁ κ₁ e)
  ext1
  -- Compare after the isomorphism `L ⊗ (T ⊗ P) ⊗ Q ≅ L ⊗ T₂`.
  rw [← cancel_epi (L ◁ (γ₁.hom ▷ Q ≫ γ₂.hom)),
    ← cancel_epi (α_ L (T ⊗ P) Q).hom]
  conv_rhs => rw [hγ, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    whiskerLeft_comp_extendTensorIso_hom]
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp_extendTensorIso_hom]
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h₁
  rw [reassoc_of% h₁, hκ, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

end Extend

section Compare

variable {T K L₁ L₂ L₃ : C} [(tensorRight T).Full] [(tensorRight T).Faithful]

/-- If tensoring on the right with `T` is fully faithful, objects `L₁` and `L₂` with isomorphisms
`L₁ ⊗ T ≅ K` and `L₂ ⊗ T ≅ K` are isomorphic: the isomorphism is the one that intertwines the two
given ones. -/
noncomputable def isoOfTensorIso (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) : L₁ ≅ L₂ :=
  (tensorRight T).preimageIso (e₁ ≪≫ e₂.symm)

/-- Tensoring `isoOfTensorIso e₁ e₂` with `T` gives `L₁ ⊗ T ≅ K ≅ L₂ ⊗ T`. -/
@[reassoc, simp]
theorem isoOfTensorIso_hom_whiskerRight (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) :
    (isoOfTensorIso e₁ e₂).hom ▷ T = e₁.hom ≫ e₂.inv :=
  (tensorRight T).map_preimage _

/-- `isoOfTensorIso` intertwines the two given isomorphisms. -/
@[simp]
theorem whiskerRightIso_isoOfTensorIso (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) :
    whiskerRightIso (isoOfTensorIso e₁ e₂) T ≪≫ e₂ = e₁ := by
  ext1
  simp

/-- `isoOfTensorIso` is the only isomorphism that intertwines the two given ones. -/
theorem eq_isoOfTensorIso {e₁ : L₁ ⊗ T ≅ K} {e₂ : L₂ ⊗ T ≅ K} {θ : L₁ ≅ L₂}
    (h : whiskerRightIso θ T ≪≫ e₂ = e₁) : θ = isoOfTensorIso e₁ e₂ := by
  have h' := h.trans (whiskerRightIso_isoOfTensorIso e₁ e₂).symm
  ext1
  refine (tensorRight T).map_injective ?_
  exact (cancel_mono e₂.hom).mp (congrArg Iso.hom h')

/-- The comparisons of three objects compose. -/
@[simp]
theorem isoOfTensorIso_trans (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) (e₃ : L₃ ⊗ T ≅ K) :
    isoOfTensorIso e₁ e₂ ≪≫ isoOfTensorIso e₂ e₃ = isoOfTensorIso e₁ e₃ := by
  refine eq_isoOfTensorIso ?_
  have h₁ := whiskerRightIso_isoOfTensorIso e₁ e₂
  have h₂ := whiskerRightIso_isoOfTensorIso e₂ e₃
  conv_rhs => rw [← h₁, ← h₂]
  ext1
  simp

/-- The comparisons of three objects compose, for the underlying morphisms. -/
@[reassoc (attr := simp)]
theorem isoOfTensorIso_hom_comp_hom (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) (e₃ : L₃ ⊗ T ≅ K) :
    (isoOfTensorIso e₁ e₂).hom ≫ (isoOfTensorIso e₂ e₃).hom = (isoOfTensorIso e₁ e₃).hom :=
  congrArg Iso.hom (isoOfTensorIso_trans e₁ e₂ e₃)

/-- The comparison for an isomorphism and itself is the identity. -/
@[simp]
theorem isoOfTensorIso_refl (e : L₁ ⊗ T ≅ K) : isoOfTensorIso e e = Iso.refl L₁ :=
  (eq_isoOfTensorIso (by ext1; simp)).symm

/-- The inverse of the comparison is the comparison in the other direction. -/
@[simp]
theorem isoOfTensorIso_inv (e₁ : L₁ ⊗ T ≅ K) (e₂ : L₂ ⊗ T ≅ K) :
    (isoOfTensorIso e₁ e₂).inv = (isoOfTensorIso e₂ e₁).hom := by
  rw [← cancel_epi (isoOfTensorIso e₁ e₂).hom]
  simp

end Compare

end TauCeti
