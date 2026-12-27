/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Preadditive.BalancedHom.Basic

/-!
# Tensor products with objects and direct sums

Let `R` act on objects `X` and `X'` of a preadditive category. This file shows that the tensor
product of a right `R`-module with an object, in the sense of universal balanced maps, commutes with
finite direct sums in both variables.

## Main results

* `CategoryTheory.Preadditive.BalancedHom.isUniversal_of_subsingleton`: `0 ⊗_R X = 0`.
* `CategoryTheory.Preadditive.BalancedHom.IsUniversal.sum`: a biproduct of `M ⊗_R X` and
  `M' ⊗_R X` is `(M × M') ⊗_R X`.
* `CategoryTheory.Preadditive.BalancedHom.IsUniversal.biprod`: a biproduct of `M ⊗_R X` and
  `M ⊗_R X'` is `M ⊗_R (X ⊞ X')`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Preadditive.BalancedHom

variable {D : Type*} [Category* D] [Preadditive D] {R : Type*} [Ring R]
  {X X' B B' : D} {ρ : R →+* End X} {ρ' : R →+* End X'}
  {M M' : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']

/-- **`0 ⊗_R X = 0`**: a balanced map from the zero module to a zero object is universal. -/
theorem isUniversal_of_subsingleton [Subsingleton M] (hB : IsZero B) (β : BalancedHom ρ M B) :
    β.IsUniversal where
  bijective_postcomp Y := by
    refine ⟨fun g g' _ ↦ hB.eq_of_src g g', fun γ ↦ ⟨0, ?_⟩⟩
    ext m
    simp [Subsingleton.elim m 0]

/-- The balanced map out of a direct sum of modules given by balanced maps out of the summands, with
values in a biproduct: `(m, m') ↦ β m ≫ c.inl + β' m' ≫ c.inr`. -/
def sum (β : BalancedHom ρ M B) (β' : BalancedHom ρ M' B') (c : BinaryBicone B B') :
    BalancedHom ρ (M × M') c.pt :=
  map (.fst Rᵐᵒᵖ M M') (𝟙 X) (by simp) (β.postcomp _ c.inl) +
    map (.snd Rᵐᵒᵖ M M') (𝟙 X) (by simp) (β'.postcomp _ c.inr)

@[simp]
theorem sum_val_apply (β : BalancedHom ρ M B) (β' : BalancedHom ρ M' B') (c : BinaryBicone B B')
    (m : M × M') :
    (β.sum β' c).val m = β.val m.1 ≫ c.inl + β'.val m.2 ≫ c.inr := by
  simp [sum]

theorem sum_val_apply_comp_fst (β : BalancedHom ρ M B) (β' : BalancedHom ρ M' B')
    (c : BinaryBicone B B') (m : M × M') : (β.sum β' c).val m ≫ c.fst = β.val m.1 := by
  simp [Preadditive.add_comp]

theorem sum_val_apply_comp_snd (β : BalancedHom ρ M B) (β' : BalancedHom ρ M' B')
    (c : BinaryBicone B B') (m : M × M') : (β.sum β' c).val m ≫ c.snd = β'.val m.2 := by
  simp [Preadditive.add_comp]

/-- **The tensor product is additive in the module**: if `β` and `β'` exhibit `M ⊗_R X` and
`M' ⊗_R X`, then a biproduct of these objects is `(M × M') ⊗_R X`. -/
theorem IsUniversal.sum {β : BalancedHom ρ M B} {β' : BalancedHom ρ M' B'} (h : β.IsUniversal)
    (h' : β'.IsUniversal) {c : BinaryBicone B B'} (hc : c.IsBilimit) :
    (β.sum β' c).IsUniversal where
  bijective_postcomp Y := by
    refine ⟨fun g g' hg ↦ ?_, fun γ ↦ ⟨c.fst ≫
      h.desc (BalancedHom.map (.inl Rᵐᵒᵖ M M') (𝟙 X) (by simp) γ) + c.snd ≫
        h'.desc (BalancedHom.map (.inr Rᵐᵒᵖ M M') (𝟙 X) (by simp) γ), ?_⟩⟩
    · have hg' := comp_eq_comp_of_postcomp_eq hg
      refine BinaryCofan.IsColimit.hom_ext hc.isColimit (h.hom_ext fun m ↦ ?_)
        (h'.hom_ext fun m ↦ ?_)
      · simpa using hg' (m, 0)
      · simpa using hg' (0, m)
    · ext m
      simp [Preadditive.add_comp, Preadditive.comp_add, ← map_add]

section Object

variable {b : BinaryBicone X X'} {τ : R →+* End b.pt}
  (hfst : ∀ r, (τ r).asHom ≫ b.fst = b.fst ≫ (ρ r).asHom)
  (hsnd : ∀ r, (τ r).asHom ≫ b.snd = b.snd ≫ (ρ' r).asHom)

/-- The balanced map out of a biproduct of objects given by balanced maps out of the summands:
`m ↦ b.fst ≫ β m ≫ c.inl + b.snd ≫ β' m ≫ c.inr`. The action on the biproduct is any action for
which the two projections are equivariant, that is, the diagonal action. -/
def biprod (β : BalancedHom ρ M B) (β' : BalancedHom ρ' M B') (c : BinaryBicone B B') :
    BalancedHom τ M c.pt :=
  map .id b.fst hfst (β.postcomp _ c.inl) + map .id b.snd hsnd (β'.postcomp _ c.inr)

@[simp]
theorem biprod_val_apply (β : BalancedHom ρ M B) (β' : BalancedHom ρ' M B')
    (c : BinaryBicone B B') (m : M) :
    (biprod hfst hsnd β β' c).val m = b.fst ≫ β.val m ≫ c.inl + b.snd ≫ β'.val m ≫ c.inr := by
  simp [biprod]

theorem biprod_val_apply_comp_fst (β : BalancedHom ρ M B) (β' : BalancedHom ρ' M B')
    (c : BinaryBicone B B') (m : M) :
    (biprod hfst hsnd β β' c).val m ≫ c.fst = b.fst ≫ β.val m := by
  simp [Preadditive.add_comp]

theorem biprod_val_apply_comp_snd (β : BalancedHom ρ M B) (β' : BalancedHom ρ' M B')
    (c : BinaryBicone B B') (m : M) :
    (biprod hfst hsnd β β' c).val m ≫ c.snd = b.snd ≫ β'.val m := by
  simp [Preadditive.add_comp]

/-- **The tensor product is additive in the object**: if `β` and `β'` exhibit `M ⊗_R X` and
`M ⊗_R X'`, then a biproduct of these objects is `M ⊗_R (X ⊞ X')`, for the diagonal action. -/
theorem IsUniversal.biprod {β : BalancedHom ρ M B} {β' : BalancedHom ρ' M B'} (h : β.IsUniversal)
    (h' : β'.IsUniversal) (hb : b.IsBilimit) {c : BinaryBicone B B'} (hc : c.IsBilimit) :
    (biprod hfst hsnd β β' c).IsUniversal where
  bijective_postcomp Y := by
    -- The inclusions of the biproduct are equivariant, because the projections are.
    have hinl (r : R) : (ρ r).asHom ≫ b.inl = b.inl ≫ (τ r).asHom :=
      BinaryFan.IsLimit.hom_ext hb.isLimit (by simp [hfst]) (by simp [hsnd])
    have hinr (r : R) : (ρ' r).asHom ≫ b.inr = b.inr ≫ (τ r).asHom :=
      BinaryFan.IsLimit.hom_ext hb.isLimit (by simp [hfst]) (by simp [hsnd])
    refine ⟨fun g g' hg ↦ ?_, fun γ ↦ ⟨c.fst ≫ h.desc (BalancedHom.map .id b.inl hinl γ) +
      c.snd ≫ h'.desc (BalancedHom.map .id b.inr hinr γ), ?_⟩⟩
    · have hg' := comp_eq_comp_of_postcomp_eq hg
      refine BinaryCofan.IsColimit.hom_ext hc.isColimit (h.hom_ext fun m ↦ ?_)
        (h'.hom_ext fun m ↦ ?_)
      · simpa using b.inl ≫= hg' m
      · simpa using b.inr ≫= hg' m
    · ext m
      refine BinaryCofan.IsColimit.hom_ext hb.isColimit ?_ ?_ <;> simp

end Object

end CategoryTheory.Preadditive.BalancedHom
