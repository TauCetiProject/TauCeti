/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Semidirect products for two commuting operator groups

For a product action, the second factor acts on the semidirect product of the first factor
with the original group. This is the semidirect-product comparison used in the mixed-prime
argument of Glauberman.

## References

* G. Glauberman, [*Correspondences of characters for relatively prime operator groups*]
  [glauberman1968], Canadian Journal of Mathematics 20 (1968), proof of Theorem 4(b),
  pp. 1478–1479.

[glauberman1968]: https://doi.org/10.4153/CJM-1968-148-X
-/

public section

namespace SemidirectProduct

variable {Γ P E : Type*} [Group Γ] [Group P] [Group E] (φ : P × E →* MulAut Γ)

local notation "φP" => φ.comp (MonoidHom.inl P E)
local notation "φE" => φ.comp (MonoidHom.inr P E)

private theorem commute_product_operators (p : P) (e : E) :
    Commute (φE e) (φP p) := by
  apply Commute.map (f := φ)
  exact Prod.ext (by simp) (by simp)

/-- The second factor acts on the first semidirect product, fixing the acting coordinate. -/
@[expose] def secondFactorAction : E →* MulAut (Γ ⋊[φP] P) where
  toFun e :=
    { toFun := fun x ↦ ⟨φE e x.left, x.right⟩
      invFun := fun x ↦ ⟨(φE e).symm x.left, x.right⟩
      left_inv := fun x ↦ SemidirectProduct.ext ((φE e).symm_apply_apply x.left) rfl
      right_inv := fun x ↦ SemidirectProduct.ext ((φE e).apply_symm_apply x.left) rfl
      map_mul' := fun x y ↦ SemidirectProduct.ext (by
        simp only [mul_left, map_mul]
        exact congrArg (fun z ↦ φE e x.left * z)
          (DFunLike.congr_fun (commute_product_operators φ x.right e).eq y.left)) rfl }
  map_one' := by
    ext x
    · change φE 1 x.left = x.left
      rw [map_one, MulAut.one_apply]
    · rfl
  map_mul' e f := by ext x <;> simp [map_mul]

/-- Iterating the commuting semidirect actions gives the semidirect product for the product
action. -/
@[expose] def prodActionMulEquiv :
    (Γ ⋊[φP] P) ⋊[secondFactorAction φ] E ≃* Γ ⋊[φ] (P × E) where
  toFun x := ⟨x.left.left, (x.left.right, x.right)⟩
  invFun x := ⟨⟨x.left, x.right.1⟩, x.right.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · simp only [mul_left]
      congr 1
      have h : φ (x.left.right, x.right) = φP x.left.right * φE x.right := by
        change φ (x.left.right, x.right) = φ (x.left.right, 1) * φ (1, x.right)
        rw [← map_mul]
        simp
      rw [h]
      rfl
    · exact Prod.ext rfl rfl


@[simp]
theorem prodActionMulEquiv_inl (x : Γ ⋊[φP] P) :
    prodActionMulEquiv φ (inl x) = ⟨x.left, (x.right, 1)⟩ := rfl

@[simp]
theorem prodActionMulEquiv_inr (e : E) :
    prodActionMulEquiv φ (inr e) = inr (1, e) := rfl

section Fixed

/-- The subgroup of the original group fixed by the second factor. -/
@[expose] def fixedSecondSubgroup : Subgroup Γ :=
  @FixedPoints.subgroup E Γ _ _ (MulDistribMulAction.compHom Γ φE)

/-- Membership means being fixed by every element of the second factor. -/
theorem mem_fixedSecondSubgroup (x : Γ) :
    x ∈ fixedSecondSubgroup φ ↔ ∀ e : E, φE e x = x := by
  let := MulDistribMulAction.compHom Γ φE
  exact FixedPoints.mem_subgroup E Γ x

/-- The second factor acts on the first semidirect product through `secondFactorAction`. -/
local instance secondActionOnProduct : MulDistribMulAction E (Γ ⋊[φP] P) :=
  MulDistribMulAction.compHom _ (secondFactorAction φ)

/-- The fixedness of a semidirect element depends only on its original-group coordinate. -/
theorem mem_fixed_secondFactor (x : Γ ⋊[φP] P) :
    x ∈ FixedPoints.subgroup E (Γ ⋊[φP] P) ↔ x.left ∈ fixedSecondSubgroup φ := by
  simp only [FixedPoints.mem_subgroup, mem_fixedSecondSubgroup]
  exact ⟨fun h e ↦ congrArg SemidirectProduct.left (h e), fun h e ↦
    SemidirectProduct.ext (h e) rfl⟩

/-- The first factor preserves the fixed subgroup of the second factor. -/
@[expose] def firstFactorActionOnFixed : P →* MulAut (fixedSecondSubgroup φ) where
  toFun p :=
    { toFun := fun x ↦ ⟨φP p x.val, (mem_fixedSecondSubgroup φ _).2 fun e ↦ by
        have h := DFunLike.congr_fun (commute_product_operators φ p e).eq x.val
        exact h.trans (congrArg (φP p) ((mem_fixedSecondSubgroup φ _).1 x.property e))⟩
      invFun := fun x ↦ ⟨φP p⁻¹ x.val, (mem_fixedSecondSubgroup φ _).2 fun e ↦ by
        have h := DFunLike.congr_fun (commute_product_operators φ p⁻¹ e).eq x.val
        exact h.trans (congrArg (φP p⁻¹) ((mem_fixedSecondSubgroup φ _).1 x.property e))⟩
      left_inv := fun x ↦ Subtype.ext (by simp only [map_inv, MulAut.inv_apply,
        MulEquiv.symm_apply_apply])
      right_inv := fun x ↦ Subtype.ext (by simp only [map_inv, MulAut.inv_apply,
        MulEquiv.apply_symm_apply])
      map_mul' := fun x y ↦ Subtype.ext (map_mul (φP p) x.val y.val) }
  map_one' := by
    ext x
    change φP 1 x.val = x.val
    rw [map_one, MulAut.one_apply]
  map_mul' p q := by
    ext x
    change φP (p * q) x.val = φP p (φP q x.val)
    rw [map_mul]
    rfl

/-- The fixed points in the semidirect product form a semidirect product on the original
fixed subgroup and the whole first factor. -/
@[expose] def fixedSecondFactorMulEquiv :
    (fixedSecondSubgroup φ ⋊[firstFactorActionOnFixed φ] P) ≃*
      FixedPoints.subgroup E (Γ ⋊[φP] P) where
  toFun x := ⟨⟨x.left.val, x.right⟩, (mem_fixed_secondFactor φ _).2 x.left.property⟩
  invFun x := ⟨⟨x.val.left, (mem_fixed_secondFactor φ _).1 x.property⟩, x.val.right⟩
  left_inv _ := SemidirectProduct.ext (Subtype.ext rfl) rfl
  right_inv _ := Subtype.ext (SemidirectProduct.ext rfl rfl)
  map_mul' _ _ := Subtype.ext (SemidirectProduct.ext rfl rfl)

/-- The fixed subgroup for the joint action of the two factors. -/
@[expose] def fixedProductSubgroup : Subgroup Γ :=
  @FixedPoints.subgroup (P × E) Γ _ _ (MulDistribMulAction.compHom Γ φ)

/-- Taking the fixed points of the second factor and then of the first factor gives the
fixed subgroup of the product action. -/
@[expose] def fixedFirstOfSecondMulEquiv :
    @FixedPoints.subgroup P (fixedSecondSubgroup φ) _ _
      (MulDistribMulAction.compHom _ (firstFactorActionOnFixed φ)) ≃* fixedProductSubgroup φ := by
  let := MulDistribMulAction.compHom Γ φ
  let := MulDistribMulAction.compHom (fixedSecondSubgroup φ) (firstFactorActionOnFixed φ)
  refine
    { toFun := fun t ↦ ⟨t.val.val, (FixedPoints.mem_subgroup (P × E) Γ _).2 fun x ↦ ?_⟩
      invFun := fun t ↦ ⟨⟨t.val, (mem_fixedSecondSubgroup φ _).2 fun e ↦ ?_⟩,
        (FixedPoints.mem_subgroup P (fixedSecondSubgroup φ) _).2 fun p ↦ ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  · have h : φ x = φP x.1 * φE x.2 := by
      change φ x = φ (x.1, 1) * φ (1, x.2)
      rw [← map_mul]
      simp
    change φ x t.val.val = t.val.val
    rw [h, MulAut.mul_apply, (mem_fixedSecondSubgroup φ _).1 t.val.property]
    exact congrArg Subtype.val ((FixedPoints.mem_subgroup P (fixedSecondSubgroup φ) _).1
      t.property x.1)
  · exact (FixedPoints.mem_subgroup (P × E) Γ _).1 t.property (1, e)
  · apply Subtype.ext
    exact (FixedPoints.mem_subgroup (P × E) Γ _).1 t.property (p, 1)

end Fixed

end SemidirectProduct
