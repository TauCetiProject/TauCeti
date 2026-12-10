/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Group.Units.Basic

/-!
# Ore sets from conjugation by ambient units

A submonoid of denominators mapping to ambient units under an injective monoid homomorphism
satisfies a one-sided Ore condition if conjugation in the corresponding direction preserves
the image of the homomorphism. Right Ore sets are expressed using the opposite monoid.
-/

public section

open MulOpposite

namespace OreLocalization

variable {A M : Type*} [Monoid A] [Monoid M] {S : Submonoid A}
  (f : A →* M) (hf : Function.Injective f) (hunit : ∀ s : S, IsUnit (f s))

/-- If each denominator is an ambient unit and its left conjugation preserves the image of
an injective monoid homomorphism, the denominator submonoid is a left Ore set. Supply this
definition locally as an instance to avoid diamonds. -/
@[instance_reducible]
noncomputable def oreSetOfMulMulInvMem
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹) : OreSet S where
  ore_right_cancel r₁ r₂ s h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact hf ((hunit s).mul_left_injective (by simpa only [map_mul] using congrArg f h))
  oreNum a s := (hmem s a).choose
  oreDenom _ s := s
  ore_eq a s := hf (by
    have hinv : (↑(hunit s).unit⁻¹ : M) * f s = 1 := by simp
    rw [map_mul, map_mul, (hmem s a).choose_spec, mul_assoc (f s * f a), hinv, mul_one])

/-- The left Ore witness uses the original denominator. -/
@[simp]
theorem oreSetOfMulMulInvMem_oreDenom
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹)
    (a : A) (s : S) : @oreDenom A _ S (oreSetOfMulMulInvMem f hf hunit hmem) a s = s :=
  (rfl)

/-- The image of the left Ore numerator is conjugation by the denominator unit. -/
@[simp]
theorem oreSetOfMulMulInvMem_oreNum
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹)
    (a : A) (s : S) :
    f (@oreNum A _ S (oreSetOfMulMulInvMem f hf hunit hmem) a s) =
      f s * f a * ↑(hunit s).unit⁻¹ :=
  (hmem s a).choose_spec

private theorem isUnit_op_image (h : ∀ s : S, IsUnit (f s)) (s : S.op) : IsUnit (f.op s) :=
  isUnit_op.mpr (h (S.equivOp.symm s))

private theorem unop_image_unit_inv (s : S.op) :
    ((↑((isUnit_op_image f hunit s).unit⁻¹ : Mᵐᵒᵖˣ)) : Mᵐᵒᵖ).unop =
      (↑(hunit (S.equivOp.symm s)).unit⁻¹ : M) := by
  have heq : (isUnit_op_image f hunit s).unit =
      Units.opEquiv.symm (op (hunit (S.equivOp.symm s)).unit) := by
    apply Units.ext
    rw [(isUnit_op_image f hunit s).unit_spec, Units.coe_opEquiv_symm, unop_op,
      (hunit (S.equivOp.symm s)).unit_spec]
    simp only [MonoidHom.op_apply_apply, Function.comp_apply, Submonoid.equivOp_symm_apply_coe]
  rw [heq, ← map_inv, Units.coe_opEquiv_symm, unop_op, unop_inv, unop_op]

/-- If each denominator is an ambient unit and conjugation by its inverse preserves the
image of an injective monoid homomorphism, the opposite denominator submonoid is a left
Ore set. This gives a right Ore set in the original monoid. -/
@[instance_reducible]
noncomputable def oreSetOpOfInvMulMulMem
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s) :
    OreSet S.op :=
  oreSetOfMulMulInvMem f.op (fun _ _ h ↦ unop_injective (hf (congrArg unop h)))
    (isUnit_op_image f hunit) (fun s a ↦ by
      obtain ⟨b, hb⟩ := hmem (S.equivOp.symm s) a.unop
      refine ⟨op b, unop_injective ?_⟩
      rw [unop_mul, unop_mul, unop_image_unit_inv f hunit s]
      exact hb.trans (mul_assoc _ _ _))

/-- The right Ore witness uses the original denominator. -/
@[simp]
theorem oreSetOpOfInvMulMulMem_oreDenom
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s)
    (a : Aᵐᵒᵖ) (s : S.op) :
    @oreDenom Aᵐᵒᵖ _ S.op (oreSetOpOfInvMulMulMem f hf hunit hmem) a s = s :=
  (rfl)

/-- The image of the right Ore numerator is conjugation by the inverse denominator unit. -/
@[simp]
theorem oreSetOpOfInvMulMulMem_oreNum
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s)
    (a : Aᵐᵒᵖ) (s : S.op) :
    f (@oreNum Aᵐᵒᵖ _ S.op (oreSetOpOfInvMulMulMem f hf hunit hmem) a s).unop =
      ↑(hunit (S.equivOp.symm s)).unit⁻¹ * f a.unop * f (S.equivOp.symm s) := by
  have h : f.op (@oreNum Aᵐᵒᵖ _ S.op (oreSetOpOfInvMulMulMem f hf hunit hmem) a s) =
      f.op s * f.op a * ↑(isUnit_op_image f hunit s).unit⁻¹ := by
    -- Unfold the constructor to pass its transported conjugation witness to the left Ore rule.
    unfold oreSetOpOfInvMulMulMem
    apply oreSetOfMulMulInvMem_oreNum
  have h' := congrArg unop h
  rw [unop_mul, unop_mul, unop_image_unit_inv f hunit s, ← mul_assoc] at h'
  exact h'

end OreLocalization
