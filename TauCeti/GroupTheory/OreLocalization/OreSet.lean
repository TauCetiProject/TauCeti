/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Regular.Opposite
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

section Intrinsic

variable (hreg : ∀ s : S, IsRightRegular (s : A))
  (hmem : ∀ (s : S) (a : A), ∃ b : A, b * s = s * a)

/-- Right cancellation and inclusion of each principal right ideal in the corresponding
left ideal give left Ore witnesses with unchanged denominators. -/
@[instance_reducible]
noncomputable def oreSetOfRightRegular (hreg : ∀ s : S, IsRightRegular (s : A))
    (hmem : ∀ (s : S) (a : A), ∃ b : A, b * s = s * a) : OreSet S where
  ore_right_cancel _ _ s h := ⟨1, congrArg ((1 : S).val * ·) (hreg s h)⟩
  oreNum a s := (hmem s a).choose
  oreDenom _ s := s
  ore_eq a s := (hmem s a).choose_spec.symm

@[simp]
theorem oreSetOfRightRegular_oreDenom (a : A) (s : S) :
    @oreDenom A _ S (oreSetOfRightRegular hreg hmem) a s = s := (rfl)

@[simp]
theorem oreSetOfRightRegular_oreNum_mul (a : A) (s : S) :
    @oreNum A _ S (oreSetOfRightRegular hreg hmem) a s * s = s * a :=
  (hmem s a).choose_spec

end Intrinsic

/-- Left cancellation and the reflected divisibility condition give right Ore witnesses. -/
@[instance_reducible]
noncomputable def oreSetOpOfLeftRegular (hreg : ∀ s : S, IsLeftRegular (s : A))
    (hmem : ∀ (s : S) (a : A), ∃ b : A, s * b = a * s) : OreSet S.op :=
  oreSetOfRightRegular (fun s ↦ isRightRegular_op.mpr (hreg (S.equivOp.symm s))) fun s a ↦ by
    obtain ⟨b, hb⟩ := hmem (S.equivOp.symm s) a.unop
    exact ⟨op b, unop_injective hb⟩

section Opposite

variable (hreg : ∀ s : S, IsLeftRegular (s : A))
  (hmem : ∀ (s : S) (a : A), ∃ b : A, s * b = a * s)

@[simp↓]
theorem oreSetOpOfLeftRegular_oreDenom (a : Aᵐᵒᵖ) (s : S.op) :
    @oreDenom Aᵐᵒᵖ _ S.op (oreSetOpOfLeftRegular hreg hmem) a s = s := (rfl)

@[simp]
theorem oreSetOpOfLeftRegular_mul_unop_oreNum (a : Aᵐᵒᵖ) (s : S.op) :
    (s : Aᵐᵒᵖ).unop * (@oreNum _ _ _ (oreSetOpOfLeftRegular hreg hmem) a s).unop =
      a.unop * (s : Aᵐᵒᵖ).unop := by
  unfold oreSetOpOfLeftRegular
  exact congrArg unop (oreSetOfRightRegular_oreNum_mul _ _ a s)

end Opposite

variable (f : A →* M) (hf : Function.Injective f) (hunit : ∀ s : S, IsUnit (f s))

/-- If each denominator is an ambient unit and its left conjugation preserves the image of
an injective monoid homomorphism, the denominator submonoid is a left Ore set. Supply this
definition locally as an instance to avoid diamonds. -/
@[instance_reducible]
noncomputable def oreSetOfMulMulInvMem
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹) : OreSet S :=
  oreSetOfRightRegular (fun s _ _ h ↦ hf ((hunit s).isRegular.right
    (by simpa only [map_mul] using congrArg f h))) fun s a ↦ by
      obtain ⟨b, hb⟩ := hmem s a
      refine ⟨b, hf ?_⟩
      rw [map_mul, map_mul]
      exact (Units.eq_mul_inv_iff_mul_eq _).mp hb

/-- The left Ore witness uses the original denominator. -/
@[simp]
theorem oreSetOfMulMulInvMem_oreDenom
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹)
    (a : A) (s : S) : @oreDenom A _ S (oreSetOfMulMulInvMem f hf hunit hmem) a s = s :=
  (rfl)

/-- The image of the left Ore numerator is conjugation by the denominator unit. -/
@[simp]
theorem oreSetOfMulMulInvMem_map_oreNum
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = f s * f a * ↑(hunit s).unit⁻¹)
    (a : A) (s : S) :
    f (@oreNum A _ S (oreSetOfMulMulInvMem f hf hunit hmem) a s) =
      f s * f a * ↑(hunit s).unit⁻¹ := by
  -- Expose the regular Ore witness so its defining numerator equation applies.
  unfold oreSetOfMulMulInvMem
  rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, ← map_mul, ← map_mul]
  exact congrArg f (oreSetOfRightRegular_oreNum_mul _ _ a s)

/-- If each denominator is an ambient unit and conjugation by its inverse preserves the
image of an injective monoid homomorphism, the opposite denominator submonoid is a left
Ore set. This gives a right Ore set in the original monoid. -/
@[instance_reducible]
noncomputable def oreSetOpOfInvMulMulMem
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s) :
    OreSet S.op :=
  oreSetOpOfLeftRegular (fun s _ _ h ↦ hf ((hunit s).isRegular.left
    (by simpa only [map_mul] using congrArg f h))) fun s a ↦ by
      obtain ⟨b, hb⟩ := hmem s a
      refine ⟨b, hf ?_⟩
      rw [map_mul, map_mul]
      rw [mul_assoc] at hb
      exact (Units.eq_inv_mul_iff_mul_eq _).mp hb

/-- The right Ore witness uses the original denominator. -/
@[simp]
theorem oreSetOpOfInvMulMulMem_oreDenom
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s)
    (a : Aᵐᵒᵖ) (s : S.op) :
    @oreDenom Aᵐᵒᵖ _ S.op (oreSetOpOfInvMulMulMem f hf hunit hmem) a s = s :=
  (rfl)

/-- The image of the right Ore numerator is conjugation by the inverse denominator unit. -/
@[simp]
theorem oreSetOpOfInvMulMulMem_map_unop_oreNum
    (hmem : ∀ (s : S) (a : A), ∃ b : A, f b = ↑(hunit s).unit⁻¹ * f a * f s)
    (a : Aᵐᵒᵖ) (s : S.op) :
    f (@oreNum Aᵐᵒᵖ _ S.op (oreSetOpOfInvMulMulMem f hf hunit hmem) a s).unop =
      ↑(hunit (S.equivOp.symm s)).unit⁻¹ * f a.unop * f (S.equivOp.symm s) := by
  -- Expose the opposite Ore witness to use the left regular numerator equation.
  unfold oreSetOpOfInvMulMulMem
  rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec, ← map_mul, ← map_mul]
  exact congrArg f (oreSetOpOfLeftRegular_mul_unop_oreNum _ _ a s)

end OreLocalization
