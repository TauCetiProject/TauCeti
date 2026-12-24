/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Translation invariance of functions on a group

Right translation preserves left invariance and conjugates the subgroup
of right periods. The latter is expressed using `rightTranslationStabilizer`.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {M A : Type*} [Group M] {J K : Subgroup M} {f g : M → A}

/-- The left subgroup fixes every value of the function. -/
def IsLeftInvariant (J : Subgroup M) (f : M → A) : Prop :=
  ∀ u ∈ J, ∀ x, f (u * x) = f x

theorem isLeftInvariant_iff : IsLeftInvariant J f ↔ ∀ u ∈ J, ∀ x, f (u * x) = f x :=
  Iff.rfl

theorem IsLeftInvariant.mono (hf : IsLeftInvariant J f) (h : K ≤ J) : IsLeftInvariant K f :=
  fun u hu ↦ hf u (h hu)

theorem IsLeftInvariant.add [Add A] (hf : IsLeftInvariant J f) (hg : IsLeftInvariant J g) :
    IsLeftInvariant J (f + g) :=
  fun u hu x ↦ congrArg₂ (· + ·) (hf u hu x) (hg u hu x)

theorem IsLeftInvariant.smul {R : Type*} [SMul R A] (hf : IsLeftInvariant J f) (c : R) :
    IsLeftInvariant J (c • f) :=
  fun u hu x ↦ congrArg (c • ·) (hf u hu x)

/-- Right translation preserves invariance on the left. -/
theorem IsLeftInvariant.comp_mul_right (hf : IsLeftInvariant J f) (y : M) :
    IsLeftInvariant J (fun x ↦ f (x * y)) := by
  intro u hu x
  exact (congrArg f (mul_assoc u x y)).trans (hf u hu _)

@[to_additive (dont_translate := M)]
theorem le_rightTranslationStabilizer_mul [Mul A]
    (hf : J ≤ rightTranslationStabilizer f) (hg : J ≤ rightTranslationStabilizer g) :
    J ≤ rightTranslationStabilizer (f * g) :=
  fun _ hu ↦ mem_rightTranslationStabilizer.mpr fun x ↦
    congrArg₂ (· * ·) (mem_rightTranslationStabilizer.mp (hf hu) x)
      (mem_rightTranslationStabilizer.mp (hg hu) x)

/-- Right translation by `y` carries right level `J` to `y J y⁻¹`. -/
theorem smul_le_rightTranslationStabilizer_comp_mul_right
    (hf : J ≤ rightTranslationStabilizer f) (y : M) :
    MulAut.conj y • J ≤ rightTranslationStabilizer (fun x ↦ f (x * y)) := by
  intro u hu
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hu
  refine mem_rightTranslationStabilizer.mpr fun x ↦ ?_
  simpa only [mul_assoc, mul_inv_cancel_left] using
    mem_rightTranslationStabilizer.mp (hf hu) (x * y)

end TauCeti
