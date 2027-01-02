/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Grading
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# The augmentation ideal of the mod 2 Steenrod algebra

Let `A` be the mod 2 Steenrod algebra and `I` its augmentation ideal, the kernel of the augmentation
`A → 𝔽₂`. For a submodule `P` of an `A`-module `M`, the submodule `I • P` consists of the sums of
elements `Sq^i x` with `i > 0` and `x ∈ P`. For `P = M` it is the submodule of decomposable
elements, and the quotient by it is the module of coinvariants `𝔽₂ ⊗_A M`.

If the module is graded, the squares raise degrees as they should, and the grading is bounded
below, then `P ≤ I • P` implies `P = ⊥`. This form of Nakayama's lemma needs neither a finiteness
condition nor that `P` is homogeneous.

## Main definitions

* `TauCeti.ModTwoSteenrodAlgebra.augmentationIdeal`: the augmentation ideal.
* `TauCeti.ModTwoSteenrodAlgebra.instModuleZMod`: the field `𝔽₂` as an `A`-module.

## Main results

* `TauCeti.ModTwoSteenrodAlgebra.op_smul_eq_zero_of_mem_grading`: a right module killed by the
  augmentation ideal is killed by every element of nonzero degree.
* `TauCeti.ModTwoSteenrodAlgebra.instGradedSMulTrivialGradingRestrictScalarsCounit`: a vector space
  over `𝔽₂`, regarded as a right `A`-module through the augmentation and placed in degree zero, is a
  graded right `A`-module.
* `TauCeti.ModTwoSteenrodAlgebra.toAddSubgroup_augmentationIdeal_smul`,
  `TauCeti.ModTwoSteenrodAlgebra.augmentationIdeal_smul_induction_on`: the elements of `I • P` are
  the sums of elements `Sq^i x` with `i > 0` and `x ∈ P`, and the resulting induction principle.
* `TauCeti.ModTwoSteenrodAlgebra.eq_bot_of_le_augmentationIdeal_smul`: Nakayama's lemma for modules
  which are bounded below.
-/

public section

namespace TauCeti.ModTwoSteenrodAlgebra

/-- The field `𝔽₂` is a module over the mod 2 Steenrod algebra through the augmentation. -/
noncomputable instance instModuleZMod : Module ModTwoSteenrodAlgebra (ZMod 2) :=
  Module.compHom _ counit.toRingHom

/-- The mod 2 Steenrod algebra acts on `𝔽₂` through its augmentation. -/
theorem smul_zmod_def (a : ModTwoSteenrodAlgebra) (x : ZMod 2) : a • x = counit a * x :=
  (rfl)

/-- The Steenrod squares of positive degree act on `𝔽₂` by zero. -/
@[simp]
theorem steenrodSq_smul_zmod {i : ℕ} (hi : i ≠ 0) (x : ZMod 2) : steenrodSq i • x = 0 := by
  simp [smul_zmod_def, hi]

variable {N : Type*} [AddCommGroup N] [Module ModTwoSteenrodAlgebra N]

/-- The augmentation ideal of the mod 2 Steenrod algebra, the kernel of `counit`. -/
noncomputable def augmentationIdeal : Ideal ModTwoSteenrodAlgebra :=
  RingHom.ker counit.toRingHom

/-- An operation lies in the augmentation ideal if and only if its augmentation vanishes. -/
@[simp]
theorem mem_augmentationIdeal_iff {a : ModTwoSteenrodAlgebra} :
    a ∈ augmentationIdeal ↔ counit a = 0 :=
  RingHom.mem_ker

/-- The augmentation ideal is two-sided. -/
instance : augmentationIdeal.IsTwoSided :=
  inferInstanceAs (RingHom.ker counit.toRingHom).IsTwoSided

/-- On a right module over the mod 2 Steenrod algebra killed by the augmentation ideal, every
element of nonzero degree acts by zero. -/
theorem op_smul_eq_zero_of_mem_grading {K : Type*} [Zero K] [SMul ModTwoSteenrodAlgebraᵐᵒᵖ K]
    (hK : ∀ a ∈ augmentationIdeal, ∀ x : K, MulOpposite.op a • x = 0) :
    ∀ i ≠ 0, ∀ a ∈ grading i, ∀ x : K, MulOpposite.op a • x = 0 :=
  fun _ hi a ha ↦ hK a (mem_augmentationIdeal_iff.2 (counit_eq_zero_of_mem_grading hi ha))

/-- A vector space `V` over `𝔽₂`, regarded as a right module over the mod 2 Steenrod algebra `A`
through the augmentation `A → 𝔽₂`, is a graded right `A`-module when placed in degree zero. -/
instance instGradedSMulTrivialGradingRestrictScalarsCounit (V : ModuleCat (ZMod 2)ᵐᵒᵖ)
    [Module (ZMod 2) ((ModuleCat.restrictScalars counit.toRingHom.op).obj V)] :
    SetLike.GradedSMul (InternalGrading.ofDecomposition grading).opposite.piece
      (InternalGrading.ofDecomposition (trivialGrading (ZMod 2)
        ((ModuleCat.restrictScalars counit.toRingHom.op).obj V))).piece :=
  gradedSMul_trivialGrading_of_smul_eq_zero fun _ hi _ ha _ ↦
    ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
      (by simp [counit_eq_zero_of_mem_grading hi ha]) _

/-- The Steenrod squares of positive degree lie in the augmentation ideal. -/
theorem steenrodSq_mem_augmentationIdeal {i : ℕ} (hi : i ≠ 0) :
    steenrodSq i ∈ augmentationIdeal := by
  simp [hi]

/-- For the augmentation ideal `I` and a submodule `P`, the elements of `I • P` are the sums of
elements `Sq^i x` with `i > 0` and `x ∈ P`. -/
theorem toAddSubgroup_augmentationIdeal_smul (P : Submodule ModTwoSteenrodAlgebra N) :
    (augmentationIdeal • P).toAddSubgroup =
      AddSubgroup.closure {y | ∃ i ≠ 0, ∃ x ∈ P, steenrodSq i • x = y} := by
  simpa [augmentationIdeal] using
    counit.toAddSubgroup_ker_smul adjoin_image_steenrodSq_ne_zero (by simp +contextual) P

/-- **Induction for the multiples of the augmentation ideal.** For the augmentation ideal `I` and a
submodule `P`, a property holds for the elements of `I • P` if it is preserved by addition and holds
for the elements `Sq^i x` with `i > 0` and `x ∈ P`. -/
@[elab_as_elim]
theorem augmentationIdeal_smul_induction_on {P : Submodule ModTwoSteenrodAlgebra N}
    {motive : N → Prop} {y : N} (hy : y ∈ augmentationIdeal • P)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (steenrodSq_smul : ∀ i ≠ 0, ∀ x ∈ P, motive (steenrodSq i • x)) : motive y :=
  counit.ker_smul_induction_on adjoin_image_steenrodSq_ne_zero (by simp +contextual) hy
    (by simpa using steenrodSq_smul 1 one_ne_zero 0 P.zero_mem) add
    (Set.forall_mem_image.2 steenrodSq_smul)

/-- **Nakayama's lemma for modules over the mod 2 Steenrod algebra which are bounded below.** Let
`N` be graded, such that `Sq^i` raises degrees by `i` and the grading vanishes below some degree. A
submodule `P` of `N`, homogeneous or not, with `P ≤ I • P` for the augmentation ideal `I` is
zero. -/
theorem eq_bot_of_le_augmentationIdeal_smul (𝒩 : ℤ → AddSubgroup N) [DirectSum.Decomposition 𝒩]
    (h𝒩 : ∀ (i : ℕ) (e : ℤ), ∀ x ∈ 𝒩 e, steenrodSq i • x ∈ 𝒩 (e + i)) {d₀ : ℤ}
    (hd₀ : ∀ d < d₀, 𝒩 d = ⊥) {P : Submodule ModTwoSteenrodAlgebra N}
    (hP : P ≤ augmentationIdeal • P) : P = ⊥ := by
  rw [← Submodule.toAddSubgroup_le, toAddSubgroup_augmentationIdeal_smul] at hP
  rw [← Submodule.toAddSubgroup_inj, Submodule.bot_toAddSubgroup]
  refine AddSubgroup.eq_bot_of_le_closure_smul 𝒩 (S := steenrodSq '' {i | i ≠ 0}) ?_ hd₀ ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, by simpa [Nat.pos_iff_ne_zero] using hi, h𝒩 i⟩
  · simpa using hP

end TauCeti.ModTwoSteenrodAlgebra
