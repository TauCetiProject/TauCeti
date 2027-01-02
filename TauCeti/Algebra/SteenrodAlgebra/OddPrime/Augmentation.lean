/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Grading
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# The augmentation ideal of the mod `p` Steenrod algebra

Let `p` be a prime, `A` the mod `p` Steenrod algebra and `I` its augmentation ideal, the kernel of
the augmentation `A → 𝔽_p`. For a submodule `P` of an `A`-module `M`, the submodule `I • P` consists
of the sums of elements `β x` and `P^i x` with `i > 0` and `x ∈ P`. For `P = M` it is the submodule
of decomposable elements, and the quotient by it is the module of coinvariants `𝔽_p ⊗_A M`.

If the module is graded, `β` raises degrees by one and `P^i` by `2 (p - 1) i`, and the grading is
bounded below, then `P ≤ I • P` implies `P = ⊥`. This form of Nakayama's lemma needs neither a
finiteness condition nor that `P` is homogeneous.

## Main definitions

* `TauCeti.OddPrimeSteenrodAlgebra.augmentationIdeal`: the augmentation ideal.
* `TauCeti.OddPrimeSteenrodAlgebra.instModuleZMod`: the field `𝔽_p` as an `A`-module.

## Main results

* `TauCeti.OddPrimeSteenrodAlgebra.op_smul_eq_zero_of_mem_grading`: a right module killed by the
  augmentation ideal is killed by every element of nonzero degree.
* `TauCeti.OddPrimeSteenrodAlgebra.instGradedSMulTrivialGradingRestrictScalarsCounit`: a vector
  space over `𝔽_p`, regarded as a right `A`-module through the augmentation and placed in degree
  zero, is a graded right `A`-module.
* `TauCeti.OddPrimeSteenrodAlgebra.toAddSubgroup_augmentationIdeal_smul`,
  `TauCeti.OddPrimeSteenrodAlgebra.augmentationIdeal_smul_induction_on`: the elements of `I • P`
  are the sums of elements `β x` and `P^i x` with `i > 0` and `x ∈ P`, and the resulting induction
  principle.
* `TauCeti.OddPrimeSteenrodAlgebra.eq_bot_of_le_augmentationIdeal_smul`: Nakayama's lemma for
  modules which are bounded below.
-/

public section

namespace TauCeti.OddPrimeSteenrodAlgebra

variable (p : ℕ) [Fact p.Prime] {N : Type*} [AddCommGroup N] [Module (OddPrimeSteenrodAlgebra p) N]

/-- The field `𝔽_p` is a module over the mod `p` Steenrod algebra through the augmentation. -/
noncomputable instance instModuleZMod : Module (OddPrimeSteenrodAlgebra p) (ZMod p) :=
  Module.compHom _ (counit (p := p)).toRingHom

variable {p} in
/-- The mod `p` Steenrod algebra acts on `𝔽_p` through its augmentation. -/
theorem smul_zmod_def (a : OddPrimeSteenrodAlgebra p) (x : ZMod p) : a • x = counit a * x :=
  (rfl)

/-- The Bockstein acts on `𝔽_p` by zero. -/
@[simp]
theorem bockstein_smul_zmod (x : ZMod p) : (bockstein : OddPrimeSteenrodAlgebra p) • x = 0 := by
  simp [smul_zmod_def]

/-- The reduced powers of positive degree act on `𝔽_p` by zero. -/
@[simp]
theorem reducedPower_smul_zmod {i : ℕ} (hi : i ≠ 0) (x : ZMod p) :
    (reducedPower i : OddPrimeSteenrodAlgebra p) • x = 0 := by
  simp [smul_zmod_def, hi]

/-- The augmentation ideal of the mod `p` Steenrod algebra, the kernel of `counit`. -/
noncomputable def augmentationIdeal : Ideal (OddPrimeSteenrodAlgebra p) :=
  RingHom.ker counit.toRingHom

variable {p}

/-- An operation lies in the augmentation ideal if and only if its augmentation vanishes. -/
@[simp]
theorem mem_augmentationIdeal_iff {a : OddPrimeSteenrodAlgebra p} :
    a ∈ augmentationIdeal p ↔ counit a = 0 :=
  RingHom.mem_ker

/-- The augmentation ideal is two-sided. -/
instance : (augmentationIdeal p).IsTwoSided :=
  inferInstanceAs (RingHom.ker counit.toRingHom).IsTwoSided

/-- On a right module over the mod `p` Steenrod algebra killed by the augmentation ideal, every
element of nonzero degree acts by zero. -/
theorem op_smul_eq_zero_of_mem_grading {K : Type*} [Zero K] [SMul (OddPrimeSteenrodAlgebra p)ᵐᵒᵖ K]
    (hK : ∀ a ∈ augmentationIdeal p, ∀ x : K, MulOpposite.op a • x = 0) :
    ∀ i ≠ 0, ∀ a ∈ grading p i, ∀ x : K, MulOpposite.op a • x = 0 :=
  fun _ hi a ha ↦ hK a (mem_augmentationIdeal_iff.2 (counit_eq_zero_of_mem_grading hi ha))

/-- A vector space `V` over `𝔽_p`, regarded as a right module over the mod `p` Steenrod algebra `A`
through the augmentation `A → 𝔽_p`, is a graded right `A`-module when placed in degree zero. -/
instance instGradedSMulTrivialGradingRestrictScalarsCounit (V : ModuleCat (ZMod p)ᵐᵒᵖ)
    [Module (ZMod p) ((ModuleCat.restrictScalars (counit (p := p)).toRingHom.op).obj V)] :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (grading p)).opposite.piece
      (InternalGrading.ofDecomposition (trivialGrading (ZMod p)
        ((ModuleCat.restrictScalars (counit (p := p)).toRingHom.op).obj V))).piece :=
  gradedSMul_trivialGrading_of_smul_eq_zero fun _ hi _ ha _ ↦
    ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
      (by simp [counit_eq_zero_of_mem_grading hi ha]) _

/-- The Bockstein lies in the augmentation ideal. -/
theorem bockstein_mem_augmentationIdeal : bockstein ∈ augmentationIdeal p := by
  simp

/-- The reduced powers of positive degree lie in the augmentation ideal. -/
theorem reducedPower_mem_augmentationIdeal {i : ℕ} (hi : i ≠ 0) :
    reducedPower i ∈ augmentationIdeal p := by
  simp [hi]

/-- For the augmentation ideal `I` and a submodule `P`, the elements of `I • P` are the sums of
elements `β x` and `P^i x` with `i > 0` and `x ∈ P`. -/
theorem toAddSubgroup_augmentationIdeal_smul (P : Submodule (OddPrimeSteenrodAlgebra p) N) :
    (augmentationIdeal p • P).toAddSubgroup =
      AddSubgroup.closure ({y | ∃ x ∈ P, (bockstein : OddPrimeSteenrodAlgebra p) • x = y} ∪
        {y | ∃ i ≠ 0, ∃ x ∈ P, (reducedPower i : OddPrimeSteenrodAlgebra p) • x = y}) := by
  refine (counit.toAddSubgroup_ker_smul adjoin_insert_bockstein_image_reducedPower_ne_zero
    (by simp +contextual) P).trans (congrArg _ ?_)
  ext y
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨s, rfl | ⟨i, hi, rfl⟩, x, hx, rfl⟩
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨i, hi, x, hx, rfl⟩]
  · rintro (⟨x, hx, rfl⟩ | ⟨i, hi, x, hx, rfl⟩)
    exacts [⟨_, Or.inl rfl, x, hx, rfl⟩, ⟨_, Or.inr ⟨i, hi, rfl⟩, x, hx, rfl⟩]

/-- **Induction for the multiples of the augmentation ideal.** For the augmentation ideal `I` and a
submodule `P`, a property holds for the elements of `I • P` if it is preserved by addition and holds
for the elements `β x` and `P^i x` with `i > 0` and `x ∈ P`. -/
@[elab_as_elim]
theorem augmentationIdeal_smul_induction_on {P : Submodule (OddPrimeSteenrodAlgebra p) N}
    {motive : N → Prop} {y : N} (hy : y ∈ augmentationIdeal p • P)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (bockstein_smul : ∀ x ∈ P, motive ((bockstein : OddPrimeSteenrodAlgebra p) • x))
    (reducedPower_smul : ∀ i ≠ 0, ∀ x ∈ P,
      motive ((reducedPower i : OddPrimeSteenrodAlgebra p) • x)) : motive y :=
  counit.ker_smul_induction_on adjoin_insert_bockstein_image_reducedPower_ne_zero
    (by simp +contextual) hy (by simpa using bockstein_smul 0 P.zero_mem) add
    (Set.forall_mem_insert.2 ⟨bockstein_smul, Set.forall_mem_image.2 reducedPower_smul⟩)

/-- **Nakayama's lemma for modules over the mod `p` Steenrod algebra which are bounded below.** Let
`N` be graded, such that `β` raises degrees by one, `P^i` raises them by `2 (p - 1) i`, and the
grading vanishes below some degree. A submodule `P` of `N`, homogeneous or not, with `P ≤ I • P` for
the augmentation ideal `I` is zero. -/
theorem eq_bot_of_le_augmentationIdeal_smul (𝒩 : ℤ → AddSubgroup N) [DirectSum.Decomposition 𝒩]
    (hβ : ∀ e, ∀ x ∈ 𝒩 e, (bockstein : OddPrimeSteenrodAlgebra p) • x ∈ 𝒩 (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ x ∈ 𝒩 e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • x ∈ 𝒩 (e + 2 * ((p - 1) * i)))
    {d₀ : ℤ} (hd₀ : ∀ d < d₀, 𝒩 d = ⊥) {P : Submodule (OddPrimeSteenrodAlgebra p) N}
    (hP' : P ≤ augmentationIdeal p • P) : P = ⊥ := by
  rw [← Submodule.toAddSubgroup_le, toAddSubgroup_augmentationIdeal_smul] at hP'
  rw [← Submodule.toAddSubgroup_inj, Submodule.bot_toAddSubgroup]
  have hp : (1 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine AddSubgroup.eq_bot_of_le_closure_smul 𝒩
    (S := insert (bockstein : OddPrimeSteenrodAlgebra p) (reducedPower '' {i | i ≠ 0})) ?_ hd₀ ?_
  · rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨1, one_pos, hβ⟩
    · refine ⟨2 * ((p - 1) * i), ?_, hP i⟩
      have hi : (0 : ℤ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
      positivity
  · refine hP'.trans (AddSubgroup.closure_mono ?_)
    rintro _ (⟨x, hx, rfl⟩ | ⟨i, hi, x, hx, rfl⟩)
    exacts [⟨_, Set.mem_insert _ _, x, hx, rfl⟩,
      ⟨_, Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩, x, hx, rfl⟩]

end TauCeti.OddPrimeSteenrodAlgebra
