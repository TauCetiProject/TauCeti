/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic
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

## Main results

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
  have hS : Algebra.adjoin (ZMod p)
      (insert bockstein (reducedPower '' {i | i ≠ 0}) : Set (OddPrimeSteenrodAlgebra p)) = ⊤ := by
    rw [← Algebra.adjoin_insert_one, eq_top_iff, ← adjoin_insert_bockstein_range_reducedPower]
    refine Algebra.adjoin_mono (Set.insert_subset (by simp) (Set.range_subset_iff.2 fun i ↦ ?_))
    obtain rfl | hi := eq_or_ne i 0
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hi))
  refine (counit.toAddSubgroup_ker_smul hS (by simp +contextual) P).trans (congrArg _ ?_)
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
      motive ((reducedPower i : OddPrimeSteenrodAlgebra p) • x)) : motive y := by
  rw [← Submodule.mem_toAddSubgroup, toAddSubgroup_augmentationIdeal_smul] at hy
  -- The generators are closed under negation, since `-(a • x) = a • (-x)`.
  have mem : ∀ y ∈ ({y | ∃ x ∈ P, (bockstein : OddPrimeSteenrodAlgebra p) • x = y} ∪
      {y | ∃ i ≠ 0, ∃ x ∈ P, (reducedPower i : OddPrimeSteenrodAlgebra p) • x = y}),
      motive y ∧ motive (-y) := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨i, hi, x, hx, rfl⟩)
    · exact ⟨bockstein_smul x hx, by simpa using bockstein_smul (-x) (P.neg_mem hx)⟩
    · exact ⟨reducedPower_smul i hi x hx, by simpa using reducedPower_smul i hi (-x) (P.neg_mem hx)⟩
  induction hy using AddSubgroup.closure_induction'' with
  | mem y hy => exact (mem y hy).1
  | neg_mem y hy => exact (mem y hy).2
  | zero => simpa using bockstein_smul 0 P.zero_mem
  | add y z _ _ hy hz => exact add y z hy hz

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
