/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Basic
import TauCeti.Algebra.DirectSum.Internal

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

## Main results

* `TauCeti.ModTwoSteenrodAlgebra.toAddSubgroup_augmentationIdeal_smul`,
  `TauCeti.ModTwoSteenrodAlgebra.augmentationIdeal_smul_induction_on`: the elements of `I • P` are
  the sums of elements `Sq^i x` with `i > 0` and `x ∈ P`, and the resulting induction principle.
* `TauCeti.ModTwoSteenrodAlgebra.eq_bot_of_le_augmentationIdeal_smul`: Nakayama's lemma for modules
  which are bounded below.
-/

public section

namespace TauCeti.ModTwoSteenrodAlgebra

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

/-- The Steenrod squares of positive degree lie in the augmentation ideal. -/
theorem steenrodSq_mem_augmentationIdeal {i : ℕ} (hi : i ≠ 0) :
    steenrodSq i ∈ augmentationIdeal := by
  simp [hi]

/-- A Steenrod operation `a` acts on an element of `P` as its augmentation does, up to a sum of
elements `Sq^i x` with `i > 0` and `x ∈ P`. -/
private theorem sub_algebraMap_counit_smul_mem_closure {P : Submodule ModTwoSteenrodAlgebra N}
    (a : ModTwoSteenrodAlgebra) {x : N} (hx : x ∈ P) :
    (a - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (counit a)) • x ∈
      AddSubgroup.closure {y | ∃ i ≠ 0, ∃ x ∈ P, steenrodSq i • x = y} := by
  have ha : a ∈ Algebra.adjoin (ZMod 2) (Set.range steenrodSq) := by simp [adjoin_range_steenrodSq]
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    obtain rfl | hi := eq_or_ne i 0
    · simp
    · refine AddSubgroup.subset_closure ⟨i, hi, x, hx, ?_⟩
      simp [hi]
  | algebraMap c => simp
  | add a b _ _ ha hb => simpa [sub_smul, add_smul, add_sub_add_comm] using add_mem (ha hx) (hb hx)
  | mul a b _ _ ha hb =>
    have h : (a * b - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (counit (a * b))) • x =
        (a - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (counit a)) • b • x +
          algebraMap (ZMod 2) ModTwoSteenrodAlgebra (counit a) •
            (b - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (counit b)) • x := by
      simp only [map_mul, sub_smul, mul_smul, smul_sub]
      abel
    rw [h]
    refine add_mem (ha (P.smul_mem b hx)) ?_
    obtain hc | hc : counit a = 0 ∨ counit a = 1 := by generalize counit a = c; decide +revert
    · simp [hc]
    · simpa [hc] using hb hx

/-- For the augmentation ideal `I` and a submodule `P`, the elements of `I • P` are the sums of
elements `Sq^i x` with `i > 0` and `x ∈ P`. -/
theorem toAddSubgroup_augmentationIdeal_smul (P : Submodule ModTwoSteenrodAlgebra N) :
    (augmentationIdeal • P).toAddSubgroup =
      AddSubgroup.closure {y | ∃ i ≠ 0, ∃ x ∈ P, steenrodSq i • x = y} := by
  refine le_antisymm (fun y hy ↦ ?_) ((AddSubgroup.closure_le _).2 ?_)
  · refine Submodule.smul_induction_on hy (fun a ha x hx ↦ ?_) fun _ _ ↦ add_mem
    simpa [mem_augmentationIdeal_iff.1 ha] using sub_algebraMap_counit_smul_mem_closure a hx
  · rintro _ ⟨i, hi, x, hx, rfl⟩
    exact Submodule.smul_mem_smul (steenrodSq_mem_augmentationIdeal hi) hx

/-- **Induction for the multiples of the augmentation ideal.** For the augmentation ideal `I` and a
submodule `P`, a property holds for the elements of `I • P` if it is preserved by addition and holds
for the elements `Sq^i x` with `i > 0` and `x ∈ P`. -/
@[elab_as_elim]
theorem augmentationIdeal_smul_induction_on {P : Submodule ModTwoSteenrodAlgebra N}
    {motive : N → Prop} {y : N} (hy : y ∈ augmentationIdeal • P)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (steenrodSq_smul : ∀ i ≠ 0, ∀ x ∈ P, motive (steenrodSq i • x)) : motive y := by
  rw [← Submodule.mem_toAddSubgroup, toAddSubgroup_augmentationIdeal_smul] at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, x, hx, rfl⟩ := hy
    exact steenrodSq_smul i hi x hx
  | zero => simpa using steenrodSq_smul 1 one_ne_zero 0 P.zero_mem
  | add y z _ _ hy hz => exact add y z hy hz
  | neg y _ hy =>
    rwa [neg_eq_of_add_eq_zero_left ((two_nsmul y).symm.trans
      (ModTwoSteenrodAlgebra.two_nsmul_eq_zero y))]

/-- **Nakayama's lemma for modules over the mod 2 Steenrod algebra which are bounded below.** Let
`N` be graded, such that `Sq^i` raises degrees by `i` and the grading vanishes below some degree. A
submodule `P` of `N`, homogeneous or not, with `P ≤ I • P` for the augmentation ideal `I` is
zero. -/
theorem eq_bot_of_le_augmentationIdeal_smul (𝒩 : ℤ → AddSubgroup N) [DirectSum.Decomposition 𝒩]
    (h𝒩 : ∀ (i : ℕ) (e : ℤ), ∀ x ∈ 𝒩 e, steenrodSq i • x ∈ 𝒩 (e + i)) {d₀ : ℤ}
    (hd₀ : ∀ d < d₀, 𝒩 d = ⊥) {P : Submodule ModTwoSteenrodAlgebra N}
    (hP : P ≤ augmentationIdeal • P) : P = ⊥ := by
  -- By induction on `k`, the elements of `P` have no components in degrees below `d₀ + k`.
  have key (k : ℕ) : ∀ x ∈ P, ∀ d < d₀ + k, (DirectSum.decompose 𝒩 x d : N) = 0 := by
    induction k with
    | zero =>
      exact fun x _ d hd ↦ AddSubgroup.mem_bot.1 <|
        (hd₀ d (by simpa using hd)).le (DirectSum.decompose 𝒩 x d).property
    | succ k ih =>
      intro x hx
      refine augmentationIdeal_smul_induction_on (hP hx)
        (fun y z hy hz d hd ↦ by simp [hy d hd, hz d hd]) fun i hi x hx d hd ↦ ?_
      obtain ⟨e, rfl⟩ : ∃ e, d = e + i := ⟨d - i, by ring⟩
      have h := DirectSum.map_decompose_shift 𝒩 𝒩
        (DistribSMul.toAddMonoidHom N (steenrodSq i)) (· + (i : ℤ)) (add_left_injective _)
        (h𝒩 i) e x
      simp only [DistribSMul.toAddMonoidHom_apply] at h
      rw [← h, ih x hx e (by push_cast at hd; lia), smul_zero]
  refine (Submodule.eq_bot_iff P).2 fun x hx ↦ (DirectSum.decompose 𝒩).injective ?_
  ext d
  simpa using key (d + 1 - d₀).toNat x hx d (by lia)

end TauCeti.ModTwoSteenrodAlgebra
