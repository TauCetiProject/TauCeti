/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Endomorphisms that are scalars on submodules

Let `T` be an endomorphism of a module `M` that acts on each member of a set of submodules by a
scalar of a division semiring, which may depend on the submodule. For each `y` in the sum of these
submodules there is `s` in the sum with `T (T s) = T y`
(`Submodule.exists_mem_sSup_apply_apply_eq`). So `T` and `T²` have the same image on the sum, since
`T` preserves each member. An example is an endomorphism of a module over an algebra that is a
scalar on each simple submodule, on the sum of the simple submodules.
-/

public section

namespace Submodule

/-- Let `T` be an endomorphism that is a scalar on each member of a set `𝒩` of submodules. For
each `y` in the sum of the members there is `s` in the sum with `T (T s) = T y`. The scalars lie in
a division semiring `K`, which may differ from the ring `A` over which the submodules and `T` are
given. -/
theorem exists_mem_sSup_apply_apply_eq {K A M : Type*} [DivisionSemiring K] [Semiring A]
    [SMul K A] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower K A M] {T : M →ₗ[A] M}
    {𝒩 : Set (Submodule A M)} (hT : ∀ N ∈ 𝒩, ∃ c : K, ∀ y ∈ N, T y = c • y) {y : M}
    (hy : y ∈ sSup 𝒩) : ∃ s ∈ sSup 𝒩, T (T s) = T y := by
  rw [sSup_eq_iSup'] at hy
  induction hy using Submodule.iSup_induction' with
  | mem N y hy =>
    obtain ⟨c, hc⟩ := hT N N.property
    refine ⟨c⁻¹ • y, le_sSup N.property (N.val.smul_of_tower_mem _ hy), ?_⟩
    rw [T.map_smul_of_tower, hc y hy, T.map_smul_of_tower, T.map_smul_of_tower, hc y hy, smul_smul,
      smul_smul]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [inv_mul_cancel₀ hc0, one_mul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, hs, hsy⟩ := hy
    obtain ⟨t, ht, htz⟩ := hz
    exact ⟨s + t, add_mem hs ht, by simp only [map_add, hsy, htz]⟩

end Submodule
