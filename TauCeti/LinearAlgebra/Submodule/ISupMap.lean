/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Finite sums of images of submodules

For a finite family of semilinear maps `f i : M i → N` and submodules `p i` of `M i`, the elements
of the sum `⨆ i, (p i).map (f i)` of the images are the sums `∑ i, f i (x i)` with `x i ∈ p i`
(`Submodule.mem_iSup_map_iff_exists_sum`).
-/

public section

namespace Submodule

/-- An element lies in the sum of the images of the submodules `p i` under a finite family of
semilinear maps `f i` exactly when it is a sum `∑ i, f i (x i)` with `x i ∈ p i`. -/
theorem mem_iSup_map_iff_exists_sum {ι R R₂ N : Type*} {M : ι → Type*} [Fintype ι] [Semiring R]
    [Semiring R₂] {σ : R →+* R₂} [RingHomSurjective σ] [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [AddCommMonoid N] [Module R₂ N] {p : ∀ i, Submodule R (M i)}
    {f : ∀ i, M i →ₛₗ[σ] N} {y : N} :
    y ∈ ⨆ i, (p i).map (f i) ↔ ∃ x : ∀ i, M i, (∀ i, x i ∈ p i) ∧ ∑ i, f i (x i) = y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := (mem_iSup_finset_iff_exists_sum (s := Finset.univ)
      (fun i ↦ (p i).map (f i)) y).1 (by simpa only [Finset.mem_univ, iSup_pos] using hy)
    choose x hx hxμ using fun i ↦ mem_map.1 (μ i).property
    exact ⟨x, hx, by simpa only [hxμ] using hμ⟩
  · rintro ⟨x, hx, rfl⟩
    exact sum_mem fun i _ ↦ mem_iSup_of_mem i (mem_map_of_mem (hx i))

end Submodule
