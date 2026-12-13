/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.GroupTheory.CosetCover

/-!
# Separating finite families by an inner product

`TauCeti.exists_injective_inner_right` separates a finite family of distinct vectors by a
single real inner product functional. The argument follows B. Braams, `lean-NASC`,
`NASC/SplinesAndKernels/PositiveDefiniteKernels.lean`
(<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finitely many distinct vectors have distinct inner products with some vector: a real vector
space is not a finite union of proper subspaces. -/
theorem exists_injective_inner_right {ι : Type*} [Finite ι] {x : ι → E}
    (hx : Function.Injective x) : ∃ v : E, Function.Injective fun i ↦ inner ℝ v (x i) := by
  classical
  have _i : Fintype ι := Fintype.ofFinite ι
  let H (ij : ι × ι) : Subspace ℝ E := (innerSL ℝ (x ij.1 - x ij.2)).ker
  let S := (Finset.univ.filter fun ij : ι × ι ↦ ij.1 ≠ ij.2).image H
  have hS : ⊤ ∉ S := by
    intro h
    obtain ⟨⟨i, j⟩, hij, htop⟩ := Finset.mem_image.mp h
    have hm : x i - x j ∈ H (i, j) := by rw [htop]; exact Submodule.mem_top
    have hz : inner ℝ (x i - x j) (x i - x j) = 0 := LinearMap.mem_ker.mp hm
    exact sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hij).2) (inner_self_eq_zero.mp hz)
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem hS)
  refine ⟨v, fun i j hij ↦ ?_⟩
  by_contra h
  refine hv (Set.mem_iUnion₂.mpr ⟨H (i, j),
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, ?_⟩)
  have hij' : inner ℝ (x i) v = inner ℝ (x j) v :=
    (real_inner_comm v (x i)).trans (hij.trans (real_inner_comm v (x j)).symm)
  apply LinearMap.mem_ker.mpr
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left, sub_eq_zero]
    using hij'

end TauCeti
