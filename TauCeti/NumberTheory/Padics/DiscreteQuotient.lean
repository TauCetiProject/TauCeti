/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.PGroup
public import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Discrete quotients of `p`-adic topological modules

Let `f : V → W` be a continuous surjective homomorphism from a topological `ℤ_p`-module onto a
discrete group. For every `v` the sequence `pⁿ v` tends to `0`, so it is eventually in the kernel,
and `W` is a `p`-group. If moreover `V` is a `ℚ_p`-module and the kernel `T` of `f` is compact, then
`W` has finite `p`-torsion: its `p`-torsion is the image of the compact set `p⁻¹ T`.

The example is `W = V / T` for a lattice `T` in a finite-dimensional `ℚ_p`-vector space `V`, where
`W` is isomorphic to a finite sum of copies of `ℚ_p/ℤ_p`.

## Main results

* `AddMonoidHom.isAddPGroup_of_continuous_of_surjective`: a discrete quotient of a topological
  `ℤ_p`-module is a `p`-group.
* `AddMonoidHom.finite_torsionBy_of_isCompact_ker`: a discrete quotient of a topological
  `ℚ_p`-module by a compact subgroup has finite `p`-torsion.
-/

public section

open Filter Topology
open scoped AddSubgroup

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [TopologicalSpace V]
  {W : Type*} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]

variable (p) in
/-- **A discrete quotient of a topological `ℤ_p`-module is a `p`-group.** If `f : V → W` is a
continuous surjective homomorphism from a topological `ℤ_p`-module onto a discrete group, then `W`
is a `p`-group. -/
theorem AddMonoidHom.isAddPGroup_of_continuous_of_surjective [Module ℤ_[p] V]
    [ContinuousSMul ℤ_[p] V] (f : V →+ W) (hf : Continuous f) (hfs : Function.Surjective f) :
    IsAddPGroup p W := by
  intro w
  obtain ⟨v, rfl⟩ := hfs w
  have hp : Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one PadicInt.norm_p_lt_one
  have h : Tendsto (fun n : ℕ ↦ f ((p : ℤ_[p]) ^ n • v)) atTop (𝓝 0) := by
    simpa using (hf.tendsto _).comp (hp.smul_const v)
  rw [nhds_discrete, tendsto_pure] at h
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, ?_⟩
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul] at hn

variable (p) in
/-- **A discrete quotient of a `ℚ_p`-module by a compact subgroup has finite `p`-torsion.** If
`f : V → W` is a continuous surjective homomorphism with compact kernel from a topological
`ℚ_p`-module onto a discrete group, then `W` has finite `p`-torsion. -/
theorem AddMonoidHom.finite_torsionBy_of_isCompact_ker [Module ℚ_[p] V]
    [ContinuousConstSMul ℚ_[p] V] (f : V →+ W) (hf : Continuous f) (hfs : Function.Surjective f)
    (hker : IsCompact (f.ker : Set V)) : Finite W[p] := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  refine (((hker.image (continuous_const_smul (p : ℚ_[p])⁻¹)).image hf).finite_of_discrete).subset
    fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := hfs w
  refine ⟨v, ⟨(p : ℚ_[p]) • v, ?_, inv_smul_smul₀ hp v⟩, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact AddSubgroup.torsionBy.nsmul_iff.1 hw
