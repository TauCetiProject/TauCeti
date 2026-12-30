/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Analysis.Normed.Module.UnitBallLattice
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Discrete quotients of `p`-adic topological modules

Let `f : V → W` be a continuous surjective homomorphism from a topological module onto a discrete
group. If `p` is topologically nilpotent in the scalars, for example in `ℤ_p` or `ℚ_p`, then for
every `v` the sequence `pⁿ v` tends to `0`, so it is eventually in the kernel, and `W` is a
`p`-group. If the kernel `T` of `f` is compact and `n` is invertible in the scalars, then `W` has
finite `n`-torsion: its `n`-torsion is the image of the compact set `n⁻¹ T`.

The example is `W = V / T` for a lattice `T` in a finite-dimensional `ℚ_p`-vector space `V`, where
`W` is isomorphic to a finite sum of copies of `ℚ_p/ℤ_p`. More generally, let `K` be a normed field
in which the elements of norm at most `1` form a subring `O`, such as a finite extension of `ℚ_p`
with its ring of integers. The projection of a `K`-vector space `V` modulo a finitely generated
`O`-submodule has compact kernel if `K` is proper, and the quotient by an `O`-submodule spanning `V`
is discrete if `V` is finite-dimensional and `K` is complete.

## Main results

* `AddMonoidHom.isAddPGroup_of_continuous_of_surjective`: a discrete quotient of a topological
  module over a ring in which `p` is topologically nilpotent is a `p`-group.
* `AddMonoidHom.finite_torsionBy_of_isCompact_ker`: a discrete quotient by a compact subgroup of a
  topological module over a ring in which `n` is invertible has finite `n`-torsion.
* `Submodule.FG.isCompact_ker_mkQ_of_forall_mem_iff_norm_le_one`: the projection modulo a finitely
  generated `O`-submodule has compact kernel.
* `Submodule.discreteTopology_quotient_of_span_eq_top_of_forall_mem_iff_norm_le_one`: the quotient
  by a spanning `O`-submodule is discrete.
-/

public section

open Filter Topology
open scoped AddSubgroup

section DiscreteQuotient

variable {R V W : Type*} [AddCommGroup V] [TopologicalSpace V]
  [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]

/-- **A discrete quotient of a `p`-adic topological module is a `p`-group.** Let `p` be
topologically nilpotent in a topological (semi)ring `R`, for example `R = ℤ_p`. If `f : V → W` is a
continuous surjective homomorphism from a topological `R`-module onto a discrete group, then `W` is
a `p`-group. -/
theorem AddMonoidHom.isAddPGroup_of_continuous_of_surjective [Semiring R] [TopologicalSpace R]
    [Module R V] [ContinuousSMul R V] {p : ℕ} (hp : IsTopologicallyNilpotent (p : R)) (f : V →+ W)
    (hf : Continuous f) (hfs : Function.Surjective f) : IsAddPGroup p W := by
  intro w
  obtain ⟨v, rfl⟩ := hfs w
  have h : Tendsto (fun n : ℕ ↦ f ((p : R) ^ n • v)) atTop (𝓝 0) := by
    simpa using (hf.tendsto _).comp (hp.smul_const v)
  rw [nhds_discrete, tendsto_pure] at h
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, ?_⟩
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul] at hn

/-- **A discrete quotient by a compact subgroup has finite `n`-torsion** when the integer `n` is
invertible in the scalars. If `f : V → W` is a continuous surjective homomorphism with compact
kernel from an `R`-module on which every scalar acts continuously onto a discrete group, and `n` is
a unit of `R`, then `W` has finite `n`-torsion. For example `R = ℚ_p` and `n ≠ 0`. -/
theorem AddMonoidHom.finite_torsionBy_of_isCompact_ker [Ring R] [Module R V]
    [ContinuousConstSMul R V] {n : ℤ} (hn : IsUnit (n : R)) (f : V →+ W) (hf : Continuous f)
    (hfs : Function.Surjective f) (hker : IsCompact (f.ker : Set V)) : Finite W[n] := by
  obtain ⟨u, hu⟩ := hn
  refine (((hker.image (continuous_const_smul (↑u⁻¹ : R))).image hf).finite_of_discrete).subset
    fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := hfs w
  refine ⟨v, ⟨(u : R) • v, ?_, by simp [smul_smul]⟩, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hu, Int.cast_smul_eq_zsmul, map_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).1 hw

end DiscreteQuotient

namespace Submodule

variable {K V : Type*} [AddCommGroup V] [TopologicalSpace V]

/-- **The projection modulo a lattice has compact kernel.** Let `K` be a proper normed commutative
ring in which the elements of norm at most `1` form a subring `O`, and let `L` be a finitely
generated `O`-submodule of a topological `K`-module `V`. Then the kernel of `V → V / L` is
compact. -/
theorem FG.isCompact_ker_mkQ_of_forall_mem_iff_norm_le_one [NormedCommRing K] [ProperSpace K]
    [Module K V] [ContinuousSMul K V] [ContinuousAdd V] {O : Subring K} {L : Submodule O V}
    (hL : L.FG) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) :
    IsCompact (L.mkQ.toAddMonoidHom.ker : Set V) := by
  rw [← LinearMap.ker_toAddSubgroup, L.ker_mkQ]
  exact hL.isCompact_of_forall_mem_iff_norm_le_one hO

/-- **The quotient by a full lattice is discrete.** Let `K` be a complete normed field in which the
elements of norm at most `1` form a subring `O`, and let `L` be an `O`-submodule of a
finite-dimensional Hausdorff topological `K`-vector space `V` which spans `V` over `K`. Then `V / L`
is discrete. -/
theorem discreteTopology_quotient_of_span_eq_top_of_forall_mem_iff_norm_le_one [NormedField K]
    [CompleteSpace K] [Module K V] [ContinuousSMul K V] [IsTopologicalAddGroup V] [T2Space V]
    [FiniteDimensional K V] {O : Subring K} {L : Submodule O V} (hL : span K (L : Set V) = ⊤)
    (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) : DiscreteTopology (V ⧸ L) :=
  Quotient.discreteTopology_of_isOpen L (isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one hL hO)

end Submodule
