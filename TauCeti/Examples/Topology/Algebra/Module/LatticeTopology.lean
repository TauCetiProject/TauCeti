/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.LatticeTopology

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Checks: the lattice topology on `ℚ_p ⊗[ℤ_p] M`

For `ℤ_p ⊆ ℚ_p` and the powers of `p`, the hypotheses of the scalar-extension results about
`TauCeti.latticeTopology` hold: `ℤ_p` is a neighbourhood of zero in `ℚ_p`, and `p ^ n → 0`.
So for every `ℤ_p`-module `M` with a group topology, Hausdorff or not, `ℚ_p ⊗[ℤ_p] M` with the
lattice topology is a topological `ℚ_p`-vector space with the universal property for continuous
`ℤ_p`-linear maps from `M`, and a jointly continuous representation of a compact group on `M`
gives one on `ℚ_p ⊗[ℤ_p] M`.
-/

public section

open Filter Topology TensorProduct

namespace TauCeti.Examples.LatticeTopology

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p` is a neighbourhood of zero in `ℚ_p`. -/
theorem range_mem_nhds_zero : Set.range (algebraMap ℤ_[p] ℚ_[p]) ∈ 𝓝 (0 : ℚ_[p]) :=
  PadicInt.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨0, by simp⟩

/-- `0` is a limit of powers of `p` in `ℚ_p`. -/
theorem zero_mem_closure :
    (0 : ℚ_[p]) ∈ closure (algebraMap ℤ_[p] ℚ_[p] '' Submonoid.powers (p : ℤ_[p])) :=
  mem_closure_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
    (Eventually.of_forall fun n ↦ ⟨(p : ℤ_[p]) ^ n, ⟨n, rfl⟩, by simp⟩)

variable (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]

-- `ℚ_p ⊗[ℤ_p] M` with the lattice topology is a topological `ℚ_p`-vector space.
example : @ContinuousSMul ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) _ _
    (latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :=
  continuousSMul_latticeTopology _ _ ℚ_[p] (range_mem_nhds_zero p)

-- A continuous `ℤ_p`-linear map from `M` to a topological `ℚ_p`-vector space with a basis of
-- open `ℤ_p`-submodules extends uniquely to `ℚ_p ⊗[ℤ_p] M`.
example {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℚ_[p] W] [IsLinearTopology ℤ_[p] W] (g : M →ₗ[ℤ_[p]] W) (hg : Continuous g) :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    ∃! g' : ℚ_[p] ⊗[ℤ_[p]] M →ₗ[ℚ_[p]] W,
      Continuous g' ∧ g'.restrictScalars ℤ_[p] ∘ₗ TensorProduct.mk ℤ_[p] ℚ_[p] M 1 = g :=
  existsUnique_continuous_comp_eq_latticeTopology _ _ ℚ_[p] (zero_mem_closure p) g hg

-- The lattice topology is the finest such topology on `ℚ_p ⊗[ℤ_p] M`.
example (t : TopologicalSpace (ℚ_[p] ⊗[ℤ_[p]] M)) [@IsTopologicalAddGroup _ t _]
    [@ContinuousSMul ℚ_[p] _ _ _ t] [@IsLinearTopology ℤ_[p] _ _ _ _ t]
    (hf : Continuous[_, t] (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :
    latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1) ≤ t :=
  latticeTopology_le _ _ ℚ_[p] (zero_mem_closure p) t hf

-- A continuous representation of a compact group on `M` acts continuously on `ℚ_p ⊗[ℤ_p] M`, by
-- the base change of its operators.
example {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (ρ : ContinuousRep G ℤ_[p] M)
    (g : G) :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    ρ.latticeBaseChange (.powers (p : ℤ_[p])) ℚ_[p] g = (ρ g).baseChange ℚ_[p] :=
  ContinuousRep.latticeBaseChange_apply _ ℚ_[p] ρ g

end TauCeti.Examples.LatticeTopology
