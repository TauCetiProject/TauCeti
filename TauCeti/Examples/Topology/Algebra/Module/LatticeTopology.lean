/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.LatticeTopology
public import TauCeti.Topology.Algebra.Module.LatticeTopology.Adic

/-!
# Checks: the lattice topology on `ℚ_p ⊗[ℤ_p] M`

For `ℤ_p ⊆ ℚ_p` and the powers of `p`, the hypotheses of the scalar-extension results about
`TauCeti.latticeTopology` hold: `ℤ_p` is a neighbourhood of zero in `ℚ_p`
(`PadicInt.range_algebraMap_mem_nhds_zero`), and `p ^ n → 0`
(`PadicInt.zero_mem_closure_algebraMap_image_powers`).
So for every `ℤ_p`-module `M` with a group topology, Hausdorff or not, `ℚ_p ⊗[ℤ_p] M` with the
lattice topology is a topological `ℚ_p`-vector space with the universal property for continuous
`ℤ_p`-linear maps from `M`, and a jointly continuous representation of a compact group on `M`
gives one on `ℚ_p ⊗[ℤ_p] M`.

If `M` is finitely generated and every `p ^ n • M` is a neighbourhood of zero, as for the `p`-adic
topology, then the image of `M` is open in `ℚ_p ⊗[ℤ_p] M`, and the lattice topology is the module
topology of this finite-dimensional `ℚ_p`-vector space, as `p` lies in the maximal ideal of `ℤ_p`.
-/

public section

open Filter Topology TensorProduct Pointwise

namespace TauCeti.Examples.LatticeTopology

variable (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]

-- `ℚ_p ⊗[ℤ_p] M` with the lattice topology is a topological `ℚ_p`-vector space.
example : @ContinuousSMul ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) _ _
    (latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :=
  continuousSMul_latticeTopology _ _ ℚ_[p] PadicInt.range_algebraMap_mem_nhds_zero

-- A continuous `ℤ_p`-linear map from `M` to a topological `ℚ_p`-vector space with a basis of
-- open `ℤ_p`-submodules extends uniquely to `ℚ_p ⊗[ℤ_p] M`.
example {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℚ_[p] W] [IsLinearTopology ℤ_[p] W] (g : M →ₗ[ℤ_[p]] W) (hg : Continuous g) :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    ∃! g' : ℚ_[p] ⊗[ℤ_[p]] M →ₗ[ℚ_[p]] W,
      Continuous g' ∧ g'.restrictScalars ℤ_[p] ∘ₗ TensorProduct.mk ℤ_[p] ℚ_[p] M 1 = g :=
  existsUnique_continuous_comp_eq_latticeTopology _ _ ℚ_[p]
    PadicInt.zero_mem_closure_algebraMap_image_powers g hg

-- The lattice topology is the finest such topology on `ℚ_p ⊗[ℤ_p] M`, as `ℤ_p` is a
-- neighbourhood of zero in `ℚ_p`.
example (t : TopologicalSpace (ℚ_[p] ⊗[ℤ_[p]] M)) [@IsTopologicalAddGroup _ t _]
    [@ContinuousSMul ℚ_[p] _ _ _ t] [@IsLinearTopology ℤ_[p] _ _ _ _ t]
    (hf : Continuous[_, t] (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :
    latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1) ≤ t :=
  latticeTopology_le _ _ ℚ_[p] PadicInt.zero_mem_closure_algebraMap_image_powers t hf

-- A continuous representation of a compact group on `M` acts continuously on `ℚ_p ⊗[ℤ_p] M`, by
-- the base change of its operators.
example {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (ρ : ContinuousRep G ℤ_[p] M)
    (g : G) :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    ρ.latticeBaseChange (.powers (p : ℤ_[p])) ℚ_[p] g = (ρ g).baseChange ℚ_[p] :=
  ContinuousRep.latticeBaseChange_apply _ ℚ_[p] ρ g

-- For a finitely generated `M` in which every `p ^ n • M` is a neighbourhood of zero, the image of
-- `M` is open in `ℚ_p ⊗[ℤ_p] M`.
example [Module.Finite ℤ_[p] M]
    (hM : ∀ s : Submonoid.powers (p : ℤ_[p]),
      (((s : ℤ_[p]) • ⊤ : Submodule ℤ_[p] M) : Set M) ∈ 𝓝 0) :
    IsOpen[latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)]
      (Set.range (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :=
  isOpen_range_latticeTopology hM

-- For such an `M`, the lattice topology is the module topology of the finite-dimensional
-- `ℚ_p`-vector space `ℚ_p ⊗[ℤ_p] M`, so continuous representations on `M` give continuous
-- representations on a finite-dimensional `ℚ_p`-vector space with its module topology.
example [Module.Finite ℤ_[p] M]
    (hM : ∀ s : Submonoid.powers (p : ℤ_[p]),
      (((s : ℤ_[p]) • ⊤ : Submodule ℤ_[p] M) : Set M) ∈ 𝓝 0) :
    @IsModuleTopology ℚ_[p] _ (ℚ_[p] ⊗[ℤ_[p]] M) _ _
      (latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) :=
  isModuleTopology_latticeTopology ℚ_[p] PadicInt.range_algebraMap_mem_nhds_zero hM
    (Submonoid.mem_powers _) (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _)

end TauCeti.Examples.LatticeTopology
