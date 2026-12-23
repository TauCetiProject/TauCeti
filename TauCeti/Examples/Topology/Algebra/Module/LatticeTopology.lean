/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.LatticeTopology
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.LatticeBaseChange
public import TauCeti.Topology.Algebra.Module.LatticeTopology.Finite
public import TauCeti.Topology.Algebra.Module.ModuleTopology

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

If `M` is moreover finitely generated with its module topology, which is the `p`-adic topology,
then the hypotheses of the finite case hold as well: the ideals `pⁿ ℤ_p` are open, and `p` lies in
the Jacobson radical of the local ring `ℤ_p`. So the image of `M` is an open lattice, and the
lattice topology on `ℚ_p ⊗[ℤ_p] M` is its unique Hausdorff vector-space topology. Moreover `M` is
compact, so for a continuous representation of a compact group on `M` the image of `M` is an
integral model of the representation on `ℚ_p ⊗[ℤ_p] M`, isomorphic to `M ⧸ M[p^∞]`.
-/

public section

open Filter Topology TensorProduct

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

omit [IsTopologicalAddGroup M] in
/-- For a finite `ℤ_p`-module with its module topology, the multiples `pⁿ M` are open: the ideals
`pⁿ ℤ_p` are closed balls, hence open. -/
theorem isOpen_smul_top [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M]
    (s : Submonoid.powers (p : ℤ_[p])) :
    IsOpen ((Ideal.span {(s : ℤ_[p])} • ⊤ : Submodule ℤ_[p] M) : Set M) := by
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.property
  refine IsModuleTopology.isOpen_smul_top ?_
  have : (Ideal.span {(s : ℤ_[p])} : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [← hn, SetLike.mem_coe, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))

/-- `p` is a nonunit of the local ring `ℤ_p`, so it lies in its Jacobson radical. -/
theorem exists_mem_powers_mem_jacobson :
    ∃ s ∈ Submonoid.powers (p : ℤ_[p]), s ∈ Ring.jacobson ℤ_[p] := by
  refine ⟨p, Submonoid.mem_powers _, ?_⟩
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact PadicInt.p_nonunit

-- For a finite `ℤ_p`-module `M` with its module topology, the image of `M` is an open lattice in
-- `ℚ_p ⊗[ℤ_p] M`, and the lattice topology is Hausdorff and is the module topology over `ℚ_p`.
example [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    IsOpenLattice (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
        (LinearMap.range (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)) ∧
      T2Space (ℚ_[p] ⊗[ℤ_[p]] M) ∧ IsModuleTopology ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  ⟨isOpenLattice_range (isOpen_smul_top p M),
    t2Space_latticeTopology (isOpen_smul_top p M) (exists_mem_powers_mem_jacobson p),
    isModuleTopology_latticeTopology (isOpen_smul_top p M) (exists_mem_powers_mem_jacobson p)
      ℚ_[p] PadicInt.range_algebraMap_mem_nhds_zero⟩

-- For a finite `ℤ_p`-module `M` with its module topology, a continuous representation of a
-- compact group on `M` gives one on `ℚ_p ⊗[ℤ_p] M` with the integral model given by the image of
-- `M`, and this integral model with its restricted action is `M ⧸ M[p^∞]`.
example [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (ρ : ContinuousRep G ℤ_[p] M) :
    letI := latticeTopology (.powers (p : ℤ_[p])) (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
    Nonempty (ContinuousRep.Iso
      (ρ.quotient (Submodule.torsion' ℤ_[p] M (Submonoid.powers (p : ℤ_[p])))
        fun g _ hx ↦ (ρ g).le_comap_torsion' _ hx)
      (ρ.latticeBaseChangeIntegralModel (.powers (p : ℤ_[p])) ℚ_[p]).toContinuousRep) :=
  have : CompactSpace M := Module.Finite.compactSpace ℤ_[p] M
  ⟨ρ.latticeBaseChangeIntegralModelIso
    (t2Space_latticeTopology (isOpen_smul_top p M) (exists_mem_powers_mem_jacobson p))⟩

end TauCeti.Examples.LatticeTopology
