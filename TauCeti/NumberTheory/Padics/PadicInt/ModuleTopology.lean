/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Finite `ℤ_p`-modules with the `p`-adic topology

For a finite `ℤ_p`-module `M` with its module topology, which is the `p`-adic topology, the
multiples `pⁿ M` are open (`PadicInt.isOpen_span_smul_top`), because the ideals `pⁿ ℤ_p` are
closed balls, hence open. Moreover `p` lies in the Jacobson radical of the local ring `ℤ_p`
(`PadicInt.exists_mem_powers_mem_jacobson`). These are the hypotheses on `M` and on the powers
of `p` of the finite-module results about `TauCeti.latticeTopology` on `ℚ_p ⊗[ℤ_p] M`:
`TauCeti.isOpenLattice_range`, `TauCeti.t2Space_latticeTopology` and
`TauCeti.isModuleTopology_latticeTopology`.
-/

public section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- For a finite `ℤ_p`-module with its module topology, the multiples `pⁿ M` are open: the ideals
`pⁿ ℤ_p` are closed balls, hence open. -/
theorem isOpen_span_smul_top (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] (s : Submonoid.powers (p : ℤ_[p])) :
    IsOpen ((Ideal.span {(s : ℤ_[p])} • ⊤ : Submodule ℤ_[p] M) : Set M) := by
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.property
  refine IsModuleTopology.isOpen_smul_top ?_
  have : (Ideal.span {(s : ℤ_[p])} : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [← hn, SetLike.mem_coe, mem_closedBall_zero_iff, norm_le_pow_iff_mem_span_pow]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p)))

/-- `p` is a nonunit of the local ring `ℤ_p`, so it lies in its Jacobson radical. -/
theorem exists_mem_powers_mem_jacobson :
    ∃ s ∈ Submonoid.powers (p : ℤ_[p]), s ∈ Ring.jacobson ℤ_[p] := by
  refine ⟨p, Submonoid.mem_powers _, ?_⟩
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact p_nonunit

end PadicInt
