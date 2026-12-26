/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# `ℤ_p`-modules and the `p`-adic topology

For a finite `ℤ_p`-module `M` with its module topology, which is the `p`-adic topology, the
multiples `pⁿ M` are open (`PadicInt.isOpen_span_smul_top`), because the ideals `pⁿ ℤ_p` are
open (`PadicInt.isOpen_span_pow`). This is the hypothesis on `M` of the finite-module results
about `TauCeti.latticeTopology` on `ℚ_p ⊗[ℤ_p] M`: `TauCeti.isOpenLattice_range`,
`TauCeti.t2Space_latticeTopology` and `TauCeti.isModuleTopology_latticeTopology`. Their
hypothesis on the powers of `p` is `PadicInt.exists_mem_powers_mem_jacobson`.

In a `ℤ_p`-module without a topology, the annihilator of an element that is killed by a power of `p`
is an open ideal of `ℤ_p` (`PadicInt.isOpen_torsionOf`).

An additive map from a finite `ℤ_p`-module with its module topology to a group killed by a power of
`p` is locally constant (`PadicInt.isLocallyConstant_of_pow_nsmul_eq_zero`).
-/

public section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- For a finite `ℤ_p`-module with its module topology, the multiples `pⁿ M` are open, because
the ideals `pⁿ ℤ_p` are open. -/
theorem isOpen_span_smul_top (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] (s : Submonoid.powers (p : ℤ_[p])) :
    IsOpen ((Ideal.span {(s : ℤ_[p])} • ⊤ : Submodule ℤ_[p] M) : Set M) := by
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.property
  refine IsModuleTopology.isOpen_smul_top ?_
  rw [← hn]
  exact isOpen_span_pow n

variable {p} in
/-- If an element of a `ℤ_p`-module is killed by a power of `p`, its annihilator is open. -/
theorem isOpen_torsionOf {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {m : M} {n : ℕ}
    (hn : (p : ℤ_[p]) ^ n • m = 0) : IsOpen (Ideal.torsionOf ℤ_[p] M m : Set ℤ_[p]) :=
  Ideal.isOpen_of_isOpen_subideal
    ((Ideal.span_singleton_le_iff_mem _).2 ((Ideal.mem_torsionOf_iff _ _).2 hn))
    (isOpen_span_pow n)

variable {p} in
/-- **An additive map from a finite `ℤ_p`-module, with its module topology, to a group killed by
`p ^ r` is locally constant**, since its kernel contains the open subgroup `p ^ r M`. -/
theorem isLocallyConstant_of_pow_nsmul_eq_zero {M D : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] [AddCommGroup D]
    {r : ℕ} (hD : ∀ d : D, p ^ r • d = 0) (φ : M →+ D) : IsLocallyConstant φ := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℤ_[p] M
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_of_continuousAt_zero φ ?_)
  rw [ContinuousAt, map_zero, nhds_discrete D, Filter.tendsto_pure]
  filter_upwards [(isOpen_span_smul_top p M ⟨(p : ℤ_[p]) ^ r, r, rfl⟩).mem_nhds (zero_mem _)]
    with z hz
  rw [SetLike.mem_coe, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, hD]

end PadicInt
