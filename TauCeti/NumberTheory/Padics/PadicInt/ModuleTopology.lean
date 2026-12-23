/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Finite `ℤ_p`-modules with the `p`-adic topology

For a finite `ℤ_p`-module `M` with its module topology, which is the `p`-adic topology, the
multiples `pⁿ M` are open (`PadicInt.isOpen_span_smul_top`), because the ideals `pⁿ ℤ_p` are
open (`PadicInt.isOpen_span_pow`). Moreover `p` lies in the Jacobson radical of `ℤ_p`
(`PadicInt.p_mem_jacobson`), which gives the hypothesis
`PadicInt.exists_mem_powers_mem_jacobson` on the powers of `p`. These are the hypotheses on `M`
and on the powers of `p` of the finite-module results about `TauCeti.latticeTopology` on
`ℚ_p ⊗[ℤ_p] M`: `TauCeti.isOpenLattice_range`, `TauCeti.t2Space_latticeTopology` and
`TauCeti.isModuleTopology_latticeTopology`.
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

/-- Some power of `p`, namely `p` itself, lies in the Jacobson radical of `ℤ_p`. This is the
hypothesis on `S = {pⁿ}` in `TauCeti.t2Space_latticeTopology` and
`TauCeti.isModuleTopology_latticeTopology`. -/
theorem exists_mem_powers_mem_jacobson :
    ∃ s ∈ Submonoid.powers (p : ℤ_[p]), s ∈ Ring.jacobson ℤ_[p] :=
  ⟨p, Submonoid.mem_powers _, p_mem_jacobson⟩

end PadicInt
