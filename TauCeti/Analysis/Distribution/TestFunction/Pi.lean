/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Finite families of test functions

A finite family `ψ : κ → 𝓓^{n}(Ω, F)` of test functions on `Ω` defines the map
`x ↦ (ψ_i(x))_i` with values in `κ → F`. It is `Cⁿ` (`TestFunction.contDiff_pi`) and its
topological support lies in `Ω` (`TestFunction.tsupport_pi_subset`).
-/

public section

open TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- The map `x ↦ (ψ_i(x))_i` of a finite family of `Cⁿ` test functions is `Cⁿ`. -/
theorem contDiff_pi [Fintype κ] (ψ : κ → 𝓓^{n}(Ω, F)) : ContDiff ℝ n fun x i => ψ i x :=
  _root_.contDiff_pi.2 fun i => (ψ i).contDiff

/-- The map `x ↦ (ψ_i(x))_i` of a finite family of test functions on `Ω` has topological support
in `Ω`. -/
theorem tsupport_pi_subset [Finite κ] (ψ : κ → 𝓓^{n}(Ω, F)) :
    tsupport (fun x i => ψ i x) ⊆ Ω := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun i =>
    isClosed_tsupport (ψ i))).trans (Set.iUnion_subset fun i => (ψ i).tsupport_subset)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩

end TestFunction
