/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.IsOpen

/-!
# Derivative bounds on a compact set for a map smooth at its points

If a map is `C^n` at every point of a compact set `K`, then its derivatives of order at most `n` are
bounded on `K` by one constant. In contrast to
`ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen` no open set of smoothness is given, and in
contrast to `ContDiffOn.exists_bound_iteratedFDerivWithin` the derivatives are not taken within `K`.

## Main results

* `IsCompact.exists_nonneg_bound_iteratedFDeriv`: the bound for the iterated Fréchet derivatives.
* `IsCompact.exists_nonneg_bound_iteratedDeriv`: the bound for the iterated derivatives of a
  function of one variable.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a map is `C^n` at every point of a compact set, its derivatives of order at most `n` are
bounded there by a single nonnegative constant. -/
theorem IsCompact.exists_nonneg_bound_iteratedFDeriv {f : E → F} {K : Set E} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt 𝕜 n f x) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C := by
  obtain ⟨U, hU, hKU, hfU⟩ := TauCeti.exists_isOpen_superset_contDiffOn (by simp) hf
  exact hfU.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU

/-- If a function of one variable is `C^n` at every point of a compact set, its iterated derivatives
of order at most `n` are bounded there by a single nonnegative constant. -/
theorem IsCompact.exists_nonneg_bound_iteratedDeriv {f : 𝕜 → F} {K : Set 𝕜} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt 𝕜 n f x) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedDeriv i f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    hK.exists_nonneg_bound_iteratedFDeriv hf
