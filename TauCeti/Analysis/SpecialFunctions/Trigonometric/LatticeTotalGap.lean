/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Order.Field
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!

# Total lattice gap

Defines the coupling function `stringTension β = -log (tanh β)` and proves its positivity
for `β > 0`, together with positivity of the combined minimum against the path-graph
spectral factor `(SimpleGraph.pathGraph N).largestEigenvalue / 2` for `2 ≤ N`.

## Main results

* `TauCeti.TightBinding.stringTension`: coupling function `-log (tanh β)`.
* `TauCeti.TightBinding.latticeTotalGap`: minimum of the path-graph spectral factor and
  `stringTension β`.
* `TauCeti.TightBinding.stringTension_pos`: positivity for `β > 0`.
* `TauCeti.TightBinding.latticeTotalGap_pos`: positivity for `2 ≤ N`, `β > 0`.
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real SimpleGraph

/-! ## String tension and total gap -/

/-- Coupling function `-log (tanh β)`. -/
noncomputable def stringTension (β : ℝ) : ℝ := -log (tanh β)

/-- Combined minimum of the path-graph spectral factor `(pathGraph N).largestEigenvalue / 2`
and `stringTension β`. -/
noncomputable def latticeTotalGap (N : ℕ) [Nonempty (Fin N)] (β : ℝ) : ℝ :=
  min ((pathGraph N).largestEigenvalue / 2) (stringTension β)

/-- `stringTension β = -log (tanh β)` is positive for `β > 0`, since `tanh β ∈ (0, 1)`. -/
lemma stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  have hcosh : 0 < cosh β := cosh_pos β
  have hsinh : 0 < sinh β := sinh_pos_iff.mpr hβ
  have htanh : 0 < tanh β := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos hsinh hcosh
  have hlog : log (tanh β) < 0 := log_neg htanh (tanh_lt_one β)
  unfold stringTension
  exact neg_pos.mpr hlog

/-- Positivity of `latticeTotalGap N β` for `2 ≤ N` and `0 < β`. -/
lemma latticeTotalGap_pos {N : ℕ} [Nonempty (Fin N)] (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < latticeTotalGap N β := by
  unfold latticeTotalGap
  rw [lt_min_iff]
  refine ⟨?_, stringTension_pos hβ⟩
  rw [largestEigenvalue_pathGraph]
  have hden : (3 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlt : π / ((N : ℝ) + 1) < π / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hpos : 0 < π / ((N : ℝ) + 1) := div_pos Real.pi_pos (by linarith)
  have hneg : -(π / 2) < π / ((N : ℝ) + 1) := by linarith [Real.pi_pos, hpos]
  have hcos : 0 < cos (π / ((N : ℝ) + 1)) := cos_pos_of_mem_Ioo ⟨hneg, hlt⟩
  linarith

end TauCeti.TightBinding
