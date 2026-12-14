/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Order.Field

/-!

# Total lattice gap

Proves positivity of the Z₂ lattice gauge string tension `-log (tanh β)` for `β > 0`
and positivity of the combined lattice gap `min (G N) (min (M d) (stringTension β))`
for `N ≥ 2`, `d ≥ 4`, `β > 0`.

## Main results

* `TauCeti.TightBinding.stringTension`: string tension `-log (tanh β)`.
* `TauCeti.TightBinding.latticeTotalGap`: combined gap `min (G N) (min (M d) (stringTension β))`.
* `TauCeti.TightBinding.stringTension_pos`: positivity for `β > 0`.
* `TauCeti.TightBinding.latticeTotalGap_pos`: positivity for `N ≥ 2`, `d ≥ 4`, `β > 0`.
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real

/-! ## String tension and total gap -/

/-- String tension `-log (tanh β)` of the Z₂ lattice gauge field. -/
noncomputable def stringTension (β : ℝ) : ℝ := -log (tanh β)

/-- Total lattice gap: the minimum of the chain gap, the dimensional gap
`M d` and the string tension. -/
noncomputable def latticeTotalGap (G M : ℕ → ℝ) (N d : ℕ) (β : ℝ) : ℝ :=
  min (G N) (min (M d) (stringTension β))

/-- The string tension is positive for `β > 0`: `tanh β ∈ (0, 1)`. -/
lemma stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  have hcosh : 0 < cosh β := cosh_pos β
  have hsinh : 0 < sinh β := sinh_pos_iff.mpr hβ
  have htanh : 0 < tanh β := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos hsinh hcosh
  have hlog : log (tanh β) < 0 := log_neg htanh (tanh_lt_one β)
  unfold stringTension
  exact neg_pos.mpr hlog

/-- Total lattice gap positivity for `2 ≤ N`, `4 ≤ d`, `0 < β`. -/
lemma latticeTotalGap_pos (G M : ℕ → ℝ) {N d : ℕ} (hN : 2 ≤ N) (hd : 4 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hG : ∀ N : ℕ, 2 ≤ N → 0 < G N)
    (hM : ∀ d : ℕ, 4 ≤ d → 0 < M d) :
    0 < latticeTotalGap G M N d β := by
  unfold latticeTotalGap
  rw [lt_min_iff]
  refine ⟨hG N hN, ?_⟩
  rw [lt_min_iff]
  exact ⟨hM d hd, stringTension_pos hβ⟩

end TauCeti.TightBinding
