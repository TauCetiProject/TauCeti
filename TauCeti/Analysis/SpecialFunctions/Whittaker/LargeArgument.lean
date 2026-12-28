/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LargeArgument

/-!
# Whittaker's function `W` for large argument

For all complex `κ` and `μ`, Whittaker's function has the expansion (DLMF 13.19.3)

`W_{κ,μ}(z) ∼ e^{−z/2} z^κ ∑ (½ + μ − κ)_s (½ − μ − κ)_s / s! (−z)^{−s}` as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`,

for every `δ > 0`, and in particular `W_{κ,μ}(z) ∼ e^{−z/2} z^κ` (DLMF 13.14.21). It is the
expansion of Tricomi's function `U(½ + μ − κ, 1 + 2μ, z)` times `e^{−z/2} z^{½+μ}`. The sector is
wider than the principal sheet, so the expansion is stated for `Complex.whittakerWLog` in the
logarithmic coordinate `w` of `z = e^w`, and for the principal branch as `z → ∞` without
restriction. The coefficients are symmetric in `μ`, as is `W_{κ,μ}`.

## Main results

* `Complex.hasAsymptoticExpansion_whittakerWLog`: DLMF 13.19.3 in `|ph z| ≤ 3π/2 − δ`;
* `Complex.hasAsymptoticExpansion_whittakerW`: the expansion of the principal branch;
* `Complex.tendsto_exp_mul_exp_mul_whittakerWLog`,
  `Complex.tendsto_exp_mul_cpow_mul_whittakerW_cobounded`: the leading term, DLMF 13.14.21.

## References

* NIST Digital Library of Mathematical Functions, 13.14.21 and 13.19.3,
  <https://dlmf.nist.gov/13>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.3, pp. 342–343.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Polynomial Set
open scoped Nat Real Topology

namespace Complex

/-- **The large-argument expansion of Whittaker's `W`** (DLMF 13.19.3): for all complex `κ`, `μ`
and every `δ > 0`,
`W_{κ,μ}(z) ∼ e^{−z/2} z^κ ∑ (½ + μ − κ)_s (½ − μ − κ)_s / s! (−z)^{−s}` as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`, on the logarithmic plane `z = e^w`. -/
theorem hasAsymptoticExpansion_whittakerWLog (κ μ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (fun s w => cexp (-cexp w / 2) * cexp ((κ - s) * w))
      (fun s => (ascPochhammer ℂ s).eval (1 / 2 + μ - κ) *
        (ascPochhammer ℂ s).eval (1 / 2 - μ - κ) / s ! * (-1) ^ s)
      (whittakerWLog κ μ) := by
  refine ((((hasAsymptoticExpansion_kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) hδ).smul_left
    fun w => cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w)).congr_scale fun s =>
      .of_forall fun w => ?_).congr_coeff fun s => ?_).congr' (.of_forall fun w => ?_)
  · dsimp only
    rw [mul_assoc, ← exp_add]
    ring_nf
  · rw [show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  · simp only [smul_eq_mul, whittakerWLog_def]

/-- **The large-argument expansion of the principal branch of Whittaker's `W`** (DLMF 13.19.3):
`W_{κ,μ}(z) ∼ e^{−z/2} ∑ (½ + μ − κ)_s (½ − μ − κ)_s / s! (−1)^s z^{κ−s}` as `z → ∞`, with
principal powers. The expansion is uniform in `ph z`, up to and on the cut. -/
theorem hasAsymptoticExpansion_whittakerW (κ μ : ℂ) :
    HasAsymptoticExpansion (cobounded ℂ) (fun s z => cexp (-z / 2) * z ^ (κ - s))
      (fun s => (ascPochhammer ℂ s).eval (1 / 2 + μ - κ) *
        (ascPochhammer ℂ s).eval (1 / 2 - μ - κ) / s ! * (-1) ^ s)
      (whittakerW κ μ) := by
  refine ((((hasAsymptoticExpansion_kummerU (1 / 2 + μ - κ) (1 + 2 * μ)).smul_left
    fun z => cexp (-z / 2) * z ^ (1 / 2 + μ)).congr_scale fun s => ?_).congr_coeff
      fun s => ?_).congr' (.of_forall fun z => ?_)
  · filter_upwards [eventually_ne_cobounded 0] with z hz
    rw [mul_assoc, ← cpow_add _ _ hz]
    ring_nf
  · rw [show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  · simp only [smul_eq_mul, whittakerW_def]

/-- **The leading behaviour of Whittaker's `W` at infinity** (DLMF 13.14.21):
`e^{z/2} z^{−κ} W_{κ,μ}(z) → 1` as `z → ∞` in `|ph z| ≤ 3π/2 − δ`, on the logarithmic plane
`z = e^w`. -/
theorem tendsto_exp_mul_exp_mul_whittakerWLog (κ μ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun w => cexp (cexp w / 2) * cexp (-(κ * w)) * whittakerWLog κ μ w)
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}) (𝓝 1) := by
  refine (tendsto_exp_mul_kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) hδ).congr fun w => ?_
  rw [whittakerWLog_def, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  ring_nf

/-- **The leading behaviour of the principal branch of Whittaker's `W`** (DLMF 13.14.21):
`e^{z/2} z^{−κ} W_{κ,μ}(z) → 1` as `z → ∞`. -/
theorem tendsto_exp_mul_cpow_mul_whittakerW_cobounded (κ μ : ℂ) :
    Tendsto (fun z => cexp (z / 2) * z ^ (-κ) * whittakerW κ μ z) (cobounded ℂ) (𝓝 1) := by
  refine (tendsto_cpow_mul_kummerU_cobounded (1 / 2 + μ - κ) (1 + 2 * μ)).congr' ?_
  filter_upwards [eventually_ne_cobounded 0] with z hz
  have h₁ : cexp (z / 2) * cexp (-z / 2) = 1 := by
    rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
  have h₂ : z ^ (-κ) * z ^ (1 / 2 + μ) = z ^ (1 / 2 + μ - κ) := by
    rw [← cpow_add _ _ hz]
    ring_nf
  rw [whittakerW_def, ← h₂]
  linear_combination -(z ^ (-κ) * z ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z) * h₁

end Complex
