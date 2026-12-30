/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Limits and growth of the complex exponential at `Re ζ → ±∞`

As `Re ζ → +∞`, `exp ζ` tends to infinity (Mathlib's `Complex.tendsto_exp_comap_re_atTop`), so
`exp (-ζ)` tends to `0`. In the logarithmic coordinate `z = exp ζ` this is `z⁻¹ → 0` as
`z → ∞`.

In the same coordinate, a bound for a function `f z` by a multiple of `exp (B ‖z‖ ^ c)` near
infinity and of `exp (B ‖z‖ ^ (-c))` near zero becomes a bound for `f (exp ζ)` by a multiple of
`exp (B exp (c |Re ζ|))` at both ends `Re ζ → ±∞`. This is the form of the growth condition in the
Phragmén–Lindelöf principle for horizontal strips.

## Main results

* `Complex.tendsto_exp_neg_comap_re_atTop`: `exp (-ζ) → 0` as `Re ζ → +∞`.
* `TauCeti.exists_isBigO_comp_exp`: growth of `f ∘ exp` for `Re ζ → ±∞` from growth of `f` at
  infinity and at zero.
-/

public section

open Asymptotics Bornology Filter Set
open scoped Topology

namespace Complex

/-- `exp (-ζ)` tends to `0` as `Re ζ → +∞`. -/
theorem tendsto_exp_neg_comap_re_atTop :
    Tendsto (fun ζ ↦ exp (-ζ)) (comap re atTop) (𝓝 0) := by
  simpa only [Function.comp_def, exp_neg] using
    tendsto_inv₀_cobounded.comp tendsto_exp_comap_re_atTop

end Complex

namespace TauCeti

open Complex

/-- **Growth in the logarithmic coordinate.** Let the exponential map `t` into `s`, and let `f` be
bounded on `s` by a multiple of `exp (B * ‖z‖ ^ c)` near infinity and by a multiple of
`exp (B * ‖z‖ ^ (-c))` near zero, for some `c < d`, where `B` and `c` may differ at the two ends.
Then `f ∘ exp` is bounded on `t` by a multiple of `exp (B * exp (c * |re w|))` for large `|re w|`,
for some `c < d`. The estimate for `re w → ∞` is taken from the proof of Mathlib's
`PhragmenLindelof.quadrant_I`. -/
theorem exists_isBigO_comp_exp {E : Type*} [Norm E] {f : ℂ → E} {s t : Set ℂ}
    (hst : MapsTo exp t s) {d : ℝ}
    (htop : ∃ c < d, ∃ B, f =O[cobounded ℂ ⊓ 𝓟 s] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (hzero : ∃ c < d, ∃ B, f =O[𝓝 0 ⊓ 𝓟 s] fun z ↦ Real.exp (B * ‖z‖ ^ (-c))) :
    ∃ c < d, ∃ B, (fun w ↦ f (exp w)) =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 t]
      fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
  obtain ⟨c₁, hc₁, B₁, h₁⟩ := htop
  obtain ⟨c₂, hc₂, B₂, h₂⟩ := hzero
  have hgrowth {B x y : ℝ} (hB : B ≤ max 0 (max B₁ B₂)) (hxy : x ≤ y) :
      Real.exp (B * Real.exp x) ≤ Real.exp (max 0 (max B₁ B₂) * Real.exp y) :=
    Real.exp_le_exp.2
      (mul_le_mul hB (Real.exp_le_exp.2 hxy) (Real.exp_pos _).le (le_max_left _ _))
  refine ⟨max c₁ c₂, max_lt hc₁ hc₂, max 0 (max B₁ B₂), ?_⟩
  rw [← comap_comap, comap_abs_atTop, comap_sup, inf_sup_right]
  refine IsBigO.sup ?_ ?_
  · refine (h₂.comp_tendsto (tendsto_exp_comap_re_atBot.inf hst.tendsto)).trans
      (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (0 : ℝ)))]
      with w (hw : w.re ≤ 0)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp, ← Real.exp_mul]
    refine hgrowth ((le_max_right _ _).trans (le_max_right _ _)) ?_
    rw [abs_of_nonpos hw]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_max_right c₁ c₂)) (neg_nonneg.2 hw)]
  · refine (h₁.comp_tendsto (tendsto_exp_comap_re_atTop.inf hst.tendsto)).trans
      (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop (0 : ℝ)))]
      with w (hw : 0 ≤ w.re)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp, ← Real.exp_mul]
    refine hgrowth ((le_max_left _ _).trans (le_max_right _ _)) ?_
    rw [abs_of_nonneg hw]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_max_left c₁ c₂)) hw]

end TauCeti
