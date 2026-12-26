/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Divergence of the Weyl integral

The Weyl integral `I^α_- f(x) = Γ(α)⁻¹ ∫_0^∞ t^(α - 1) f(x + t) dt`
(`TauCeti.weylIntegral`) converges absolutely for almost every `x > a` when the weighted tail
`∫_a^∞ ‖f(y)‖ y^(Re α - 1) dy` is finite (`TauCeti.ae_integrableOn_weylIntegrand`). This file
proves the converse direction: when that weighted tail is infinite, the defining integral diverges
at every point. For complex `α` the modulus of the kernel `t^(α - 1)` is `t^(Re α - 1)` for
`t > 0`, so the statement below, for a real exponent, applies with `α` replaced by `Re α`.

## Main results

* `TauCeti.lintegral_weylIntegrand_eq_top`: for every real `α`, `a > 0` and `f ≥ 0` with
  `∫_a^b f(y) dy < ∞` for every `b` and `∫_a^∞ f(y) y^(α - 1) dy = ∞`, the lower integral
  `∫_0^∞ t^(α - 1) f(x + t) dt` is `∞` at every real `x`.

## References

* B. Rubin, *Introduction to Radon transforms: with elements of fractional calculus and harmonic
  analysis*, Cambridge University Press, 2015, §2.2, Lemma 2.12, p. 41 (second statement, there
  for `x ≥ a`).
* Adapted from B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/FractionalIntegral/WeylConvergence.lean` (`lintegral_weylIntegrand_eq_top`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Divergence of the Weyl integral.** Let `α` be real, `a > 0`, and let `f ≥ 0` be locally
integrable on `[a, ∞)`, in the sense that `∫_a^b f(y) dy < ∞` for every `b`. If
`∫_a^∞ f(y) y^(α - 1) dy = ∞`, then `∫_0^∞ t^(α - 1) f(x + t) dt = ∞` for every real `x`. -/
theorem lintegral_weylIntegrand_eq_top {α a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hloc : ∀ b, ∫⁻ y in Ioc a b, f y < ∞)
    (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ∞) (x : ℝ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) = ∞ := by
  set c := max a (2 * |x|)
  -- the weight `y^(α - 1)` is bounded on `[a, c]`, so the divergence sits in `(c, ∞)`
  have hhead : ∫⁻ y in Ioc a c, ENNReal.ofReal (y ^ (α - 1)) * f y < ∞ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ha.trans_le hy.1).ne' :
        ContinuousOn (fun y : ℝ ↦ y ^ (α - 1)) (Icc a c))
    calc ∫⁻ y in Ioc a c, ENNReal.ofReal (y ^ (α - 1)) * f y
        ≤ ∫⁻ y in Ioc a c, ENNReal.ofReal M * f y :=
          setLIntegral_mono' measurableSet_Ioc fun y hy ↦ by
            gcongr
            exact (Real.le_norm_self _).trans (hM y (Ioc_subset_Icc_self hy))
      _ = ENNReal.ofReal M * ∫⁻ y in Ioc a c, f y := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc c)
  have htail : ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (α - 1)) * f y = ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a _),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same] at hdiv
    exact (ENNReal.add_eq_top.1 hdiv).resolve_left hhead.ne
  -- for `y > c` we have `y / 2 ≤ y - x ≤ 2 y`, so `(y - x)^(α - 1) ≥ 2^(-|α - 1|) y^(α - 1)`
  have hcmp : ∀ y ∈ Ioi c, 2 ^ (-|α - 1|) * y ^ (α - 1) ≤ (y - x) ^ (α - 1) := by
    intro y hy
    have hxy : 2 * |x| < y := (le_max_right _ _).trans_lt hy
    have hy0 : 0 < y := (mul_nonneg zero_le_two (abs_nonneg x)).trans_lt hxy
    have h1 : y ≤ 2 * (y - x) := by linarith [le_abs_self x]
    have h2 : y - x ≤ 2 * y := by linarith [neg_le_abs x]
    rcases le_total 0 (α - 1) with hp | hp
    · rw [abs_of_nonneg hp, Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
        ← Real.mul_rpow (by positivity) hy0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp
    · rw [abs_of_nonpos hp, neg_neg, ← Real.mul_rpow zero_le_two hy0.le]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 hp
  -- translate `t ↦ x + t` to an integral over `(x, ∞)`
  have hshift : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) =
      ∫⁻ y in Ioi x, ENNReal.ofReal ((y - x) ^ (α - 1)) * f y := by
    have h := (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft x) (fun y ↦ ENNReal.ofReal ((y - x) ^ (α - 1)) * f y) (Ioi x)
    simpa only [preimage_const_add_Ioi, sub_self, add_sub_cancel_left] using h
  have hxc : x ≤ c := by linarith [le_abs_self x, abs_nonneg x, (le_max_right _ _ : 2 * |x| ≤ c)]
  rw [hshift]
  refine top_unique (le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hxc)))
  rw [← ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 2 ^ (-|α - 1|))).ne',
    ← htail, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact hcmp y hy

end TauCeti
