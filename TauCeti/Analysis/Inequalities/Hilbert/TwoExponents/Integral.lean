/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Inequalities.Hilbert.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic

/-!
# Hilbert's inequality for integrals with two exponents

For `p, q > 1` with `1 / p + 1 / q ≥ 1` and `λ = 2 - 1 / p - 1 / q ∈ (0, 1]`, there is a finite
constant `K` with
`∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) ^ λ dy dx ≤ K (∫₀^∞ f ^ p) ^ (1 / p) (∫₀^∞ g ^ q) ^ (1 / q)`
for all almost everywhere measurable `f`, `g` on `(0, ∞)` with values in `ℝ≥0∞`. No integrability
is assumed. The exponent `λ` is the one forced by scaling, and the best value of `K` is not
computed.

## Main results

* `TauCeti.hilbert_lintegral_two_exponents`: Hilbert's inequality for integrals with two exponents.

## Proof route

For `1 / p + 1 / q = 1` the exponent is `λ = 1`, and this is Hilbert's inequality
`TauCeti.hilbert_lintegral_le`. For `1 / p + 1 / q > 1`, `|x - y| ≤ x + y` for `x, y > 0`, so the
kernel is at most the Riesz kernel `|x - y| ^ (-λ)` of order `1 - λ = 1 / p + 1 / q - 1` on the
line, and the bound is the bilinear Hardy–Littlewood–Sobolev inequality
`TauCeti.exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le` for `f` and `g` extended by `0`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 340, p. 254.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- **Hilbert's inequality for integrals with two exponents** (Hardy–Littlewood–Pólya,
Theorem 340). For `p, q > 1` with `1 / p + 1 / q ≥ 1` there is a finite constant `K` with
`∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) ^ (2 - 1 / p - 1 / q) dy dx ≤ K ‖f‖_p ‖g‖_q`
for all almost everywhere measurable `f`, `g` on `(0, ∞)` with values in `ℝ≥0∞`. -/
theorem hilbert_lintegral_two_exponents {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 ≤ p⁻¹ + q⁻¹) :
    ∃ K : ℝ≥0, ∀ f g : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      AEMeasurable g (volume.restrict (Ioi 0)) →
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, f x * g y / ENNReal.ofReal (x + y) ^ (2 - p⁻¹ - q⁻¹) ≤
        K * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ * (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  rcases hpq.eq_or_lt with h1 | h1
  · -- Conjugate exponents: the kernel is `1 / (x + y)`.
    refine ⟨(Real.pi / Real.sin (Real.pi / p)).toNNReal, fun f g hf hg ↦ ?_⟩
    have hl : 2 - p⁻¹ - q⁻¹ = 1 := by linarith
    simpa only [hl, ENNReal.rpow_one, ENNReal.ofNNReal_toNNReal] using
      hilbert_lintegral_le (Real.holderConjugate_iff.2 ⟨hp, h1.symm⟩) hf hg
  lift p to ℝ≥0 using by linarith
  lift q to ℝ≥0 using by linarith
  have hp1 : 1 < p := by exact_mod_cast hp
  have hq1 : 1 < q := by exact_mod_cast hq
  have hconj := NNReal.HolderConjugate.conjExponent hp1
  obtain ⟨K, hK⟩ := exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le (volume : Measure ℝ)
    (sub_pos.2 h1) hq1 (q := p.conjExponent) (by
      have h := hconj.coe.inv_add_inv_eq_one
      rw [Module.finrank_self, Nat.cast_one, div_one]
      linarith) hconj
  -- The seminorm of a function extended by `0` from `(0, ∞)`.
  have hnorm {r : ℝ≥0} (hr : 1 < r) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
      eLpNorm ((Ioi 0).indicator f) r volume = (∫⁻ x in Ioi 0, f x ^ (r : ℝ)) ^ (r : ℝ)⁻¹ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (zero_lt_one.trans hr).ne')
        ENNReal.coe_ne_top hf.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.coe_toReal, one_div]
  refine ⟨K, fun f g hf hg ↦ ?_⟩
  rw [← hnorm hp1 hf, ← hnorm hq1 hg]
  refine le_trans ?_ (hK _ _ ((aemeasurable_indicator_iff measurableSet_Ioi).2 hf)
    ((aemeasurable_indicator_iff measurableSet_Ioi).2 hg))
  refine (setLIntegral_mono' measurableSet_Ioi fun x hx ↦
    (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)).trans (setLIntegral_le_lintegral _ _)
  have hl : 0 ≤ 2 - (p : ℝ)⁻¹ - (q : ℝ)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ hp, inv_lt_one_of_one_lt₀ hq]
  have hexp : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ - 1 - Module.finrank ℝ ℝ = -(2 - (p : ℝ)⁻¹ - (q : ℝ)⁻¹) := by
    rw [Module.finrank_self, Nat.cast_one]
    ring
  -- `1 / (x + y) ^ λ ≤ |x - y| ^ (-λ)`, since `|x - y| ≤ x + y`.
  rw [indicator_of_mem hx, indicator_of_mem hy, hexp, div_eq_mul_inv, mul_right_comm,
    ENNReal.rpow_neg, Real.eNorm_eq_ofReal_abs]
  gcongr
  exact abs_le.2 ⟨by linarith [mem_Ioi.1 hx], by linarith [mem_Ioi.1 hy]⟩

end TauCeti
