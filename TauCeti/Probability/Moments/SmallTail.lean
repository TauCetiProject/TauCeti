/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Probability.Moments.PaleyZygmund
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Moments from small tail probabilities

If a random variable has comparable moments of two orders, a small probability of exceeding a
level `d` bounds the lower moment by a multiple of `d`. Together with moment comparisons for random
sums, this turns convergence in probability into convergence of moments.

* `MeasureTheory.MemLp.one_sub_sqrt_mul_mul_integral_le_of_measureReal_lt_le`: if a nonnegative
  square-integrable `Y` satisfies `E Y² ≤ C (E Y)²` and `P(Y > t) ≤ η` with `t ≥ 0`, then
  `(1 - √(C η)) E Y ≤ t`. No smallness condition is needed here: the bound is trivial when
  `C η ≥ 1`.
* `MeasureTheory.MemLp.lpNorm_le_div_of_measureReal_lt_le`: if `Z` takes values in a normed group,
  `0 < q`, `‖Z‖_{2q} ≤ K ‖Z‖_q` and `P(‖Z‖ > d) ≤ η` with `d ≥ 0`, then, under the smallness
  condition `K^q √η < 1`, `‖Z‖_q ≤ d / (1 - K^q √η)^{1/q}`.

Both hold for every measure of total mass at most `1`. The second is the first applied to
`Y = ‖Z‖^q`, whose second moment is `‖Z‖_{2q}^{2q} ≤ K^{2q} (E Y)²`. The scalar bound is the
Paley–Zygmund inequality
(`TauCeti.one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt`) at the level `t`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II:
  Probabilistic Methods and Operator Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete 67,
  Springer, 2017, Proposition 6.2.8 and Corollary 6.2.9. In the corollary the condition and the
  bound involve `K^q √η` rather than the printed `K √η`, as here.
-/

public section

open MeasureTheory

namespace MeasureTheory.MemLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The mean from a small tail.** Let `Y` be a nonnegative square-integrable random variable
with `E Y² ≤ C (E Y)²`, and let `t ≥ 0` with `P(Y > t) ≤ η`. Then `(1 - √(C η)) E Y ≤ t`. This
holds for every measure of total mass at most `1`, and it is informative when `C η < 1`. -/
theorem one_sub_sqrt_mul_mul_integral_le_of_measureReal_lt_le {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hY0 : 0 ≤ᵐ[μ] Y) (hμ : μ Set.univ ≤ 1) {C t η : ℝ}
    (hC : ∫ ω, Y ω ^ 2 ∂μ ≤ C * (∫ ω, Y ω ∂μ) ^ 2) (ht : 0 ≤ t)
    (htail : μ.real {ω | t < Y ω} ≤ η) :
    (1 - √(C * η)) * ∫ ω, Y ω ∂μ ≤ t := by
  obtain ⟨m, hm_def⟩ : ∃ m, ∫ ω, Y ω ∂μ = m := ⟨_, rfl⟩
  rw [hm_def] at hC ⊢
  have hm : 0 ≤ m := hm_def ▸ integral_nonneg_of_ae hY0
  rcases le_or_gt m t with hmt | htm
  · nlinarith [Real.sqrt_nonneg (C * η)]
  have hm0 : 0 < m := ht.trans_lt htm
  -- Paley–Zygmund at the level `t = (t / m) * m` gives `(m - t)² ≤ E Y² · P(Y > t)`.
  have hpz := TauCeti.one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt hY0 hY hμ
    (div_nonneg ht hm) ((div_le_one hm0).2 htm.le)
  rw [hm_def, div_mul_cancel₀ t hm0.ne',
    show (1 - t / m) ^ 2 * m ^ 2 = (m - t) ^ 2 by field_simp] at hpz
  have hY2 : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hη : 0 ≤ η := measureReal_nonneg.trans htail
  have hsq : (m - t) ^ 2 ≤ C * η * m ^ 2 := by
    calc (m - t) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂μ) * η := hpz.trans (mul_le_mul_of_nonneg_left htail hY2)
      _ ≤ C * m ^ 2 * η := mul_le_mul_of_nonneg_right hC hη
      _ = C * η * m ^ 2 := by ring
  have habs := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul' _ (sq_nonneg m), Real.sqrt_sq hm] at habs
  linarith [le_abs_self (m - t)]

variable {E : Type*} [NormedAddCommGroup E]

/-- **Moments from a small tail.** Let `0 < q`, and let `Z` be a random variable with values in a
normed group whose moments satisfy `‖Z‖_{2q} ≤ K ‖Z‖_q`, with `‖Z‖_{2q}` finite. If
`P(‖Z‖ > d) ≤ η` for some `d ≥ 0`, and `K^q √η < 1`, then `‖Z‖_q ≤ d / (1 - K^q √η)^{1/q}`.
This holds for every measure of total mass at most `1`; the norms are the real-valued `lpNorm`. -/
theorem lpNorm_le_div_of_measureReal_lt_le {Z : Ω → E} {q K d η : ℝ}
    (hZ : MemLp Z (.ofReal (2 * q)) μ) (hμ : μ Set.univ ≤ 1) (hq : 0 < q) (hd : 0 ≤ d)
    (hKK : lpNorm Z (.ofReal (2 * q)) μ ≤ K * lpNorm Z (.ofReal q) μ)
    (htail : μ.real {ω | d < ‖Z ω‖} ≤ η) (hsmall : K ^ q * √η < 1) :
    lpNorm Z (.ofReal q) μ ≤ d / (1 - K ^ q * √η) ^ (1 / q) := by
  have hpos : 0 < 1 - K ^ q * √η := sub_pos.2 hsmall
  obtain ⟨a, ha_def⟩ : ∃ a, lpNorm Z (.ofReal q) μ = a := ⟨_, rfl⟩
  rw [ha_def] at hKK ⊢
  rcases (ha_def ▸ lpNorm_nonneg : 0 ≤ a).eq_or_lt with rfl | ha
  · positivity
  have hK : 0 ≤ K := (mul_nonneg_iff_of_pos_right ha).1 (lpNorm_nonneg.trans hKK)
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  -- The moments of `Y = ‖Z‖ ^ q`: `E Y = ‖Z‖_q ^ q` and `E Y² = ‖Z‖_{2q} ^ (2q)`.
  have hY : MemLp (fun ω ↦ ‖Z ω‖ ^ q) 2 μ := by
    have h := hZ.norm_rpow_div (Or.inr hq0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_div_of_pos hq,
      mul_div_cancel_right₀ _ hq.ne', ENNReal.ofReal_ofNat] at h
  have hmean : ∫ ω, ‖Z ω‖ ^ q ∂μ = a ^ q := by
    rw [← ha_def, lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top
      hZ.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      Real.rpow_inv_rpow (integral_nonneg fun ω ↦ by positivity) hq.ne']
  have hsecond : ∫ ω, (‖Z ω‖ ^ q) ^ 2 ∂μ = lpNorm Z (.ofReal (2 * q)) μ ^ (2 * q) := by
    have h2q : 0 < 2 * q := by positivity
    simp_rw [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat, mul_comm q 2]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using h2q) ENNReal.ofReal_ne_top
      hZ.aestronglyMeasurable, ENNReal.toReal_ofReal h2q.le,
      Real.rpow_inv_rpow (integral_nonneg fun ω ↦ by positivity) h2q.ne']
  have hC : ∫ ω, (‖Z ω‖ ^ q) ^ 2 ∂μ ≤ (K ^ q) ^ 2 * (∫ ω, ‖Z ω‖ ^ q ∂μ) ^ 2 := by
    rw [hsecond, hmean, ← mul_pow, ← Real.mul_rpow hK ha.le, ← Real.rpow_mul_natCast
      (mul_nonneg hK ha.le), Nat.cast_ofNat, mul_comm q 2]
    exact Real.rpow_le_rpow lpNorm_nonneg hKK (by positivity)
  have htail' : μ.real {ω | d ^ q < ‖Z ω‖ ^ q} ≤ η := by
    simpa only [Real.rpow_lt_rpow_iff hd (norm_nonneg _) hq] using htail
  have key := hY.one_sub_sqrt_mul_mul_integral_le_of_measureReal_lt_le
    (.of_forall fun ω ↦ by positivity) hμ hC (by positivity) htail'
  rw [hmean, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hK q)] at key
  -- Taking `q`-th roots in `(1 - K ^ q √η) a ^ q ≤ d ^ q`.
  rw [le_div_iff₀ (by positivity), one_div]
  calc a * (1 - K ^ q * √η) ^ q⁻¹ = ((1 - K ^ q * √η) * a ^ q) ^ q⁻¹ := by
        rw [Real.mul_rpow hpos.le (by positivity), Real.rpow_rpow_inv ha.le hq.ne', mul_comm]
    _ ≤ (d ^ q) ^ q⁻¹ := Real.rpow_le_rpow (by positivity) key (by positivity)
    _ = d := Real.rpow_rpow_inv hd hq.ne'

end MeasureTheory.MemLp
