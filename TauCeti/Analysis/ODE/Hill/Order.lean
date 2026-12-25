/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.ODE.Hill.Discriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The discriminant of Hill's equation has order `½`

For continuous `Q : ℝ → ℝ`, the discriminant `Δ(λ) = w_I(π, λ) + w_II′(π, λ)` of Hill's equation
`w′′ + (λ + Q(x)) w = 0` is an entire function of **order exactly `½`**
(`TauCeti.orderLE_hillDiscriminant_iff`): `TauCeti.OrderLE Δ A` holds exactly when `1/2 ≤ A`.
Equivalently, for every `ε > 0`, `Δ(λ) = O(exp |λ|^{1/2 + ε})` as `|λ| → ∞`, and `Δ(λ)` is not
`O(exp |λ|^{1/2 − ε})`.

Both bounds come from the growth bound `‖Δ(λ) − 2 cos π√λ‖ ≤ C e^{π|Im √λ|}/|√λ|` for `|λ| ≥ 1`
(`TauCeti.norm_hillDiscriminant_sub_two_mul_cos_le`):
* above, `‖Δ(λ)‖ ≤ (2 + C) e^{π |λ|^{1/2}}` for `|λ| ≥ 1`, and `e^{π |λ|^{1/2}}` is
  `O(exp |λ|^{A'})` for every `A' > 1/2` (`TauCeti.isBigO_exp_mul_norm_rpow`);
* below, on the negative axis `λ = −t`, `2 cos(π√λ) = 2 cosh(π√t) ≥ e^{π√t}`, so
  `‖Δ(−t)‖ ≥ e^{π√t}/2` once `√t ≥ 2C`.

The statement and the shape of the proof follow B. Braams, `lean-DLMF`,
`DLMF/Mathieu/Hill/Floquet/EigenvalueData.lean` (`hillDiscriminant_order_half`),
<https://github.com/bjbraams/lean-DLMF>; there the lower bound comes from a Sturm comparison on
the negative axis, here from the growth bound.

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Mathematics and its
  Applications (Soviet Series) 59, Kluwer, 1991, Lemma 1.2.2, p. 6, and §1.4, pp. 18–21.
* NIST Digital Library of Mathematical Functions, §28.29(iii) and 28.29.15,
  <https://dlmf.nist.gov/28.29>.
-/

public section

open Asymptotics Bornology Filter Set
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ}

/-- **Upper bound**: `Δ(λ) = O(e^{π |λ|^{1/2}})` as `|λ| → ∞`, since
`‖Δ(λ)‖ ≤ (2 + C) e^{π |λ|^{1/2}}` for `|λ| ≥ 1`. -/
private lemma isBigO_hillDiscriminant_exp (hQ : Continuous Q) :
    hillDiscriminant Q =O[cobounded ℂ] fun lam ↦ Real.exp (π * ‖lam‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  refine IsBigO.of_bound (2 + C) ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with lam hlam
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.sqrt_eq_rpow]
  set s := Complex.sqrt lam
  have hs1 : 1 ≤ ‖s‖ := by rw [Complex.norm_sqrt]; exact Real.one_le_sqrt.2 hlam
  have him : π * |s.im| ≤ π * √‖lam‖ := by
    rw [← Complex.norm_sqrt]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm s) Real.pi_pos.le
  have hcos : ‖2 * Complex.cos (π * s)‖ ≤ 2 * Real.exp (π * |s.im|) := by
    rw [norm_mul, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_cos_le_exp_abs_im _).trans_eq ?_) zero_le_two
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]
  have hdiv : C * Real.exp (π * |s.im|) / ‖s‖ ≤ C * Real.exp (π * |s.im|) :=
    div_le_self (by positivity) hs1
  calc ‖hillDiscriminant Q lam‖
      ≤ ‖2 * Complex.cos (π * s)‖ + ‖hillDiscriminant Q lam - 2 * Complex.cos (π * s)‖ := by
        simpa using norm_add_le (2 * Complex.cos (π * s))
          (hillDiscriminant Q lam - 2 * Complex.cos (π * s))
    _ ≤ (2 + C) * Real.exp (π * |s.im|) := by linarith [hC lam hlam]
    _ ≤ (2 + C) * Real.exp (π * √‖lam‖) := by gcongr

/-- **Lower bound on the negative axis**: `‖Δ(−t)‖ ≥ e^{π√t}/2` for all large `t`. -/
private lemma eventually_exp_le_norm_hillDiscriminant_neg (hQ : Continuous Q) :
    ∀ᶠ t : ℝ in atTop, Real.exp (π * √t) / 2 ≤ ‖hillDiscriminant Q (-(t : ℂ))‖ := by
  obtain ⟨C, -, hC⟩ := norm_hillDiscriminant_sub_two_mul_cos_le hQ
  filter_upwards [eventually_ge_atTop (max 1 ((2 * C) ^ 2))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hsq : 2 * C ≤ √t := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ht)
  have hs0 : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have hnorm : ‖(-(t : ℂ))‖ = t := by simp [abs_of_pos (by linarith : (0 : ℝ) < t)]
  have h := hC (-(t : ℂ)) (by rw [hnorm]; exact ht1)
  have him : (Complex.I * (√t : ℂ)).im = √t := by simp
  have hn : ‖Complex.I * (√t : ℂ)‖ = √t := by simp [abs_of_pos hs0]
  rw [Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.2 (by linarith)),
    Complex.sqrt_ofReal_of_nonneg (by linarith), him, hn, abs_of_pos hs0,
    show (π : ℂ) * (Complex.I * (√t : ℝ)) = ((π * √t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cos_mul_I] at h
  -- `2 cosh(π√t) ≥ e^{π√t}`
  have hcosh : Real.exp (π * √t) ≤ ‖2 * Complex.cosh ((π * √t : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.cosh_eq]
    linarith [Real.exp_pos (-(π * √t))]
  have hdiv : C * Real.exp (π * √t) / √t ≤ Real.exp (π * √t) / 2 := by
    rw [div_le_div_iff₀ hs0 two_pos]
    nlinarith [Real.exp_pos (π * √t)]
  have htri := norm_sub_norm_le (2 * Complex.cosh ((π * √t : ℝ) : ℂ))
    (2 * Complex.cosh ((π * √t : ℝ) : ℂ) - hillDiscriminant Q (-(t : ℂ)))
  rw [sub_sub_cancel, norm_sub_rev] at htri
  linarith

/-- **Lower bound for the order**: `Δ(λ)` is not `O(exp |λ|^{1/2 − ε})` for `ε > 0`, since
`‖Δ(−t)‖ ≥ e^{π√t}/2` for large `t`. -/
private lemma not_isBigO_hillDiscriminant (hQ : Continuous Q) {ε : ℝ} (hε : 0 < ε) :
    ¬ (hillDiscriminant Q =O[cobounded ℂ] fun lam ↦ Real.exp (‖lam‖ ^ ((1 : ℝ) / 2 - ε))) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have htend : Tendsto (fun t : ℝ ↦ -(t : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [abs_of_nonneg ht]
  obtain ⟨t, hCt, hlow, ht1, htε, hta⟩ := ((htend.eventually hC).and
    ((eventually_exp_le_norm_hillDiscriminant_neg hQ).and ((eventually_ge_atTop 1).and
      (((tendsto_rpow_neg_atTop hε).eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < π / 2))).and ((Real.tendsto_sqrt_atTop.const_mul_atTop
          (by positivity : (0 : ℝ) < π / 2)).eventually_gt_atTop
            (Real.log (2 * max C 1))))))).exists
  have ht0 : 0 < t := by linarith
  rw [show ‖-(t : ℂ)‖ = t by simp [abs_of_pos ht0], Real.norm_of_nonneg (Real.exp_pos _).le]
    at hCt
  set a := π / 2 * √t
  -- `t^{1/2 − ε} ≤ a`, so `e^{2a}/2 ≤ ‖Δ(−t)‖ ≤ C e^a`
  have hexp : t ^ ((1 : ℝ) / 2 - ε) ≤ a := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, ← Real.sqrt_eq_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_right htε.le (Real.sqrt_nonneg _)
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hCt) (Real.exp_pos _)
  have k1 : Real.exp a * Real.exp a / 2 ≤ C * Real.exp a := by
    rw [← Real.exp_add, show a + a = π * √t by ring]
    exact hlow.trans (hCt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC0))
  have k2 : Real.exp a ≤ 2 * max C 1 := by
    have := Real.exp_pos a
    nlinarith [le_max_left C 1]
  have k3 := Real.exp_lt_exp.2 hta
  rw [Real.exp_log (by positivity)] at k3
  linarith

/-- **The discriminant of Hill's equation has order exactly `½`** (DLMF §28.29(iii)): for
continuous `Q : ℝ → ℝ`, `Δ` has order at most `A` exactly when `1/2 ≤ A`. -/
theorem orderLE_hillDiscriminant_iff (hQ : Continuous Q) {A : ℝ} :
    OrderLE (hillDiscriminant Q) A ↔ 1 / 2 ≤ A := by
  refine ⟨fun h ↦ ?_, fun hA ↦ orderLE_def.2 fun A' hA' ↦
    (isBigO_hillDiscriminant_exp hQ).trans (isBigO_exp_mul_norm_rpow π (hA.trans_lt hA'))⟩
  by_contra! hA
  exact not_isBigO_hillDiscriminant hQ (ε := (1 / 2 - A) / 2) (by linarith)
    (h.isBigO (by linarith))

end TauCeti
