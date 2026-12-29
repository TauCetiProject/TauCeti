/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.ODE.Hill.Discriminant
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
  `‖Δ(−t)‖ ≥ e^{π√t}/2` once `√t ≥ max 1 (2C)`.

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

/-- **The discriminant of Hill's equation has order exactly `½`** (DLMF §28.29(iii)): for
continuous `Q : ℝ → ℝ`, `Δ` has order at most `A` exactly when `1/2 ≤ A`. -/
@[simp]
theorem orderLE_hillDiscriminant_iff (hQ : Continuous Q) {A : ℝ} :
    OrderLE (hillDiscriminant Q) A ↔ 1 / 2 ≤ A := by
  refine ⟨fun h ↦ ?_, fun hA ↦ orderLE_def.2 fun A' hA' ↦
    (isBigO_hillDiscriminant_exp hQ).trans (isBigO_exp_mul_norm_rpow π (hA.trans_lt hA'))⟩
  refine h.le_of_isBigO_exp_norm_rpow (by norm_num) (z := Complex.ofReal)
    (RCLike.tendsto_ofReal_atBot_cobounded ℂ) (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_le_atBot 0, eventually_exp_div_two_le_hillDiscriminant_re hQ]
    with lam hlam hle
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos hlam, ← Real.sqrt_eq_rpow]
  have hπ : √(-lam) ≤ π * √(-lam) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.two_le_pi])
  linarith [Real.exp_le_exp.mpr hπ, hle.trans (Complex.re_le_norm _)]

end TauCeti
