/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The lower incomplete Gamma function for a large parameter

For fixed `z`, the lower incomplete Gamma function has the convergent series
`γ(a, z) = z^a e^{−z} ∑ zᵏ / (a)ₖ₊₁` (DLMF 8.11.4,
`Complex.hasSum_lowerIncompleteGamma_ascPochhammer`). This file shows that the same series is an
asymptotic expansion as `a → ∞` in each sector `|ph a| ≤ π − δ`, `δ > 0`, and deduces the leading
behaviour of the regularized function `P(a, z)` (DLMF 8.11.5).

## Main results

All limits are along `cobounded ℂ ⊓ 𝓟 {a | |arg a| ≤ π - δ}` with `0 < δ`, for fixed `z`.

* `Complex.tricomiIncompleteGamma_isEquivalent`: `γ*(a, z) ∼ e^{−z} / Γ(a + 1)`;
* `Complex.lowerIncompleteGamma_sub_sum_isEquivalent`: the remainder of the series DLMF 8.11.4
  after `n` terms is asymptotic to the first omitted term;
* `Complex.isAsymptoticScale_pow_div_ascPochhammer`: the functions `zᵏ / (a)ₖ₊₁` form an
  asymptotic scale as `a → ∞` in `ℂ`;
* `Complex.hasAsymptoticExpansion_lowerIncompleteGamma`:
  `z^{−a} e^z γ(a, z) ∼ ∑ zᵏ / (a)ₖ₊₁` as an asymptotic expansion in that scale;
* `Complex.regularizedGamma_isEquivalent_div_Gamma_add_one`: `P(a, z) ∼ z^a e^{−z} / Γ(a + 1)`,
  the first relation of DLMF 8.11.5;
* `Complex.regularizedGamma_isEquivalent`: the second relation of DLMF 8.11.5, obtained from
  Stirling's formula;
* `TauCeti.regularizedGamma_isEquivalent_atTop`: for real `x ≥ 0` and real `a → +∞`,
  `P(a, x) ∼ (2πa)^{−1/2} e^{a−x} (x/a)^a`.

## Implementation notes

By the recurrence of Tricomi's function in its parameter, the remainder after `n` terms of the
series of `γ*(a, z)` is exactly `zⁿ γ*(a + n, z)`. Every statement about remainders therefore
follows from the leading behaviour of `γ*`.

DLMF writes the second relation of 8.11.5 with the power `(z/a)^a`. For complex `a` the principal
power of the quotient differs from `exp (a (log z − log a))` by a factor `e^{2πika}` with
`k ∈ {−1, 0, 1}`, which does not tend to `1`, so the relation is stated with the difference of
principal logarithms. For positive real `a` and `x` the two agree.

## References

* NIST Digital Library of Mathematical Functions, §8.11(ii), <https://dlmf.nist.gov/8.11.ii>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.2.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Finset
open scoped Real Topology

namespace Complex

/-- If every factor `a + 1 + k` has norm at least `r > 0` and `2 ‖z‖ ≤ r`, then
`Γ(a + 1) e^z γ*(a, z) = ∑ zᵏ / (a + 1)ₖ` is within `2 ‖z‖ / r` of its first term `1`. -/
private theorem norm_Gamma_mul_exp_mul_tricomiIncompleteGamma_sub_one_le {a z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ∀ k : ℕ, r ≤ ‖a + 1 + k‖) (hz : 2 * ‖z‖ ≤ r) :
    ‖Gamma (a + 1) * (cexp z * tricomiIncompleteGamma a z) - 1‖ ≤ 2 * ‖z‖ / r := by
  have ha1 (k : ℕ) : a + 1 ≠ -k := fun hk => by
    have := ha k
    rw [hk, neg_add_cancel, norm_zero] at this
    exact hr.not_ge this
  have hs : HasSum (fun k : ℕ => z ^ k / (ascPochhammer ℂ k).eval (a + 1))
      (Gamma (a + 1) * (cexp z * tricomiIncompleteGamma a z)) := by
    refine (((hasSum_tricomiIncompleteGamma a z).mul_left (cexp z)).mul_left
      (Gamma (a + 1))).congr_fun fun k => ?_
    have hΓ := Gamma_ne_zero ha1
    have hp := TauCeti.ascPochhammer_eval_ne_zero ha1 k
    rw [add_right_comm a (k : ℂ) 1, Gamma_add_natCast_eq_ascPochhammer_eval_mul ha1,
      Complex.exp_neg]
    field_simp
  have hq : ‖z‖ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
  have hterm (k : ℕ) : ‖z ^ k / (ascPochhammer ℂ k).eval (a + 1)‖ ≤ (‖z‖ / r) ^ k := by
    rw [norm_div, norm_pow, div_pow]
    gcongr
    exact TauCeti.pow_le_norm_ascPochhammer_eval hr.le fun k _ => ha k
  have h := dist_le_of_le_geometric_of_tendsto₀ (‖z‖ / r) (‖z‖ / r) (by linarith)
    (f := fun n => ∑ k ∈ range (n + 1), z ^ k / (ascPochhammer ℂ k).eval (a + 1))
    (fun n => by
      rw [dist_comm, dist_eq_norm, sum_range_succ _ (n + 1), add_sub_cancel_left]
      exact (hterm (n + 1)).trans_eq (pow_succ' _ _))
    ((tendsto_add_atTop_iff_nat 1).2 hs.tendsto_sum_nat)
  simp only [zero_add, sum_range_one, pow_zero, ascPochhammer_zero, Polynomial.eval_one,
    div_one, dist_comm (1 : ℂ), dist_eq_norm] at h
  calc _ ≤ ‖z‖ / r / (1 - ‖z‖ / r) := h
    _ ≤ ‖z‖ / r / (1 / 2) := by gcongr; linarith
    _ = 2 * ‖z‖ / r := by ring

/-- In a sector avoiding the negative real axis, `Γ(a + 1) e^z γ*(a, z) → 1` as `a → ∞`. -/
private theorem tendsto_Gamma_mul_exp_mul_tricomiIncompleteGamma (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun a => Gamma (a + 1) * (cexp z * tricomiIncompleteGamma a z))
      (cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}) (𝓝 1) := by
  rcases lt_or_ge π δ with hπ | hπ
  · rw [(setOf_abs_arg_le_pi_sub_eq_empty_iff).2 hπ]
    simp
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hr : Tendsto (fun a : ℂ => Real.sin (δ / 2) * ‖a‖)
      (cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}) atTop :=
    (tendsto_norm_cobounded_atTop.mono_left inf_le_left).const_mul_atTop hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (hr.const_div_atTop (2 * ‖z‖))
  filter_upwards [hr.eventually_gt_atTop 0, hr.eventually_ge_atTop (2 * ‖z‖),
    mem_inf_of_right (mem_principal_self _)] with a h0 hz ha
  refine norm_Gamma_mul_exp_mul_tricomiIncompleteGamma_sub_one_le h0 (fun k => ?_) hz
  have h := sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le ha (1 + k)
  push_cast at h
  rw [← add_assoc a] at h
  refine le_trans ?_ h
  gcongr
  linarith [k.cast_nonneg (α := ℝ)]

/-- **Tricomi's function for a large parameter**: for fixed `z`, `γ*(a, z) ∼ e^{−z} / Γ(a + 1)` as
`a → ∞` in `|ph a| ≤ π − δ`. -/
theorem tricomiIncompleteGamma_isEquivalent (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun a => tricomiIncompleteGamma a z) ~[cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}]
      fun a => cexp (-z) / Gamma (a + 1) := by
  refine ((IsEquivalent.refl (u := fun a => cexp (-z) / Gamma (a + 1))).mul_of_tendsto_one
    (tendsto_Gamma_mul_exp_mul_tricomiIncompleteGamma z hδ)).congr_left ?_
  filter_upwards [eventually_Gamma_add_ne_zero_cobounded_sector 1 hδ] with a ha
  simp only [Pi.mul_apply, Complex.exp_neg]
  field_simp

/-- **The remainder of DLMF 8.11.4**: for fixed `z` and `n`, the remainder after `n` terms of the
series `γ(a, z) = z^a e^{−z} ∑ zᵏ / (a)ₖ₊₁` is asymptotic to the first omitted term
`z^a e^{−z} zⁿ / (a)ₙ₊₁` as `a → ∞` in `|ph a| ≤ π − δ`. For `n = 0` this is
`γ(a, z) ∼ z^a e^{−z} / a`. -/
theorem lowerIncompleteGamma_sub_sum_isEquivalent (z : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun a => lowerIncompleteGamma a z -
        ∑ k ∈ range n, z ^ a * cexp (-z) * (z ^ k / (ascPochhammer ℂ (k + 1)).eval a))
      ~[cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}]
      fun a => z ^ a * cexp (-z) * (z ^ n / (ascPochhammer ℂ (n + 1)).eval a) := by
  -- the remainder is `Γ(a) z^a zⁿ γ*(a + n, z)`, and `a + n` stays in a slightly wider sector
  have hshift := (tricomiIncompleteGamma_isEquivalent z (half_pos hδ)).comp_tendsto
    (tendsto_add_const_cobounded_sector (n : ℂ) (by linarith : π - δ < π - δ / 2))
  have hterm : ∀ᶠ a in cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}, ∀ k : ℕ,
      Gamma a * (Gamma (a + k + 1))⁻¹ = ((ascPochhammer ℂ (k + 1)).eval a)⁻¹ := by
    filter_upwards [eventually_add_mem_slitPlane_cobounded_sector 0 hδ] with a ha k
    have ha' := TauCeti.ne_neg_natCast_of_mem_slitPlane (add_zero a ▸ ha)
    have hΓ := Gamma_ne_zero ha'
    have h := Gamma_add_natCast_eq_ascPochhammer_eval_mul ha' (k + 1)
    rw [Nat.cast_succ, ← add_assoc] at h
    rw [h]
    field_simp
  refine (((IsEquivalent.refl (u := fun a => Gamma a * z ^ a * z ^ n)).mul hshift).congr_left
    ?_).congr_right ?_
  · filter_upwards [hterm] with a ha
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [lowerIncompleteGamma_def, regularizedGamma_def,
      tricomiIncompleteGamma_eq_pow_mul_tricomiIncompleteGamma_add_natCast a z n]
    simp only [div_eq_mul_inv, ← ha, mul_add, mul_sum]
    rw [eq_sub_iff_add_eq]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  · filter_upwards [hterm] with a ha
    simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv, ← ha n]
    ring

/-- For fixed `z`, the functions `zᵏ / (a)ₖ₊₁` of `a` form an asymptotic scale as `a → ∞` in `ℂ`:
the quotient of consecutive functions is `z / (a + k + 1)`. -/
theorem isAsymptoticScale_pow_div_ascPochhammer (z : ℂ) :
    IsAsymptoticScale (cobounded ℂ)
      fun (k : ℕ) a => z ^ k / (ascPochhammer ℂ (k + 1)).eval a := by
  refine .of_isLittleO fun k => ?_
  have h : Tendsto (fun a : ℂ => z / (a + (k + 1 : ℕ))) (cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded ((k + 1 : ℕ) : ℂ))).const_mul z
  refine (((isLittleO_one_iff ℂ).2 h).mul_isBigO (isBigO_refl
    (fun a => z ^ k / (ascPochhammer ℂ (k + 1)).eval a) _)).congr (fun a => ?_) fun a => one_mul _
  rw [ascPochhammer_succ_eval (k + 1), div_mul_div_comm, pow_succ', mul_comm (a + _)]

/-- **DLMF 8.11.4 as an asymptotic expansion**: for fixed `z ≠ 0`,
`z^{−a} e^z γ(a, z) ∼ ∑ zᵏ / (a)ₖ₊₁` as `a → ∞` in `|ph a| ≤ π − δ`, in the asymptotic scale
`zᵏ / (a)ₖ₊₁` of `Complex.isAsymptoticScale_pow_div_ascPochhammer`. -/
theorem hasAsymptoticExpansion_lowerIncompleteGamma {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ})
      (fun (k : ℕ) a => z ^ k / (ascPochhammer ℂ (k + 1)).eval a) (fun _ => (1 : ℂ))
      fun a => z ^ (-a) * cexp z * lowerIncompleteGamma a z := by
  refine .of_isBigO fun n => ?_
  have hcancel (a : ℂ) : z ^ (-a) * cexp z * (z ^ a * cexp (-z)) = 1 := by
    rw [mul_mul_mul_comm, ← cpow_add _ _ hz, ← Complex.exp_add]
    simp
  refine ((isBigO_refl (fun a => z ^ (-a) * cexp z) _).mul
    (lowerIncompleteGamma_sub_sum_isEquivalent z n hδ).isBigO).congr (fun a => ?_) fun a => ?_
  · simp only [mul_sub, mul_sum, ← mul_assoc _ _ (_ / _), hcancel, one_mul, smul_eq_mul, mul_one]
  · rw [← mul_assoc, hcancel, one_mul]

/-- **DLMF 8.11.5**, first relation: for fixed `z`, `P(a, z) ∼ z^a e^{−z} / Γ(a + 1)` as `a → ∞`
in `|ph a| ≤ π − δ`. -/
theorem regularizedGamma_isEquivalent_div_Gamma_add_one (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun a => regularizedGamma a z) ~[cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}]
      fun a => z ^ a * cexp (-z) / Gamma (a + 1) := by
  refine ((IsEquivalent.refl (u := fun a => z ^ a)).mul
    (tricomiIncompleteGamma_isEquivalent z hδ)).congr_left (.of_forall fun a => ?_)
    |>.congr_right (.of_forall fun a => ?_)
  · exact (regularizedGamma_def a z).symm
  · exact (mul_div_assoc _ _ _).symm

/-- **DLMF 8.11.5**, second relation: for fixed `z ≠ 0`,
`P(a, z) ∼ (2πa)^{−1/2} e^{a−z} (z/a)^a` as `a → ∞` in `|ph a| ≤ π − δ`, where `(z/a)^a` stands
for `exp (a (log z − log a))` and `a^{−1/2}` for `exp (−log a / 2)`, with principal logarithms. -/
theorem regularizedGamma_isEquivalent {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (fun a => regularizedGamma a z) ~[cobounded ℂ ⊓ 𝓟 {a : ℂ | |arg a| ≤ π - δ}]
      fun a => cexp (a - z + a * (log z - log a) - log a / 2) / (√(2 * π) : ℂ) := by
  refine (regularizedGamma_isEquivalent_div_Gamma_add_one z hδ).trans
    (((IsEquivalent.refl (u := fun a => z ^ a * cexp (-z))).div
      (isEquivalent_Gamma_add_cobounded_sector 1 hδ)).congr_right (.of_forall fun a => ?_))
  simp only [Pi.div_apply]
  rw [cpow_def_of_ne_zero hz, ← Complex.exp_add, mul_comm (√(2 * π) : ℂ), ← div_div,
    ← Complex.exp_sub]
  congr 2
  ring

end Complex

namespace TauCeti

/-- **DLMF 8.11.5** on the real line: for fixed `x ≥ 0`,
`P(a, x) ∼ (2πa)^{−1/2} e^{a−x} (x/a)^a` as `a → +∞` through real values. -/
theorem regularizedGamma_isEquivalent_atTop {x : ℝ} (hx : 0 ≤ x) :
    (fun a => regularizedGamma a x) ~[atTop]
      fun a => (2 * π * a) ^ (-(1 / 2) : ℝ) * Real.exp (a - x) * (x / a) ^ a := by
  rcases hx.eq_or_lt with rfl | hx
  · -- both sides vanish for `a > 0`
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp [Real.zero_rpow ha.ne']
  have h := (Complex.regularizedGamma_isEquivalent (Complex.ofReal_ne_zero.2 hx.ne')
    Real.pi_pos).comp_tendsto (Complex.tendsto_ofReal_atTop_cobounded_sector le_rfl)
  have hC : (fun a : ℝ => (regularizedGamma a x : ℂ)) ~[atTop]
      fun a => (((2 * π * a) ^ (-(1 / 2) : ℝ) * Real.exp (a - x) * (x / a) ^ a : ℝ) : ℂ) := by
    refine (h.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact Complex.regularizedGamma_ofReal ha hx.le
    · filter_upwards [eventually_gt_atTop 0] with a ha
      have hreal : (2 * π * a) ^ (-(1 / 2) : ℝ) * Real.exp (a - x) * (x / a) ^ a =
          Real.exp (a - x + a * (Real.log x - Real.log a) - Real.log a / 2) / √(2 * π) := by
        rw [Real.mul_rpow Real.two_pi_pos.le ha.le, Real.rpow_neg Real.two_pi_pos.le,
          ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (div_pos hx ha),
          Real.log_div hx.ne' ha.ne', mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
          inv_mul_eq_div]
        congr 2
        ring
      rw [hreal, Function.comp_apply]
      push_cast [Complex.ofReal_log hx.le, Complex.ofReal_log ha.le]
      ring
  -- both sides are real, so the complex equivalence is the real one
  refine IsLittleO.isEquivalent
    (Complex.isLittleO_ofReal_left.1 (Complex.isLittleO_ofReal_right.1 ?_))
  exact hC.isLittleO.congr_left fun a => by simp

/-- At `x = 1`: `P(a, 1) ∼ e^{a−1} a^{−a−1/2} / √(2π)` as `a → +∞`. -/
example : (fun a => regularizedGamma a 1) ~[atTop]
    fun a => Real.exp (a - 1) * a ^ (-a - 1 / 2) / √(2 * π) := by
  refine (regularizedGamma_isEquivalent_atTop zero_le_one).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [Real.mul_rpow Real.two_pi_pos.le ha.le, Real.rpow_neg Real.two_pi_pos.le,
    ← Real.sqrt_eq_rpow, one_div a, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, sub_eq_add_neg (-a),
    Real.rpow_add ha]
  ring

end TauCeti
