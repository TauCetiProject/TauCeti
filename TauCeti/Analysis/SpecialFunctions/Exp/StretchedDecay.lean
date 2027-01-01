/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Stretched exponential decay implies rapid power decay

For positive `c` and `α`, the stretched exponential `exp (-c * t ^ α)` decays faster
than every real power of `t` at infinity; for instance `exp (-(a √t)) ≤ 1 / t` eventually when
`a > 0` (`TauCeti.eventually_exp_neg_mul_sqrt_le`). Consequently an error bounded by this
exponential satisfies the power-decay hypotheses in `WeakFEPair` and hence in the
Mellin-transform construction of completed zeta and L-functions.

The estimate is obtained from Mathlib's `isLittleO_exp_neg_mul_rpow_atTop` by the
substitution `u = t ^ α`. No regularity of the dominated function is needed, and its
values may lie in any type carrying a norm. In particular a power times a stretched exponential
is summable over the natural numbers, extending Mathlib's `Real.summable_pow_mul_exp_neg_nat_mul`
from the exponent `α = 1` to every `α > 0`.

In addition, for any function continuous on a ray `[a, ∞)` with `0 < a ∨ 0 ≤ α`, an eventual
big-O or pointwise bound by `exp (-p * u ^ α)` at infinity upgrades to a uniform bound
`C * exp (-p * u ^ α)` on all of `[a, ∞)`, with `C ≥ 0`. Dividing the argument by a positive
real `N` preserves stretched-exponential asymptotic bounds `f =O[atTop] fun u ↦ exp (-c * u ^ α)`,
rescaling the coefficient from `c` to `c / N ^ α`.

On the complex side, for `c ≥ 0` and `|α| ≤ 1` the principal power satisfies
`c cos (α π) ‖z‖ ^ α ≤ Re (c z ^ α)` on the whole plane, which gives the pointwise bound
`TauCeti.norm_cexp_neg_mul_cpow_le`. In any closed sector `|α * arg z| ≤ θ` with `θ < π / 2`,
`exp (-c z ^ α)` is little-o of every real power of `‖z‖` for any `α > 0`:
`TauCeti.isLittleO_cexp_neg_mul_cpow_sector`. The same holds after multiplication by a complex
power of `z`: `TauCeti.isLittleO_cpow_mul_cexp_neg_mul_cpow_sector`. Specializing to `θ = α π` for
`0 < α < 1/2` yields decay along `cobounded ℂ`:
`TauCeti.isLittleO_cexp_neg_mul_cpow_cobounded`. At `α = 1/2`
this whole-plane decay fails along `cobounded ℂ`, because `exp (-c z ^ (1/2))` has norm one on the
negative real axis. The function `exp (-c z ^ α)` is holomorphic on the slit plane:
`TauCeti.differentiableAt_cexp_neg_mul_cpow`. These estimates generalize the
fourth-root case of the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`.
-/

public section

open Asymptotics Filter Real Set

namespace TauCeti

/-- A stretched exponential with positive rate and exponent is little-o of every real
power at infinity. The power `r` may be negative. -/
theorem isLittleO_exp_neg_mul_rpow_rpow_atTop {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (r : ℝ) :
    (fun t : ℝ ↦ Real.exp (-c * t ^ α)) =o[atTop] fun t ↦ t ^ r := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (r / α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  refine h.congr' .rfl ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, ← Real.rpow_mul ht, mul_div_cancel₀ r hα.ne']

/-- The stretched exponential `exp (-(a √r))` with `a > 0` is eventually at most `1 / r`. -/
theorem eventually_exp_neg_mul_sqrt_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in atTop, exp (-(a * √r)) ≤ 1 / r := by
  filter_upwards [(isLittleO_exp_neg_mul_rpow_rpow_atTop ha one_half_pos (-1)).bound one_pos,
    eventually_gt_atTop 0] with r h hr
  rw [Real.rpow_neg_one, one_mul, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (inv_pos.2 hr).le, ← Real.sqrt_eq_rpow, neg_mul] at h
  rwa [one_div]

/-- Exponential decay supplies the rapid power bounds required by the Mellin principle:
`f = O(exp (-c t^α))` implies `f = O(t^r)` for every real `r`, when `c, α > 0`. -/
theorem isBigO_rpow_of_isBigO_exp_neg {E : Type*} [Norm E] {f : ℝ → E} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hf : f =O[atTop] fun t ↦ Real.exp (-c * t ^ α)) (r : ℝ) :
    f =O[atTop] fun t ↦ t ^ r :=
  (hf.trans_isLittleO (isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα r)).isBigO

/-- A power times a stretched exponential with positive rate `c` and exponent `α` is summable over
the natural numbers: `∑ n ^ k exp (-c n ^ α) < ∞`. -/
theorem summable_pow_mul_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * exp (-c * (n : ℝ) ^ α) := by
  -- `exp (-c n ^ α) = O(n ^ (-(k + 2)))`, so the terms are `O(n ^ (-2))`.
  have h := (isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (-(k + 2))).isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    (((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ k) atTop).mul h).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.2 hn)]
  ring_nf

/-- Dividing the argument by a positive real `N` preserves stretched-exponential asymptotic bounds,
rescaling the coefficient `c` to `c / N ^ α`. -/
theorem isBigO_comp_div_exp_neg_mul_rpow {E : Type*} [Norm E] {f : ℝ → E} {N c α : ℝ}
    (hN : 0 < N) (hf : f =O[atTop] fun u ↦ exp (-c * u ^ α)) :
    (fun u ↦ f (u / N)) =O[atTop] fun u ↦ exp (-(c / N ^ α) * u ^ α) := by
  refine (hf.comp_tendsto (tendsto_id.atTop_div_const hN)).congr' .rfl ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_apply, id_eq]
  congr 1
  rw [div_rpow hu hN.le]
  ring

/-- A function continuous on `[a, ∞)` with `0 < a ∨ 0 ≤ α` and an eventual bound
`O(exp (-p u ^ α))` satisfies `‖f u‖ ≤ C exp (-p u ^ α)` for every `u ≥ a`, with `C ≥ 0`.
The condition `0 < a ∨ 0 ≤ α` ensures continuity of `u ↦ u ^ α` on `[a, ∞)`. -/
theorem exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_isBigO {F : Type*} [SeminormedAddGroup F]
    {f : ℝ → F} {a p α : ℝ} (ha : 0 < a ∨ 0 ≤ α) (hf : ContinuousOn f (Ici a))
    (h : f =O[atTop] fun u ↦ exp (-p * u ^ α)) :
    ∃ C ≥ 0, ∀ u ∈ Ici a, ‖f u‖ ≤ C * exp (-p * u ^ α) := by
  have hg : ContinuousOn (fun u : ℝ ↦ exp (-p * u ^ α)) (Ici a) :=
    continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      continuousOn_id.rpow_const fun u hu ↦ ha.imp (fun ha0 ↦ (ha0.trans_le hu).ne') id
  obtain ⟨C, hC⟩ := isBigO_principal.mp (h.isBigO_principal_Ici_of_continuousOn hf
    hg fun u _ ↦ norm_ne_zero_iff.mpr (exp_pos _).ne')
  refine ⟨max C 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have hCu := hC u hu
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hCu
  exact hCu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

/-- Promotes an eventual pointwise stretched-exponential bound at `∞` on a function continuous on
`[a, ∞)` (with `0 < a ∨ 0 ≤ α`) to a uniform bound on all of `[a, ∞)`. -/
theorem exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_eventually {F : Type*} [SeminormedAddGroup F]
    {f : ℝ → F} {a C₀ p α : ℝ} (ha : 0 < a ∨ 0 ≤ α) (hf : ContinuousOn f (Ici a))
    (h : ∀ᶠ u in atTop, ‖f u‖ ≤ C₀ * exp (-p * u ^ α)) :
    ∃ C ≥ 0, ∀ u ∈ Ici a, ‖f u‖ ≤ C * exp (-p * u ^ α) := by
  refine exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_isBigO ha hf (IsBigO.of_bound C₀ ?_)
  filter_upwards [h] with u hu
  rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)]

section Cpow

open Complex Bornology

/-- For `c ≥ 0` and `|α| ≤ 1`, the principal power gives the pointwise bound
`‖exp (-c z ^ α)‖ ≤ exp (-(c cos (α π)) ‖z‖ ^ α)` on the whole plane. -/
theorem norm_cexp_neg_mul_cpow_le {c α : ℝ} (hc : 0 ≤ c) (hα : |α| ≤ 1) (z : ℂ) :
    ‖cexp (-(c * z ^ (α : ℂ)))‖ ≤ Real.exp (-(c * Real.cos (α * π)) * ‖z‖ ^ α) := by
  simp only [Complex.norm_exp, neg_re, re_ofReal_mul]
  have h := mul_le_mul_of_nonneg_left (cos_mul_norm_rpow_le_re_cpow (z := z) hα) hc
  refine Real.exp_le_exp.2 ?_
  rw [neg_mul, mul_assoc]
  exact neg_le_neg h

/-- For `c > 0`, `α > 0`, and `θ < π / 2`, the function `exp (-c z ^ α)` is little-o of every
real power of `‖z‖` along `cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}`. -/
theorem isLittleO_cexp_neg_mul_cpow_sector {c α θ : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hθ : θ < π / 2) (r : ℝ) :
    (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =o[
      cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}] fun z => ‖z‖ ^ r := by
  by_cases hθ0 : 0 ≤ θ
  · have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
    have h : (fun z : ℂ => Real.exp (-(c * Real.cos θ) * ‖z‖ ^ α)) =o[
        cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}] fun z => ‖z‖ ^ r :=
      (isLittleO_exp_neg_mul_rpow_rpow_atTop (mul_pos hc hcos) hα r).comp_tendsto
        ((tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left)
    have hbd : (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =O[
        cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}]
        fun z : ℂ => Real.exp (-(c * Real.cos θ) * ‖z‖ ^ α) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Filter.mem_inf_of_right (mem_principal_self _)] with z hz
      have hcone := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (y := α) (φ := 0) (δ := θ)
        (by simpa [sub_zero, mul_comm] using hz) (by linarith [Real.pi_pos])
      simp only [neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hcone
      rw [one_mul, Complex.norm_exp, neg_re, re_ofReal_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact hbd.trans_isLittleO h
  · have hemp : {z : ℂ | |α * z.arg| ≤ θ} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hθ0) (abs_nonneg _)
    rw [hemp, principal_empty, inf_bot_eq]
    exact isLittleO_bot _ _

/-- For `c > 0`, `α > 0`, `θ < π / 2` and any complex `b`, the function `z ^ b * exp (-c z ^ α)` is
little-o of every real power of `‖z‖` along `cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}`. -/
theorem isLittleO_cpow_mul_cexp_neg_mul_cpow_sector {c α θ : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hθ : θ < π / 2) (b : ℂ) (r : ℝ) :
    (fun z : ℂ => z ^ b * cexp (-(c * z ^ (α : ℂ)))) =o[
      cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}] fun z => ‖z‖ ^ r := by
  have h0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  have hpow : (fun z : ℂ => z ^ b) =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}]
      fun z => ‖z‖ ^ b.re := (isTheta_cpow_const_rpow fun _ _ => h0).isBigO
  refine (hpow.mul_isLittleO (isLittleO_cexp_neg_mul_cpow_sector hc hα hθ (r - b.re))).congr' .rfl
    (h0.mono fun z hz => ?_)
  dsimp only
  rw [← Real.rpow_add (norm_pos_iff.2 hz), add_sub_cancel]

/-- For `c > 0` and `0 < α < 1/2`, the function `exp (-c z ^ α)` is little-o of every real power
of `‖z‖` along `cobounded ℂ`. -/
theorem isLittleO_cexp_neg_mul_cpow_cobounded {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hα2 : α < 1 / 2) (r : ℝ) :
    (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =o[cobounded ℂ] fun z => ‖z‖ ^ r := by
  have h := isLittleO_cexp_neg_mul_cpow_sector (θ := α * π) hc hα (by nlinarith [pi_pos]) r
  refine h.mono (le_inf le_rfl (le_principal_iff.mpr (Eventually.of_forall fun z => ?_)))
  rw [abs_mul, abs_of_pos hα]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) hα.le

/-- The damping exponential `exp (-b z ^ α)` is holomorphic on the slit plane, for all complex
`b` and `α`. -/
theorem differentiableAt_cexp_neg_mul_cpow (b α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => cexp (-(b * w ^ α))) z :=
  ((differentiableAt_id.cpow_const hz).const_mul _).neg.cexp

end Cpow

end TauCeti
