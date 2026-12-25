/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.ODE.SecondOrder.Accretive
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians

/-!
# `U(a, ·)` as the recessive solution of Weber's equation

On the positive real axis Weber's function `U(a, x)` is, up to a constant factor, the only solution
of `w′′ = (z²/4 + a) w` (DLMF 12.2.2) that tends to `0` as `x → +∞`. This holds for every complex
`a`, and more is true: `U(a, ·)` spans the solutions that are bounded on the positive real axis, and
every other solution `f` satisfies `|f(x)| → ∞`. In particular `|V(a, x)| → ∞`.

The decay of `U` is Gaussian: `U(a, x) = o(e^{−c x²})` for every `c < ¼`. For `Re a > −½` the
Laplace form DLMF 12.5.1 bounds `|U(a, x)|` by a multiple of `e^{−x²/4}` for `x ≥ 0`, and the
recurrence DLMF 12.8.1 carries the decay to all other `a`.

The rest needs no asymptotic form of the solutions. For large real `x` the coefficient `x²/4 + a`
has nonnegative real part, so a solution is either bounded or has modulus tending to `+∞`
(`TauCeti.isBigO_one_or_tendsto_norm_atTop_of_hasDerivAt_mul`), and the Wronskian of two bounded
solutions vanishes (`TauCeti.eventually_wronskian_eq_zero_of_isBigO_one`).

## Main results

* `TauCeti.isLittleO_parabolicCylinderU_exp_neg_mul_sq`: `U(a, x) = o(e^{−c x²})` as `x → +∞`, for
  every `c < ¼`.
* `TauCeti.tendsto_parabolicCylinderU_atTop`: `U(a, x) → 0` as `x → +∞`.
* `TauCeti.exists_eq_const_mul_parabolicCylinderU_iff_isBigO_one`: an entire solution of Weber's
  equation is a multiple of `U(a, ·)` if and only if it is bounded as `x → +∞`.
* `TauCeti.tendsto_norm_atTop_iff_of_weber_ode`: it satisfies `|f(x)| → ∞` if and only if it is not
  a multiple of `U(a, ·)`.
* `TauCeti.exists_eq_const_mul_parabolicCylinderU`: a solution that tends to `0` as `x → +∞` is a
  multiple of `U(a, ·)`; `TauCeti.eq_div_mul_parabolicCylinderU` gives the factor `f(0)/U(a, 0)`
  when `U(a, 0) ≠ 0`.
* `TauCeti.tendsto_norm_parabolicCylinderV_atTop`: `|V(a, x)| → ∞` as `x → +∞`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 6, §6.1,
  p. 207 (`U(a, x)` as the recessive solution).
* *NIST Digital Library of Mathematical Functions*, [§12.2(i)](https://dlmf.nist.gov/12.2.i),
  [§12.5(i)](https://dlmf.nist.gov/12.5.i) and [§12.8(i)](https://dlmf.nist.gov/12.8.i).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Decay of `U` -/

/-- For `Re a > −½`, the Laplace form bounds `|U(a, x)|` by a multiple of `e^{−x²/4}` on
`[0, ∞)`. -/
private theorem exists_norm_parabolicCylinderU_le {a : ℂ} (ha : -1 / 2 < a.re) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ‖parabolicCylinderU a x‖ ≤ C * Real.exp (-x ^ 2 / 4) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (s := a.re - 1 / 2)
    (by norm_num) (by linarith) 0
  refine ⟨‖Gamma (1 / 2 + a)‖⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (a.re - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - 0 * t), fun x hx => ?_⟩
  have hexp : ‖cexp (-(x : ℂ) ^ 2 / 4)‖ = Real.exp (-x ^ 2 / 4) := by
    rw [← norm_exp_ofReal]
    push_cast
    rfl
  rw [parabolicCylinderU_eq_integral ha, norm_mul, norm_div, hexp, div_eq_mul_inv, mul_comm,
    mul_comm (Real.exp _), ← mul_assoc, mul_comm (‖Gamma _‖⁻¹)]
  gcongr
  refine norm_integral_le_of_norm_le hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h := norm_cpow_mul_cexp_neg_mul_sq_sub_mul (1 / 2) (a - 1 / 2) x ht
  rw [show -(t : ℂ) ^ 2 / 2 - x * t = -(1 / 2) * (t : ℂ) ^ 2 - x * t by ring, h]
  have : 0 ≤ x * t := by positivity
  norm_num
  gcongr
  linarith

/-- `x e^{−d x²} = O(e^{−c x²})` as `x → +∞`, for `c < d`. -/
private theorem isBigO_mul_exp_neg_mul_sq {c d : ℝ} (hcd : c < d) :
    (fun x : ℝ => x * Real.exp (-d * x ^ 2)) =O[atTop] fun x => Real.exp (-c * x ^ 2) := by
  have h : (fun x : ℝ => x * Real.exp (-(d - c) * x ^ 2)) =O[atTop] (1 : ℝ → ℝ) :=
    .of_bound _ (.of_forall fun x => by
      simpa using abs_pow_mul_exp_neg_mul_sq_le (sub_pos.2 hcd) 1 x)
  refine (h.mul (isBigO_refl (fun x : ℝ => Real.exp (-c * x ^ 2)) atTop)).congr
    (fun x => ?_) fun x => one_mul _
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Gaussian decay of `U`**: for every complex `a` and every `c < ¼`,
`U(a, x) = o(e^{−c x²})` as `x → +∞` along the real axis. -/
theorem isLittleO_parabolicCylinderU_exp_neg_mul_sq (a : ℂ) {c : ℝ} (hc : c < 1 / 4) :
    (fun x : ℝ => parabolicCylinderU a x) =o[atTop] fun x => Real.exp (-c * x ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  induction n generalizing a c with
  | zero =>
    obtain ⟨C, hC⟩ := exists_norm_parabolicCylinderU_le (a := a) (by simpa using hn)
    refine (IsBigO.of_bound C (g := fun x : ℝ => Real.exp (-x ^ 2 / 4))
      ((eventually_ge_atTop 0).mono fun x hx => ?_)).trans_isLittleO ?_
    · simpa using hC x hx
    · rw [Real.isLittleO_exp_comp_exp_comp]
      refine ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (sub_pos.2 hc)).congr fun x => ?_
      ring
  | succ n ih =>
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    push_cast at hn
    have h₁ := ih (a + 1) hd (by simp; linarith)
    have h₂ := ih (a + 2) hc (by simp; linarith)
    have hrec (x : ℝ) : parabolicCylinderU a x =
        x * parabolicCylinderU (a + 1) x + (a + 3 / 2) * parabolicCylinderU (a + 2) x := by
      have h := parabolicCylinderU_recurrence (a + 1) x
      rw [add_sub_cancel_right, show a + 1 + 1 = a + 2 by ring] at h
      linear_combination -h
    have hx : (fun x : ℝ => (x : ℂ)) =O[atTop] fun x : ℝ => x :=
      isBigO_of_le _ fun x => by simp
    exact (((hx.mul_isLittleO h₁).trans_isBigO (isBigO_mul_exp_neg_mul_sq hcd)).add
      (h₂.const_mul_left _)).congr_left fun x => (hrec x).symm

/-- `U(a, x) → 0` as `x → +∞` along the real axis, for every complex `a`. -/
theorem tendsto_parabolicCylinderU_atTop (a : ℂ) :
    Tendsto (fun x : ℝ => parabolicCylinderU a x) atTop (𝓝 0) := by
  simpa using isLittleO_parabolicCylinderU_exp_neg_mul_sq a (c := 0) (by norm_num)

/-! ### The recessive solution -/

variable {a : ℂ} {f : ℂ → ℂ}

/-- The coefficient `x²/4 + a` of Weber's equation has nonnegative real part for large real `x`. -/
private theorem eventually_nonneg_re_weber_coeff (a : ℂ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ RCLike.re ((x : ℂ) ^ 2 / 4 + a) := by
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (-4 * a.re)] with x hx
  have h : ((x : ℂ) ^ 2 / 4 + a).re = x ^ 2 / 4 + a.re := by
    rw [add_re, ← ofReal_pow, div_ofNat_re, ofReal_re]
  rw [RCLike.re_eq_complex_re, h]
  linarith

/-- An entire solution of Weber's equation restricts to a solution on the real axis. -/
private theorem hasDerivAt_ofReal_of_weber_ode (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (x : ℝ) :
    HasDerivAt (fun x : ℝ => f x) (deriv f x) x ∧
      HasDerivAt (fun x : ℝ => deriv f x) (((x : ℂ) ^ 2 / 4 + a) * f x) x :=
  ⟨(hf x).hasDerivAt.comp_ofReal,
    (hasDerivAt_deriv_of_weber_ode (hf.deriv x) (hode x)).comp_ofReal⟩

/-- **`U(a, ·)` spans the bounded solutions**: an entire solution of Weber's equation (DLMF 12.2.2)
is a constant multiple of `U(a, ·)` if and only if it is bounded as `x → +∞` along the real
axis. -/
theorem exists_eq_const_mul_parabolicCylinderU_iff_isBigO_one (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) :
    (∃ C : ℂ, f = fun z => C * parabolicCylinderU a z) ↔
      (fun x : ℝ => f x) =O[atTop] (1 : ℝ → ℝ) := by
  have hU : (fun x : ℝ => parabolicCylinderU a x) =O[atTop] (1 : ℝ → ℝ) :=
    (tendsto_parabolicCylinderU_atTop a).isBigO_one ℝ
  refine ⟨fun ⟨C, hC⟩ => hC ▸ hU.const_mul_left C, fun hb => ?_⟩
  have hdU := hasDerivAt_ofReal_of_weber_ode (differentiable_parabolicCylinderU a)
    (deriv_deriv_parabolicCylinderU a)
  have hdf := hasDerivAt_ofReal_of_weber_ode hf hode
  obtain ⟨w, hw⟩ := (eventually_wronskian_eq_zero_of_isBigO_one
    (eventually_nonneg_re_weber_coeff a) (.of_forall fun x => (hdU x).1)
    (.of_forall fun x => (hdU x).2) (.of_forall fun x => (hdf x).1)
    (.of_forall fun x => (hdf x).2) hU hb).exists
  exact ⟨_, funext fun z => by
    simpa [hw] using eq_parabolicCylinderU_add_parabolicCylinderV_of_wronskian hf hode w z⟩

/-- **Dominant solutions**: an entire solution `f` of Weber's equation (DLMF 12.2.2) satisfies
`|f(x)| → ∞` as `x → +∞` along the real axis if and only if it is not a constant multiple of
`U(a, ·)`. -/
theorem tendsto_norm_atTop_iff_of_weber_ode (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) :
    Tendsto (fun x : ℝ => ‖f x‖) atTop atTop ↔
      ¬∃ C : ℂ, f = fun z => C * parabolicCylinderU a z := by
  have hdf := hasDerivAt_ofReal_of_weber_ode hf hode
  rw [exists_eq_const_mul_parabolicCylinderU_iff_isBigO_one hf hode]
  exact ⟨fun h hb => not_isBoundedUnder_of_tendsto_atTop h ((isBigO_one_iff ℝ).1 hb),
    (isBigO_one_or_tendsto_norm_atTop_of_hasDerivAt_mul (eventually_nonneg_re_weber_coeff a)
      (.of_forall fun x => (hdf x).1) (.of_forall fun x => (hdf x).2)).resolve_left⟩

/-- **`U(a, ·)` is the recessive solution**: an entire solution of Weber's equation (DLMF 12.2.2)
that tends to `0` as `x → +∞` along the real axis is a constant multiple of `U(a, ·)`. -/
theorem exists_eq_const_mul_parabolicCylinderU (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (hlim : Tendsto (fun x : ℝ => f x) atTop (𝓝 0)) :
    ∃ C : ℂ, f = fun z => C * parabolicCylinderU a z :=
  (exists_eq_const_mul_parabolicCylinderU_iff_isBigO_one hf hode).2 (hlim.isBigO_one ℝ)

/-- An entire solution of Weber's equation (DLMF 12.2.2) that tends to `0` as `x → +∞` along the
real axis is `f(0)/U(a, 0) · U(a, ·)`, provided that `U(a, 0) ≠ 0`. -/
theorem eq_div_mul_parabolicCylinderU (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (hlim : Tendsto (fun x : ℝ => f x) atTop (𝓝 0)) (hU : parabolicCylinderU a 0 ≠ 0) :
    f = fun z => f 0 / parabolicCylinderU a 0 * parabolicCylinderU a z := by
  obtain ⟨C, rfl⟩ := exists_eq_const_mul_parabolicCylinderU hf hode hlim
  simp only [mul_div_cancel_right₀ _ hU]

/-- `|V(a, x)| → ∞` as `x → +∞` along the real axis, for every complex `a`. -/
theorem tendsto_norm_parabolicCylinderV_atTop (a : ℂ) :
    Tendsto (fun x : ℝ => ‖parabolicCylinderV a x‖) atTop atTop := by
  refine (tendsto_norm_atTop_iff_of_weber_ode (differentiable_parabolicCylinderV a)
    (deriv_deriv_parabolicCylinderV a)).2 fun ⟨C, hC⟩ => ?_
  -- a multiple of `U(a, ·)` has Wronskian `0` with `U(a, ·)`
  have h := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a 0
  rw [hC, deriv_const_mul_field] at h
  have h₀ : (√(2 / π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  exact h₀ (by linear_combination -h)

end TauCeti
