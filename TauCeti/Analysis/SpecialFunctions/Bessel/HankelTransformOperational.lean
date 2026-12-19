/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# Operational rules for the Hankel transform

For the Hankel transform `(H_ν f)(k) = ∫₀^∞ f(r) J_ν(k r) r dr` (`TauCeti.hankelTransform`), this
file proves the scaling rule, the recurrence in the order, the derivative rule and the rule for
the Bessel operator `Δ_ν f = f'' + r⁻¹ f' − ν² r⁻² f`.

The derivative rule integrates by parts against `r ↦ r J_ν(k r)`, whose derivative is
`(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))` by the recurrences DLMF 10.6.1. The
Bessel-operator rule integrates the derivative of the Wronskian-type boundary term
`W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))`, which by Bessel's equation is
`r J_ν(k r) Δ_ν f(r) + k² r J_ν(k r) f(r)`. In both rules the boundary terms are assumed to tend
to `0` at `0⁺` and at `∞`.

## Main results

* `TauCeti.hankelTransform_comp_mul_left`: the scaling rule
  `H_ν (f(c ·))(k) = c⁻² H_ν f(k / c)` for `c > 0`.
* `TauCeti.hankelTransform_sub_one_add_hankelTransform_add_one`: the recurrence
  `H_{ν−1} f(k) + H_{ν+1} f(k) = (2ν / k) H_ν (r⁻¹ f)(k)`.
* `TauCeti.hasDerivAt_ofReal_mul_besselJ_mul`: the derivative of `r ↦ r J_ν(k r)`.
* `TauCeti.hankelTransform_deriv`: the derivative rule
  `H_ν f'(k) = (k / (2ν)) ((ν − 1) H_{ν+1} f(k) − (ν + 1) H_{ν−1} f(k))`.
* `TauCeti.hankelTransform_one_deriv`: the derivative rule of order one, `H_1 f'(k) = −k H_0 f(k)`.
* `TauCeti.hasDerivAt_ofReal_mul_besselJ_wronskian`: the derivative of the boundary term `W`.
* `TauCeti.hankelTransform_besselOperator`: `H_ν (Δ_ν f)(k) = −k² H_ν f(k)`.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (5-2-1), p. 299,
  (5-2-3), p. 300, (5-4-2), p. 310, and (5-4-8), p. 312.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed., CRC Press,
  2015, Theorem 7.3.4, (7.3.10), p. 349.
* B. Braams, `lean-SFIT`, file `SFIT/Hankel/Operational.lean`,
  <https://github.com/bjbraams/lean-SFIT>: the proofs are adapted from there.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- **Scaling rule** for the Hankel transform (Sneddon (5-2-1)): for `c > 0`,
`H_ν (f(c ·))(k) = c⁻² H_ν f(k / c)`. Both sides are junk values together. -/
theorem hankelTransform_comp_mul_left (ν : ℂ) (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    hankelTransform ν (fun r ↦ f (c * r)) k = ((c : ℂ) ^ 2)⁻¹ * hankelTransform ν f (k / c) := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  set g : ℝ → ℂ := fun x ↦ (c : ℂ)⁻¹ * (f x * besselJ ν (↑(k / c) * ↑x) * x)
  have h1 : hankelTransform ν (fun r ↦ f (c * r)) k = ∫ r in Ioi (0 : ℝ), g (c * r) := by
    rw [hankelTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [g]
    push_cast
    field_simp
  rw [h1, integral_comp_mul_left_Ioi g 0 hc, mul_zero, integral_const_mul, ← hankelTransform_def,
    real_smul, ofReal_inv]
  ring

/-- **Recurrence in the order** for the Hankel transform (Sneddon (5-2-3)): for `k ≠ 0`, if the
integrands of `H_{ν−1} f(k)` and `H_{ν+1} f(k)` are integrable, then
`H_{ν−1} f(k) + H_{ν+1} f(k) = (2ν / k) H_ν (r⁻¹ f)(k)`. -/
theorem hankelTransform_sub_one_add_hankelTransform_add_one {ν : ℂ} {f : ℝ → ℂ} {k : ℝ}
    (hk : k ≠ 0)
    (h₁ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν - 1) (k * r) * r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν + 1) (k * r) * r) (Ioi 0)) :
    hankelTransform (ν - 1) f k + hankelTransform (ν + 1) f k =
      2 * ν / k * hankelTransform ν (fun r ↦ f r / r) k := by
  rw [hankelTransform_def, hankelTransform_def, hankelTransform_def, ← integral_add h₁ h₂,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  calc f r * besselJ (ν - 1) (k * r) * r + f r * besselJ (ν + 1) (k * r) * r
      = f r * r * (besselJ (ν - 1) (k * r) + besselJ (ν + 1) (k * r)) := by ring
    _ = 2 * ν / k * (f r / r * besselJ ν (k * r) * r) := by
      rw [besselJ_sub_one_add_besselJ_add_one ν (mul_ne_zero hk0 hr0)]
      field_simp

/-- The derivative of `r ↦ r J_ν(k r)` for `ν ≠ 0`, `k > 0` and `r > 0`:
`(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul {ν : ℂ} (hν : ν ≠ 0) {k r : ℝ} (hk : 0 < k)
    (hr : 0 < r) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      (k * r / (2 * ν) *
        ((1 + ν) * besselJ (ν - 1) (k * r) + (1 - ν) * besselJ (ν + 1) (k * r))) r := by
  have hz : (k : ℂ) * r ∈ slitPlane := by
    rw [← ofReal_mul]
    exact ofReal_mem_slitPlane.2 (mul_pos hk hr)
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w) k (r : ℂ) := by
    simpa using (hasDerivAt_id (r : ℂ)).const_mul (k : ℂ)
  have h := ((hasDerivAt_id' (r : ℂ)).mul
    ((hasDerivAt_besselJ' ν hz).comp (r : ℂ) hlin)).comp_ofReal
  refine h.congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  rw [eq_sub_of_add_eq' (besselJ_sub_one_add_besselJ_add_one ν (slitPlane_ne_zero hz))]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Integration by parts against `r ↦ r J_ν(k r)` with derivative `g`: if the boundary term
`f(r) J_ν(k r) r` tends to `0` at `0⁺` and at `∞`, then `H_ν f'(k) = −∫₀^∞ f g`. -/
private theorem hankelTransform_eq_neg_integral_mul {ν : ℂ} {f f' g : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r)) (g r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ ν (k * r) * r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ ↦ f r * g r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) atTop (𝓝 0)) :
    hankelTransform ν f' k = -∫ r in Ioi (0 : ℝ), f r * g r := by
  have hfv : (f * fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r)) =
      fun r ↦ f r * besselJ ν (k * r) * r := by
    funext r
    simp only [Pi.mul_apply]
    ring
  have h'' : IntegrableOn (fun r : ℝ ↦ f' r * ((r : ℂ) * besselJ ν (k * r))) (Ioi 0) :=
    h'.congr_fun (fun r _ ↦ by ring) measurableSet_Ioi
  have h := integral_Ioi_deriv_mul_eq_sub hf hv (h''.add hg) (hfv ▸ h0) (hfv ▸ hinf)
  rw [integral_add h'' hg, sub_zero] at h
  rw [hankelTransform_def, eq_neg_iff_add_eq_zero, ← h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  ring

/-- **Derivative rule** for the Hankel transform (Sneddon (5-4-2)): for `ν ≠ 0` and `k > 0`, if
`f` has derivative `f'` on `(0, ∞)`, the integrands of `H_ν f'(k)` and `H_{ν±1} f(k)` are
integrable and `f(r) J_ν(k r) r → 0` as `r → 0⁺` and as `r → ∞`, then
`H_ν f'(k) = (k / (2ν)) ((ν − 1) H_{ν+1} f(k) − (ν + 1) H_{ν−1} f(k))`. -/
theorem hankelTransform_deriv {ν : ℂ} (hν : ν ≠ 0) {f f' : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ ν (k * r) * r) (Ioi 0))
    (h₁ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν - 1) (k * r) * r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν + 1) (k * r) * r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) atTop (𝓝 0)) :
    hankelTransform ν f' k =
      k / (2 * ν) *
        ((ν - 1) * hankelTransform (ν + 1) f k - (ν + 1) * hankelTransform (ν - 1) f k) := by
  set c₁ : ℂ := k * (1 + ν) / (2 * ν)
  set c₂ : ℂ := k * (1 - ν) / (2 * ν)
  have hfg : ∀ r : ℝ, f r * (k * r / (2 * ν) *
      ((1 + ν) * besselJ (ν - 1) (k * r) + (1 - ν) * besselJ (ν + 1) (k * r))) =
      c₁ * (f r * besselJ (ν - 1) (k * r) * r) + c₂ * (f r * besselJ (ν + 1) (k * r) * r) := by
    intro r
    simp only [c₁, c₂]
    ring
  have hint₁ := h₁.const_mul c₁
  have hint₂ := h₂.const_mul c₂
  rw [hankelTransform_eq_neg_integral_mul hf
    (fun r (hr : 0 < r) ↦ hasDerivAt_ofReal_mul_besselJ_mul hν hk hr) h'
    (IntegrableOn.congr_fun (hint₁.add hint₂) (fun r _ ↦ (hfg r).symm) measurableSet_Ioi) h0 hinf]
  simp_rw [hfg]
  rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul, ← hankelTransform_def,
    ← hankelTransform_def]
  simp only [c₁, c₂]
  ring

/-- **Derivative rule of order one** for the Hankel transform: for `k > 0`, if `f` has derivative
`f'` on `(0, ∞)`, the integrands of `H_1 f'(k)` and `H_0 f(k)` are integrable and
`f(r) J_1(k r) r → 0` as `r → 0⁺` and as `r → ∞`, then `H_1 f'(k) = −k H_0 f(k)`. -/
theorem hankelTransform_one_deriv {f f' : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ 1 (k * r) * r) (Ioi 0))
    (h₀ : IntegrableOn (fun r : ℝ ↦ f r * besselJ 0 (k * r) * r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ f r * besselJ 1 (k * r) * r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ f r * besselJ 1 (k * r) * r) atTop (𝓝 0)) :
    hankelTransform 1 f' k = -k * hankelTransform 0 f k := by
  have hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ 1 (k * r))
      (k * (besselJ 0 (k * r) * r)) r := fun r (hr : 0 < r) ↦
    (hasDerivAt_ofReal_mul_besselJ_mul one_ne_zero hk hr).congr_deriv (by
      rw [sub_self]
      ring)
  have hfg : ∀ r : ℝ, f r * (k * (besselJ 0 (k * r) * r)) =
      k * (f r * besselJ 0 (k * r) * r) := fun r ↦ by ring
  rw [hankelTransform_eq_neg_integral_mul hf hv h'
    (IntegrableOn.congr_fun (h₀.const_mul _) (fun r _ ↦ (hfg r).symm) measurableSet_Ioi) h0 hinf]
  simp_rw [hfg]
  rw [integral_const_mul, ← hankelTransform_def]
  ring

/-- The derivative of the boundary term `W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` of the
Bessel operator, for `k > 0` and `r > 0`: by Bessel's equation it is
`(f'' + r⁻¹ f' − ν² r⁻² f)(r) J_ν(k r) r + k² f(r) J_ν(k r) r`. -/
theorem hasDerivAt_ofReal_mul_besselJ_wronskian (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {f f' f'' : ℝ → ℂ} (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) *
        (f' r * besselJ ν (k * r) - k * f r * deriv (besselJ ν) (k * r)))
      ((f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r +
        k ^ 2 * (f r * besselJ ν (k * r) * r)) r := by
  have hz : (k : ℂ) * r ∈ slitPlane := by
    rw [← ofReal_mul]
    exact ofReal_mem_slitPlane.2 (mul_pos hk hr)
  have hz0 := slitPlane_ne_zero hz
  have hlin : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w) k (r : ℂ) := by
    simpa using (hasDerivAt_id (r : ℂ)).const_mul (k : ℂ)
  have hJ := (((hasDerivAt_besselJ ν hz).differentiableAt.hasDerivAt).comp (r : ℂ)
    hlin).comp_ofReal
  have hdJ : deriv (besselJ ν) =ᶠ[𝓝 ((k : ℂ) * r)]
      fun w ↦ ν / w * besselJ ν w - besselJ (ν + 1) w :=
    eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw ↦ deriv_besselJ ν hw
  have hD : DifferentiableAt ℂ (deriv (besselJ ν)) ((k : ℂ) * r) :=
    ((((differentiableAt_const ν).div differentiableAt_id hz0).mul
      (hasDerivAt_besselJ ν hz).differentiableAt).sub
        (hasDerivAt_besselJ (ν + 1) hz).differentiableAt).congr_of_eventuallyEq hdJ
  have hD2 := (hD.hasDerivAt.comp (r : ℂ) hlin).comp_ofReal
  have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 r := (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have h := hid.mul ((hf'.mul hJ).sub (((hf.const_mul (k : ℂ))).mul hD2))
  refine h.congr_deriv ?_
  -- `deriv^[2] (besselJ ν)` unfolds by definition to `deriv (deriv (besselJ ν))`.
  have hode : ((k : ℂ) * r) ^ 2 * deriv (deriv (besselJ ν)) (k * r) +
      (k * r) * deriv (besselJ ν) (k * r) + ((k * r) ^ 2 - ν ^ 2) * besselJ ν (k * r) = 0 :=
    besselJ_ode ν hz
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  linear_combination (-(f r)) * hode

/-- **The Bessel operator** under the Hankel transform (Debnath–Bhatta, Theorem 7.3.4, (7.3.10);
Sneddon (5-4-8)): for `k > 0`, if `f` is twice differentiable on `(0, ∞)`, the integrands of
`H_ν f(k)` and `H_ν (Δ_ν f)(k)` with `Δ_ν f = f'' + r⁻¹ f' − ν² r⁻² f` are integrable, and the
boundary term `r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` tends to `0` as `r → 0⁺` and as `r → ∞`,
then `H_ν (Δ_ν f)(k) = −k² H_ν f(k)`. -/
theorem hankelTransform_besselOperator {ν : ℂ} {f f' f'' : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' r) r)
    (h₁ : IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ ↦
      (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ (r : ℂ) *
      (f' r * besselJ ν (k * r) - k * f r * deriv (besselJ ν) (k * r))) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ (r : ℂ) *
      (f' r * besselJ ν (k * r) - k * f r * deriv (besselJ ν) (k * r))) atTop (𝓝 0)) :
    hankelTransform ν (fun r ↦ f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) k =
      -(k : ℂ) ^ 2 * hankelTransform ν f k := by
  have hint := h₂.add (h₁.const_mul ((k : ℂ) ^ 2))
  have h := integral_Ioi_deriv_mul_eq_sub (u := fun _ : ℝ ↦ (1 : ℂ)) (u' := fun _ ↦ 0)
    (fun r _ ↦ hasDerivAt_const r 1)
    (fun r (hr : 0 < r) ↦ hasDerivAt_ofReal_mul_besselJ_wronskian ν hk hr (hf r hr) (hf' r hr))
    (hint.congr_fun (fun r _ ↦ by simp) measurableSet_Ioi) (h0.congr fun _ ↦ (one_mul _).symm)
    (hinf.congr fun _ ↦ (one_mul _).symm)
  simp only [zero_mul, one_mul, zero_add, sub_self] at h
  rw [integral_add h₂ (h₁.const_mul _), integral_const_mul] at h
  rw [hankelTransform_def, hankelTransform_def]
  linear_combination h

end TauCeti
