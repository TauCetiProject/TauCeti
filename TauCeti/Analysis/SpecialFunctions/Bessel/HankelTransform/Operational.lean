/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Kernel
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Operational rules for the Hankel transform

For the Hankel transform `(H_ν f)(k) = ∫₀^∞ f(r) J_ν(k r) r dr` (`TauCeti.hankelTransform`), this
file proves the scaling rule, the recurrence in the order, the derivative rule and the rule for
the Bessel operator `Δ_ν f = f'' + r⁻¹ f' − ν² r⁻² f`.

The derivative rule integrates by parts against `r ↦ r J_ν(k r)`, whose derivative for
`ν ≠ 0` and `r ≠ 0` is `(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`
(`Complex.hasDerivAt_ofReal_mul_besselJ_mul'`). The Bessel-operator rule integrates the
derivative of the Wronskian-type boundary term `W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))`,
which by Bessel's equation is `r J_ν(k r) Δ_ν f(r) + k² r J_ν(k r) f(r)`
(`Complex.hasDerivAt_ofReal_mul_besselJ_wronskian`). The unweighted derivative rule derives both
boundary limits from integrability. The weighted and order-one rules and the Bessel-operator
rule assume vanishing boundary terms at `0⁺` and `∞`. The Bessel operator requires `k ≥ 0`.

## Main results

* `TauCeti.hankelTransform_comp_mul_left`: the scaling rule
  `H_ν (f(c ·))(k) = c⁻² H_ν f(k / c)` for `c > 0`.
* `TauCeti.hankelTransform_sub_one_add_hankelTransform_add_one`: the recurrence
  for `k ≠ 0` and integrable left-hand integrands,
  `H_{ν−1} f(k) + H_{ν+1} f(k) = (2ν / k) H_ν (r⁻¹ f)(k)`.
* `TauCeti.hankelTransform_deriv_of_integrable_mul`: the rule with weighted integrability.
* `TauCeti.hankelTransform_deriv`: the derivative rule for `ν ≠ 0` and real `k`,
  `H_ν f'(k) = (k / (2ν)) ((ν − 1) H_{ν+1} f(k) − (ν + 1) H_{ν−1} f(k))`.
* `TauCeti.hankelTransform_one_deriv`: the derivative rule of order one, `H_1 f'(k) = −k H_0 f(k)`.
* `TauCeti.hankelTransform_besselOperator`: `H_ν (Δ_ν f)(k) = −k² H_ν f(k)`.
* `Complex.integrableOn_hankelIntegrand_of_hasCompactSupport`: absolute convergence for data
  continuous on their compact support inside the positive half-line.
* `Complex.tsupport_besselOperator_subset` and `Complex.contDiffOn_besselOperator`: the operator
  does not enlarge support and costs two derivatives away from zero.
* `Complex.hankelTransform_besselOperator_of_hasCompactSupport`: the operator rule for compact
  support inside the positive half-line, including integrability and both boundary conditions.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (5-2-1), p. 299,
  (5-2-3), p. 300, (5-4-2), p. 310, and (5-4-8), p. 312.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed., CRC Press,
  2015, Theorem 7.3.4, (7.3.10), p. 349.
* B. Braams, `lean-SFIT`, at `33d8c89`, files `SFIT/Hankel/Operational.lean`,
  `SFIT/Hankel/Basic/Transform.lean` and `SFIT/Hankel/Basic/Bessel.lean`,
  <https://github.com/bjbraams/lean-SFIT>: the proofs are adapted from there.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate

namespace TauCeti

/-- At nonnegative frequencies, conjugating a Hankel transform conjugates its order and data. -/
@[simp]
theorem conj_hankelTransform (ν : ℂ) (φ : ℝ → ℂ) {k : ℝ} (hk : 0 ≤ k) :
    conj (hankelTransform ν φ k) = hankelTransform (conj ν) (fun r ↦ conj (φ r)) k := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have h := besselJ_conj ν (z := ((k * r : ℝ) : ℂ))
    (by rw [arg_ofReal_of_nonneg (mul_nonneg hk hr.le)]; exact Real.pi_pos.ne)
  rw [conj_ofReal, ofReal_mul] at h
  simp only [map_mul, conj_ofReal, ← h]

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

/-- Integration by parts against `r ↦ r J_ν(k r)` with derivative `g`. Suppose `f` has derivative
`f'` on `(0, ∞)` and both integrands are integrable there. If the boundary term
`f(r) J_ν(k r) r` tends to `0` at `0⁺` and at `∞`, then `H_ν f'(k) = −∫₀^∞ f g`. -/
private theorem hankelTransform_eq_neg_integral_mul {ν : ℂ} {f f' g : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r)) (g r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ ν (k * r) * r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ ↦ f r * g r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) atTop (𝓝 0)) :
    hankelTransform ν f' k = -∫ r in Ioi (0 : ℝ), f r * g r := by
  have heq (u : ℝ → ℂ) : ((fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r)) * u) =
      fun r ↦ u r * besselJ ν (k * r) * r := by
    funext r
    simp only [Pi.mul_apply]
    ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hv hf (by rwa [heq])
    (by rwa [mul_comm, Pi.mul_def]) (by rw [heq]; exact h0) (by rw [heq]; exact hinf)
  simpa only [hankelTransform_def, sub_zero, zero_sub, mul_comm, mul_left_comm, mul_assoc] using h

/-- The derivative rule for nonzero order at any real frequency. Under the derivative and
boundary hypotheses of Sneddon (5-4-2), it suffices to assume integrability of the derivative
integrand and the two adjacent-order integrands multiplied by their coefficients. -/
theorem hankelTransform_deriv_of_integrable_mul {ν : ℂ} (hν : ν ≠ 0) {f f' : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ ν (k * r) * r) (Ioi 0))
    (h₁ : IntegrableOn (fun r : ℝ ↦
      k * (1 + ν) / (2 * ν) * (f r * besselJ (ν - 1) (k * r) * r)) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ ↦
      k * (1 - ν) / (2 * ν) * (f r * besselJ (ν + 1) (k * r) * r)) (Ioi 0))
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
  rw [hankelTransform_eq_neg_integral_mul hf
    (fun r (hr : 0 < r) ↦ hasDerivAt_ofReal_mul_besselJ_mul' hν k hr.ne') h'
    (IntegrableOn.congr_fun (h₁.add h₂) (fun r _ ↦ (hfg r).symm) measurableSet_Ioi) h0 hinf]
  simp_rw [hfg]
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, ← hankelTransform_def,
    ← hankelTransform_def]
  simp only [c₁, c₂]
  ring

/-- **Derivative rule** for the Hankel transform (Sneddon (5-4-2)): for `ν ≠ 0` and real `k`, if
`f` has derivative `f'` on `(0, ∞)`, the integrands of `H_ν f'(k)` and `H_{ν±1} f(k)` are
integrable, then
`H_ν f'(k) = (k / (2ν)) ((ν − 1) H_{ν+1} f(k) − (ν + 1) H_{ν−1} f(k))`. -/
theorem hankelTransform_deriv {ν : ℂ} (hν : ν ≠ 0) {f f' : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ ν (k * r) * r) (Ioi 0))
    (h₁ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν - 1) (k * r) * r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ ↦ f r * besselJ (ν + 1) (k * r) * r) (Ioi 0)) :
    hankelTransform ν f' k =
      k / (2 * ν) *
        ((ν - 1) * hankelTransform (ν + 1) f k - (ν + 1) * hankelTransform (ν - 1) f k) := by
  have hu : IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((h₁.add h₂).const_mul ((k : ℂ) / (2 * ν))) ?_ measurableSet_Ioi
    intro r _
    simp only [Pi.add_apply]
    field_simp
    linear_combination -f r * two_mul_self_mul_besselJ ν (k * r)
  have hlim := hu.tendsto_id_smul_zero_of_hasDerivAt_of_integrableOn
    (h'.add ((hu.const_mul (1 - ν)).add (h₁.const_mul (k : ℂ)))) (by
      intro r hr
      have hd := (hf r hr).mul (hasDerivAt_ofReal_mul_besselJ_mul ν k hr.ne')
      simpa only [real_smul, Pi.mul_def, Pi.add_apply, mul_add, mul_assoc, mul_comm,
        mul_left_comm] using hd)
  have hsmul (r : ℝ) (z : ℂ) : r • z = z * r := by rw [real_smul, mul_comm]
  simp only [hsmul] at hlim
  exact hankelTransform_deriv_of_integrable_mul hν hf h' (h₁.const_mul _) (h₂.const_mul _)
    hlim.1 hlim.2

/-- **Derivative rule of order one** for the Hankel transform: for real `k`, if `f` has derivative
`f'` on `(0, ∞)`, the integrands of `H_1 f'(k)` and `H_0 f(k)` are integrable and
`f(r) J_1(k r) r → 0` as `r → 0⁺` and as `r → ∞`, then `H_1 f'(k) = −k H_0 f(k)`. -/
theorem hankelTransform_one_deriv {f f' : ℝ → ℂ} {k : ℝ}
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ ↦ f' r * besselJ 1 (k * r) * r) (Ioi 0))
    (h₀ : IntegrableOn (fun r : ℝ ↦ f r * besselJ 0 (k * r) * r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ ↦ f r * besselJ 1 (k * r) * r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ ↦ f r * besselJ 1 (k * r) * r) atTop (𝓝 0)) :
    hankelTransform 1 f' k = -k * hankelTransform 0 f k := by
  have h := hankelTransform_deriv_of_integrable_mul one_ne_zero hf h'
    (by rw [sub_self]; exact h₀.const_mul _) (by simp) h0 hinf
  rw [h, sub_self]
  ring

/-- **The Bessel operator** under the Hankel transform (Debnath–Bhatta, Theorem 7.3.4, (7.3.10);
Sneddon (5-4-8)): for `k ≥ 0`, if `f` is twice differentiable on `(0, ∞)`, the integrands of
`H_ν f(k)` and `H_ν (Δ_ν f)(k)` with `Δ_ν f = f'' + r⁻¹ f' − ν² r⁻² f` are integrable, and the
boundary term `r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` tends to `0` as `r → 0⁺` and as `r → ∞`,
then `H_ν (Δ_ν f)(k) = −k² H_ν f(k)`. -/
theorem hankelTransform_besselOperator {ν : ℂ} {f f' f'' : ℝ → ℂ} {k : ℝ} (hk : 0 ≤ k)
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
  have h := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT
    (fun r (hr : 0 < r) ↦
      hasDerivAt_ofReal_mul_besselJ_wronskian ν hr.ne' (mul_nonneg hk hr.le) (hf r hr) (hf' r hr))
    hint h0 hinf
  rw [sub_self, integral_add h₂ (h₁.const_mul _), integral_const_mul] at h
  rw [hankelTransform_def, hankelTransform_def]
  linear_combination h

/-- The iterated Hankel transform commutes with dilations. -/
theorem hankelTransform_hankelTransform_comp_mul_left (ν : ℂ) (φ : ℝ → ℂ) {r : ℝ}
    (hr : 0 < r) :
    hankelTransform ν (hankelTransform ν fun s ↦ φ (r * s)) 1 =
      hankelTransform ν (hankelTransform ν φ) r := by
  have h : hankelTransform ν (fun s ↦ φ (r * s)) =
      ((r : ℂ) ^ 2)⁻¹ • fun k ↦ hankelTransform ν φ (r⁻¹ * k) := by
    funext k
    rw [TauCeti.hankelTransform_comp_mul_left ν φ hr, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [h, hankelTransform_smul, TauCeti.hankelTransform_comp_mul_left ν _ (inv_pos.2 hr), one_div,
    inv_inv, ofReal_inv]
  field_simp

end TauCeti

open TauCeti

namespace Complex

variable {f : ℝ → ℂ}

/-- If `f` is continuous on its compact support inside `(0, ∞)`, then
`r ↦ f r * J_ν(k r) * r` is integrable on `(0, ∞)` for every complex order `ν` and real `k`. -/
theorem integrableOn_hankelIntegrand_of_hasCompactSupport (ν : ℂ) (k : ℝ)
    (hf : ContinuousOn f (tsupport f)) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0) := by
  have hK : ContinuousOn (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r)) (Ioi 0) :=
    fun r hr ↦ (hasDerivAt_ofReal_mul_besselJ_mul ν k (ne_of_gt hr)).continuousAt.continuousWithinAt
  have hi := hK.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  apply Integrable.integrableOn
  simpa only [smul_eq_mul, mul_assoc, mul_comm (besselJ ν _)] using
    hi.integrable_smul_left_of_hasCompactSupport hf hc hs

/-- The Bessel operator does not enlarge the topological support. -/
theorem tsupport_besselOperator_subset (ν : ℂ) (f : ℝ → ℂ) :
    tsupport (fun r ↦
      deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro r hr
  by_contra hn
  have hn' : r ∉ tsupport (deriv f) := fun h ↦ hn (tsupport_deriv_subset h)
  exact hr (by simp [image_eq_zero_of_notMem_tsupport hn,
    deriv_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn'])

open scoped ContDiff

/-- On an open set avoiding zero, the Bessel operator takes `C^(n+2)` data to `C^n` data. -/
theorem contDiffOn_besselOperator (ν : ℂ) {n : ℕ∞ω} {s : Set ℝ}
    (hs : IsOpen s) (h0 : 0 ∉ s) (hf : ContDiffOn ℝ (n + 2) f s) :
    ContDiffOn ℝ n (fun r ↦
      deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) s := by
  have hd : ContDiffOn ℝ (n + 1) (deriv f) s :=
    hf.deriv_of_isOpen hs (by rw [add_assoc, one_add_one_eq_two])
  have hdd := hd.deriv_of_isOpen (m := n) hs le_rfl
  have hr : ∀ r ∈ s, (r : ℂ) ≠ 0 := fun _ h ↦ ofReal_ne_zero.mpr (fun e ↦ h0 (e ▸ h))
  have hcoe : ContDiffOn ℝ n (fun r : ℝ ↦ (r : ℂ)) s := ofRealCLM.contDiff.contDiffOn
  simp only [div_eq_mul_inv]
  exact (hdd.add ((hd.of_le le_self_add).mul (hcoe.inv hr))).sub
    ((contDiffOn_const.mul ((hcoe.pow 2).inv (fun r h ↦ pow_ne_zero _ (hr r h)))).mul
      (hf.of_le le_self_add))

/-- For `f` twice continuously differentiable on `(0, ∞)` with compact support there and `k ≥ 0`,
the Hankel transform satisfies `H_ν(f'' + r⁻¹ f' − ν² r⁻² f)(k) = −k² H_ν f(k)`. -/
theorem hankelTransform_besselOperator_of_hasCompactSupport (ν : ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    hankelTransform ν (fun r ↦
      deriv (deriv f) r + deriv f r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) k =
      -(k : ℂ) ^ 2 * hankelTransform ν f k := by
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hsub := tsupport_besselOperator_subset ν f
  have hg := contDiffOn_besselOperator ν (n := 0) isOpen_Ioi (lt_irrefl 0)
    (by simpa using hf : ContDiffOn ℝ (0 + 2) f (Ioi 0))
  have hlim (l : Filter ℝ) (hl : ∀ᶠ r in l, r ∉ tsupport f) :
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (deriv f r * besselJ ν (k * r) -
        k * f r * deriv (besselJ ν) (k * r))) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with r hr
    simp [image_eq_zero_of_notMem_tsupport hr, deriv_of_notMem_tsupport hr]
  obtain ⟨R, hR⟩ := hc.isCompact.bddAbove
  exact hankelTransform_besselOperator hk
    (fun r hr ↦ (hf.differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr) |>.hasDerivAt)
    (fun r hr ↦ (hd.differentiableOn one_ne_zero r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr) |>.hasDerivAt)
    (integrableOn_hankelIntegrand_of_hasCompactSupport ν k (hf.continuousOn.mono hs) hc hs)
    (integrableOn_hankelIntegrand_of_hasCompactSupport ν k (hg.continuousOn.mono (hsub.trans hs))
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hs))
    (hlim _ (mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds
      (fun h ↦ lt_irrefl 0 (hs h)))))
    (hlim _ ((eventually_gt_atTop R).mono fun _ hr h ↦ hr.not_ge (hR h)))

end Complex
