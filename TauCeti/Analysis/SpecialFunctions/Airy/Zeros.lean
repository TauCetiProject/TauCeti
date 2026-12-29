/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.SpecialFunctions.Airy.Equation
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The zeros of the Airy functions: location and simplicity

All zeros of `Ai` and `Ai′` in the complex plane are real and negative, and all zeros of `Ai`,
`Ai′`, `Bi` and `Bi′` are simple (DLMF §9.9(i)).

For the location, let `Ai(z₀) Ai′(z₀) = 0`. The function `g(t) = conj(Ai(z₀ + t)) Ai′(z₀ + t)`
vanishes at `t = 0`, and it tends to `0` as `t → ∞`, since `Ai(z) Ai′(z) = O(e^{-2ζ})` with
`ζ = (2/3) z^{3/2}`. By Airy's equation `g′(t) = |Ai′(z₀ + t)|² + (z₀ + t) |Ai(z₀ + t)|²`. If `z₀`
is not on the negative real axis, there is a constant `c` with `re (c (z₀ + t)) > 0` for all
`t > 0`, namely `c = 1` or `c = ∓i`; in particular `re c ≥ 0`. Then `re (c g)` is monotone on
`[0, ∞)`, so it is `0` there, which forces `Ai` to vanish on the ray `z₀ + t`, `t > 0`.

Simplicity holds for every solution `w ≠ 0` of `w'' = z w`: `w` and `w′` have no common zero, and
at a zero `z₀ ≠ 0` of `w′` one has `w''(z₀) = z₀ w(z₀) ≠ 0`. A zero of `w′` at the origin is never
simple, but `Ai′(0)` and `Bi′(0)` are not `0`.

The positivity of `Bi` and `Bi′` on `[0, ∞)`, which places their real zeros on the negative axis, is
`Real.airyBi_pos` and `Real.deriv_airyBi_pos`.

## Main results

* `TauCeti.im_eq_zero_and_re_neg_of_airyAi_eq_zero`,
  `TauCeti.im_eq_zero_and_re_neg_of_deriv_airyAi_eq_zero`: the zeros of `Ai` and `Ai′` are real and
  negative.
* `TauCeti.airyAi_eq_zero_iff`, `TauCeti.deriv_airyAi_eq_zero_iff`: they are the negative zeros of
  the real functions.
* `TauCeti.analyticOrderAt_eq_one_of_airy_ode`, `TauCeti.analyticOrderAt_deriv_eq_one_of_airy_ode`:
  the zeros of a solution `w ≠ 0` of Airy's equation, and the zeros of `w′` other than the origin,
  are simple.
* `TauCeti.analyticOrderAt_airyAi_eq_one`, `TauCeti.analyticOrderAt_deriv_airyAi_eq_one`,
  `TauCeti.analyticOrderAt_airyBi_eq_one`, `TauCeti.analyticOrderAt_deriv_airyBi_eq_one`: every
  zero of `Ai`, `Ai′`, `Bi`, `Bi′` is simple.

## References

* *NIST Digital Library of Mathematical Functions*, §9.9(i), <https://dlmf.nist.gov/9.9>.
-/

public section

open Asymptotics Bornology Complex Filter Set Topology
open scoped ComplexConjugate Real

namespace TauCeti

/-! ### Location of the zeros of `Ai` and `Ai′` -/

/-- `Ai(z₀ + t) Ai′(z₀ + t) → 0` as `t → ∞`. -/
private theorem tendsto_airyAi_mul_deriv_airyAi_add_ofReal (z₀ : ℂ) :
    Tendsto (fun t : ℝ ↦ airyAi (z₀ + t) * deriv airyAi (z₀ + t)) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hO := ((isBigO_airyAi_sub_sum (δ := 5 * π / 6) (by positivity) 0).mul
    (isBigO_deriv_airyAi_add_sum (δ := 5 * π / 6) (by positivity) 0))
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, add_zero, pow_zero,
    div_one] at hO
  have hsec : Tendsto (fun t : ℝ ↦ z₀ + t) atTop
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - 5 * π / 6}) := by
    simpa only [Function.comp_def, add_comm] using
      (tendsto_add_const_cobounded_sector z₀ (by linarith : (0 : ℝ) < π - 5 * π / 6)).comp
        (by simpa using tendsto_ofReal_atTop_cobounded_sector le_rfl)
  refine (hO.trans_tendsto ?_).comp hsec
  -- `|e^{-ζ} / z^{1/4}| |z^{1/4} e^{-ζ}| = e^{-(4/3) re z^{3/2}}`
  have hre : Tendsto (fun z : ℂ ↦ (z ^ (3 / 2 : ℂ)).re)
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - 5 * π / 6}) atTop := by
    have h := tendsto_cpow_cobounded_sector (r := 3 / 2) (by norm_num) (π - 5 * π / 6)
    push_cast at h
    exact (tendsto_re_cobounded_inf_principal_abs_arg_le (by linarith)).comp h
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hre.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 3))).congr' ?_
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  have he : -((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) + -((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) =
      ((-(4 / 3) : ℝ) : ℂ) * z ^ (3 / 2 : ℂ) := by
    push_cast
    ring
  rw [← norm_mul, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hq, ← Complex.exp_add,
    norm_exp, he, re_ofReal_mul, neg_mul, Function.comp_apply]

/-- `Ai` does not vanish on a ray `z₀ + t`, `t > 0`. -/
private theorem exists_airyAi_add_ofReal_ne_zero (z₀ : ℂ) :
    ∃ t : ℝ, 0 < t ∧ airyAi (z₀ + t) ≠ 0 := by
  by_contra! h
  have hd : HasDerivAt (fun t : ℝ ↦ airyAi (z₀ + t)) (deriv airyAi (z₀ + (1 : ℝ))) 1 :=
    ((differentiable_airyAi _).hasDerivAt.comp_const_add z₀ _).comp_ofReal
  have hd0 : deriv airyAi (z₀ + (1 : ℝ)) = 0 := hd.unique
    ((hasDerivAt_const 1 (0 : ℂ)).congr_of_eventuallyEq ((eventually_gt_nhds one_pos).mono h))
  have hW := wronskian_airyAi_airyBi (z₀ + (1 : ℝ))
  rw [h 1 one_pos, hd0] at hW
  simp [Real.pi_ne_zero, eq_comm] at hW

/-- If `re (c (z₀ + t)) > 0` for all `t > 0`, then `z₀` is not a zero of `Ai Ai′`: otherwise
`re (c conj(Ai) Ai′)` would be monotone along the ray `z₀ + t`, `t ≥ 0`, with the value `0` at both
ends. -/
private theorem airyAi_mul_deriv_airyAi_ne_zero {z₀ c : ℂ}
    (hcz : ∀ t : ℝ, 0 < t → 0 < (c * (z₀ + t)).re) : airyAi z₀ * deriv airyAi z₀ ≠ 0 := by
  intro h0
  have hc : 0 ≤ c.re := by
    by_contra! hc
    have h := hcz ((|(c * z₀).re| + 1) / -c.re) (div_pos (by positivity) (neg_pos.2 hc))
    rw [mul_add, add_re, re_mul_ofReal, div_neg, mul_neg, mul_div_cancel₀ _ hc.ne] at h
    linarith [le_abs_self (c * z₀).re]
  set φ : ℝ → ℝ := fun t ↦ (c * (conj (airyAi (z₀ + t)) * deriv airyAi (z₀ + t))).re
  set ψ : ℝ → ℝ := fun t ↦
    c.re * normSq (deriv airyAi (z₀ + t)) + (c * (z₀ + t)).re * normSq (airyAi (z₀ + t))
  have hφ (t : ℝ) : HasDerivAt φ (ψ t) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ conj (airyAi (z₀ + t)))
        (conj (deriv airyAi (z₀ + t))) t :=
      conjCLE.hasFDerivAt.comp_hasDerivAt t
        ((differentiable_airyAi _).hasDerivAt.comp_const_add z₀ _).comp_ofReal
    have h₂ : HasDerivAt (fun t : ℝ ↦ deriv airyAi (z₀ + t)) ((z₀ + t) * airyAi (z₀ + t)) t :=
      ((hasDerivAt_deriv_of_airy_ode differentiable_airyAi airyAi_ode _).comp_const_add
        z₀ _).comp_ofReal
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t ((h₁.mul h₂).const_mul c)).congr_deriv ?_
    simp only [ψ, reCLM_apply, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    ring
  have hφ0 : φ 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h <;> simp [φ, h]
  have hlim : Tendsto φ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa using (tendsto_airyAi_mul_deriv_airyAi_add_ofReal z₀).norm.const_mul ‖c‖)
    exact (abs_re_le_norm _).trans_eq (by simp only [norm_mul, norm_conj])
  have hψ (t : ℝ) (ht : 0 < t) : 0 ≤ ψ t :=
    add_nonneg (mul_nonneg hc (normSq_nonneg _)) (mul_nonneg (hcz t ht).le (normSq_nonneg _))
  have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (fun t ht ↦ hψ t (by simpa using ht))
  have hzero (s : ℝ) (hs : 0 < s) : φ s = 0 :=
    le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop s).mono fun r hr ↦
      hmono hs.le (hs.le.trans hr) hr)) (hφ0 ▸ hmono self_mem_Ici hs.le hs.le)
  obtain ⟨t, ht, hne⟩ := exists_airyAi_add_ofReal_ne_zero z₀
  have hψ0 : ψ t = 0 := (hφ t).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono hzero))
  exact ((add_pos_of_nonneg_of_pos (mul_nonneg hc (normSq_nonneg _))
    (mul_pos (hcz t ht) (normSq_pos.2 hne))).ne' hψ0)

/-- A zero of `Ai Ai′` is real and negative. -/
private theorem im_eq_zero_and_re_neg_of_airyAi_mul_deriv_airyAi_eq_zero {z : ℂ}
    (hz : airyAi z * deriv airyAi z = 0) : z.im = 0 ∧ z.re < 0 := by
  have him : z.im = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact airyAi_mul_deriv_airyAi_ne_zero (c := I) (fun _ _ ↦ by simpa using h) hz
    · exact airyAi_mul_deriv_airyAi_ne_zero (c := -I) (fun _ _ ↦ by simpa using h) hz
  refine ⟨him, lt_of_not_ge fun hre ↦ ?_⟩
  exact airyAi_mul_deriv_airyAi_ne_zero (c := 1)
    (fun t ht ↦ by simpa using add_pos_of_nonneg_of_pos hre ht) hz

/-- **The zeros of `Ai` are real and negative** (DLMF §9.9(i)). -/
theorem im_eq_zero_and_re_neg_of_airyAi_eq_zero {z : ℂ} (hz : airyAi z = 0) :
    z.im = 0 ∧ z.re < 0 :=
  im_eq_zero_and_re_neg_of_airyAi_mul_deriv_airyAi_eq_zero (by rw [hz, zero_mul])

/-- **The zeros of `Ai′` are real and negative** (DLMF §9.9(i)). -/
theorem im_eq_zero_and_re_neg_of_deriv_airyAi_eq_zero {z : ℂ} (hz : deriv airyAi z = 0) :
    z.im = 0 ∧ z.re < 0 :=
  im_eq_zero_and_re_neg_of_airyAi_mul_deriv_airyAi_eq_zero (by rw [hz, mul_zero])

/-- The complex zeros of `Ai` are the negative zeros of the real function `Ai`. -/
theorem airyAi_eq_zero_iff {z : ℂ} :
    airyAi z = 0 ↔ ∃ x : ℝ, x < 0 ∧ Real.airyAi x = 0 ∧ (x : ℂ) = z := by
  constructor
  · intro hz
    obtain ⟨him, hre⟩ := im_eq_zero_and_re_neg_of_airyAi_eq_zero hz
    have h : (z.re : ℂ) = z := Complex.ext rfl him.symm
    exact ⟨z.re, hre, by rw [Real.airyAi_def, h, hz, zero_re], h⟩
  · rintro ⟨x, -, hx, rfl⟩
    rw [← Real.ofReal_real_airyAi, hx, ofReal_zero]

/-- The complex zeros of `Ai′` are the negative zeros of the real function `Ai′`. -/
theorem deriv_airyAi_eq_zero_iff {z : ℂ} :
    deriv airyAi z = 0 ↔ ∃ x : ℝ, x < 0 ∧ deriv Real.airyAi x = 0 ∧ (x : ℂ) = z := by
  constructor
  · intro hz
    obtain ⟨him, hre⟩ := im_eq_zero_and_re_neg_of_deriv_airyAi_eq_zero hz
    have h : (z.re : ℂ) = z := Complex.ext rfl him.symm
    exact ⟨z.re, hre, ofReal_injective (by rw [Real.ofReal_deriv_real_airyAi, h, hz, ofReal_zero]),
      h⟩
  · rintro ⟨x, -, hx, rfl⟩
    rw [← Real.ofReal_deriv_real_airyAi, hx, ofReal_zero]

/-! ### Simplicity of the zeros -/

/-- A solution `w ≠ 0` of Airy's equation and its derivative have no common zero. -/
theorem deriv_ne_zero_of_airy_ode {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) (h0 : w ≠ 0) {z : ℂ} (hz : w z = 0) :
    deriv w z ≠ 0 := fun hz' ↦ by
  refine h0 (eq_of_airy_ode hw (differentiable_const 0) hode (fun u ↦ ?_) hz (w := z) ?_)
  · simp
  · simpa using hz'

/-- The zeros of a solution `w ≠ 0` of Airy's equation are simple. -/
theorem analyticOrderAt_eq_one_of_airy_ode {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) (h0 : w ≠ 0) {z : ℂ} (hz : w z = 0) :
    analyticOrderAt w z = 1 :=
  (hw.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    (deriv_ne_zero_of_airy_ode hw hode h0 hz)

/-- The zeros other than the origin of the derivative of a solution `w ≠ 0` of Airy's equation are
simple. -/
theorem analyticOrderAt_deriv_eq_one_of_airy_ode {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) (h0 : w ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (hz : deriv w z = 0) : analyticOrderAt (deriv w) z = 1 := by
  refine (hw.deriv.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz ?_
  rw [(hasDerivAt_deriv_of_airy_ode hw hode z).deriv]
  exact mul_ne_zero hz0 fun h ↦ deriv_ne_zero_of_airy_ode hw hode h0 h hz

private theorem airyAi_ne_zero_fun : airyAi ≠ 0 := fun h ↦
  realAiryAi_zero_pos.ne' (by simp [Real.airyAi_def, h])

private theorem airyBi_ne_zero_fun : airyBi ≠ 0 := fun h ↦
  (Real.airyBi_pos le_rfl).ne' (by simp [Real.airyBi_def, h])

/-- Every zero of `Ai` is simple (DLMF §9.9(i)). -/
theorem analyticOrderAt_airyAi_eq_one {z : ℂ} (hz : airyAi z = 0) :
    analyticOrderAt airyAi z = 1 :=
  analyticOrderAt_eq_one_of_airy_ode differentiable_airyAi airyAi_ode airyAi_ne_zero_fun hz

/-- Every zero of `Ai′` is simple (DLMF §9.9(i)). -/
theorem analyticOrderAt_deriv_airyAi_eq_one {z : ℂ} (hz : deriv airyAi z = 0) :
    analyticOrderAt (deriv airyAi) z = 1 := by
  refine analyticOrderAt_deriv_eq_one_of_airy_ode differentiable_airyAi airyAi_ode
    airyAi_ne_zero_fun ?_ hz
  rintro rfl
  exact deriv_realAiryAi_zero_neg.ne
    (ofReal_injective (by rw [Real.ofReal_deriv_real_airyAi, ofReal_zero, hz]))

/-- Every zero of `Bi` is simple (DLMF §9.9(i)). -/
theorem analyticOrderAt_airyBi_eq_one {z : ℂ} (hz : airyBi z = 0) :
    analyticOrderAt airyBi z = 1 :=
  analyticOrderAt_eq_one_of_airy_ode differentiable_airyBi airyBi_ode airyBi_ne_zero_fun hz

/-- Every zero of `Bi′` is simple (DLMF §9.9(i)). -/
theorem analyticOrderAt_deriv_airyBi_eq_one {z : ℂ} (hz : deriv airyBi z = 0) :
    analyticOrderAt (deriv airyBi) z = 1 := by
  refine analyticOrderAt_deriv_eq_one_of_airy_ode differentiable_airyBi airyBi_ode
    airyBi_ne_zero_fun ?_ hz
  rintro rfl
  exact (Real.deriv_airyBi_pos le_rfl).ne'
    (ofReal_injective (by rw [Real.ofReal_deriv_real_airyBi, ofReal_zero, hz]))

end TauCeti
