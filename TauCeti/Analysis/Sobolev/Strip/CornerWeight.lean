/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Calculus.MeanValue.Exp
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weights with different exponential rates at the two ends

A holomorphic function on the strip which grows like `exp (α s)` at `-∞` and like `exp (β s)` at `∞`
is compared to a smooth weight. The exponent is `TauCeti.StripSobolev.cornerExponent α β`, which is
`α s` for `s ≤ 0` and `β s` for `s ≥ 0`, and `TauCeti.StripSobolev.cornerWeight α β` is a smooth
function at bounded distance from it whose derivative `TauCeti.StripSobolev.cornerRate α β` runs
from `α` to `β`.

## Main definitions

* `TauCeti.StripSobolev.cornerExponent`, `TauCeti.StripSobolev.cornerWeight`,
  `TauCeti.StripSobolev.cornerRate`: the exponent, its smoothing and the derivative of that.

## Main results

* `TauCeti.StripSobolev.abs_cornerWeight_sub_cornerExponent_le`: the weight is at bounded distance
  from the exponent.
* `TauCeti.StripSobolev.hasDerivAt_cornerWeight`, `TauCeti.StripSobolev.tendsto_cornerRate_atBot`,
  `TauCeti.StripSobolev.tendsto_cornerRate_atTop`: the derivative of the weight runs from `α`
  to `β`.
* `TauCeti.StripSobolev.memLp_exp_cornerWeight`: for `α > 0 > β` the exponential of the weight is
  in `Lᵖ` for every `p ≠ 0`.
* `TauCeti.StripSobolev.exists_norm_le_mul_exp_cornerExponent`: a continuous function on a complex
  strip which is bounded by multiples of `exp (cornerExponent α β (Re z))` near the ends is bounded
  by such a multiple.
* `TauCeti.StripSobolev.norm_deriv_le_mul_exp_cornerExponent`: Cauchy's estimate for these bounds.
* `TauCeti.StripSobolev.norm_sub_le_of_norm_deriv_le_mul_exp_cornerExponent`: a holomorphic function
  on a strip whose derivative satisfies such a bound with `α ≥ 0 ≥ β` is Lipschitz.
* `TauCeti.StripSobolev.exists_norm_le_of_norm_deriv_le_mul_exp_cornerExponent`: a holomorphic
  function on a strip whose derivative decays exponentially at both ends is bounded.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

variable {α β : ℝ}

/-- The exponent which is `α s` for `s ≤ 0` and `β s` for `s ≥ 0`. -/
def cornerExponent (α β s : ℝ) : ℝ := α * min s 0 + β * max s 0

/-- `cornerExponent α β s` is `α * min s 0 + β * max s 0`. -/
theorem cornerExponent_def (α β s : ℝ) :
    cornerExponent α β s = α * min s 0 + β * max s 0 := (rfl)

/-- On the negative half-line the exponent is `α s`. -/
theorem cornerExponent_of_nonpos {s : ℝ} (hs : s ≤ 0) : cornerExponent α β s = α * s := by
  simp [cornerExponent_def, hs]

/-- On the positive half-line the exponent is `β s`. -/
theorem cornerExponent_of_nonneg {s : ℝ} (hs : 0 ≤ s) : cornerExponent α β s = β * s := by
  simp [cornerExponent_def, hs]

/-- For `β ≤ α` the exponent is the smaller of `α s` and `β s`. -/
theorem cornerExponent_eq_min (h : β ≤ α) (s : ℝ) :
    cornerExponent α β s = min (α * s) (β * s) := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, min_eq_left (mul_le_mul_of_nonpos_right h hs)]
  · rw [cornerExponent_of_nonneg hs, min_eq_right (mul_le_mul_of_nonneg_right h hs)]

/-- The exponent in terms of `|s|`. -/
theorem cornerExponent_eq_add_abs (α β s : ℝ) :
    cornerExponent α β s = (α + β) / 2 * s + (β - α) / 2 * |s| := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs]
    ring
  · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
    ring

/-- The exponent is continuous. -/
@[fun_prop]
theorem continuous_cornerExponent : Continuous (cornerExponent α β) := by
  rw [funext (cornerExponent_def α β)]
  fun_prop

/-- For `α ≥ 0 ≥ β` the corner exponent is nonpositive. -/
theorem cornerExponent_nonpos (hα : 0 ≤ α) (hβ : β ≤ 0) (s : ℝ) :
    cornerExponent α β s ≤ 0 := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs]
    exact mul_nonpos_of_nonneg_of_nonpos hα hs
  · rw [cornerExponent_of_nonneg hs]
    exact mul_nonpos_of_nonpos_of_nonneg hβ hs

/-- The exponent is Lipschitz with constant `|α| + |β|`. -/
theorem abs_cornerExponent_sub_le (α β a b : ℝ) :
    |cornerExponent α β a - cornerExponent α β b| ≤ (|α| + |β|) * |a - b| := by
  have h : cornerExponent α β a - cornerExponent α β b =
      α * (min a 0 - min b 0) + β * (max a 0 - max b 0) := by
    rw [cornerExponent_def, cornerExponent_def]
    ring
  rw [h, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · simpa using abs_min_sub_min_le_max a 0 b 0
  · exact abs_max_sub_max_le_abs a b 0

/-- A smooth function at bounded distance from `cornerExponent α β`. -/
def cornerWeight (α β s : ℝ) : ℝ := (α + β) / 2 * s + (β - α) / 2 * log (cosh s)

/-- `cornerWeight α β s` is `(α + β) / 2 * s + (β - α) / 2 * log (cosh s)`. -/
theorem cornerWeight_def (α β s : ℝ) :
    cornerWeight α β s = (α + β) / 2 * s + (β - α) / 2 * log (cosh s) := (rfl)

/-- The derivative of `cornerWeight α β`, which runs from `α` to `β`. -/
def cornerRate (α β s : ℝ) : ℝ := (α + β) / 2 + (β - α) / 2 * tanh s

/-- `cornerRate α β s` is `(α + β) / 2 + (β - α) / 2 * tanh s`. -/
theorem cornerRate_def (α β s : ℝ) : cornerRate α β s = (α + β) / 2 + (β - α) / 2 * tanh s :=
  (rfl)

/-- The weight is smooth. -/
@[fun_prop]
theorem contDiff_cornerWeight {n : WithTop ℕ∞} : ContDiff ℝ n (cornerWeight α β) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (contDiff_cosh.log fun s ↦ (cosh_pos s).ne'))

/-- `cornerRate α β` is the derivative of `cornerWeight α β`. -/
theorem hasDerivAt_cornerWeight (s : ℝ) :
    HasDerivAt (cornerWeight α β) (cornerRate α β s) s := by
  have h := ((hasDerivAt_id s).const_mul ((α + β) / 2)).add
    ((hasDerivAt_log_cosh s).const_mul ((β - α) / 2))
  rwa [mul_one] at h

/-- The derivative of the weight is continuous. -/
@[fun_prop]
theorem continuous_cornerRate : Continuous (cornerRate α β) :=
  continuous_const.add (continuous_const.mul continuous_tanh)

/-- The derivative of the weight tends to `α` at `-∞`. -/
theorem tendsto_cornerRate_atBot : Tendsto (cornerRate α β) atBot (𝓝 α) := by
  have h := (tendsto_tanh_atBot.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * -1 = α by ring] at h

/-- The derivative of the weight tends to `β` at `∞`. -/
theorem tendsto_cornerRate_atTop : Tendsto (cornerRate α β) atTop (𝓝 β) := by
  have h := (tendsto_tanh_atTop.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * 1 = β by ring] at h

/-- The derivative of the weight is bounded. -/
theorem exists_forall_norm_cornerRate_le (α β : ℝ) : ∃ K, ∀ s, ‖cornerRate α β s‖ ≤ K :=
  continuous_cornerRate.exists_forall_norm_le_of_tendsto tendsto_cornerRate_atBot
    tendsto_cornerRate_atTop

/-- The weight is at distance at most `|β - α| / 2 * log 2` from the exponent. -/
theorem abs_cornerWeight_sub_cornerExponent_le (α β s : ℝ) :
    |cornerWeight α β s - cornerExponent α β s| ≤ |β - α| / 2 * log 2 := by
  have h : cornerWeight α β s - cornerExponent α β s =
      (β - α) / 2 * (log (cosh s) - |s|) := by
    rw [cornerExponent_eq_add_abs, cornerWeight]
    ring
  rw [h, abs_mul, abs_div, abs_two]
  gcongr
  exact abs_le.2 ⟨by linarith [abs_sub_log_two_le_log_cosh s],
    by linarith [log_cosh_le_abs s, log_nonneg one_le_two]⟩

/-- For `α > 0 > β` the exponential of the weight decays at both ends, so it is in `Lᵖ`
for every `p ≠ 0`. -/
theorem memLp_exp_cornerWeight (hα : 0 < α) (hβ : β < 0) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun s ↦ rexp (cornerWeight α β s)) p := by
  refine ((memLp_exp_neg_mul_abs (lt_min hα (neg_pos.2 hβ)) p hp).const_mul
    (rexp (|β - α| / 2 * log 2))).of_le
    (contDiff_cornerWeight (n := 0)).continuous.rexp.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  have hle : cornerExponent α β s ≤ -(min α (-β) * |s|) := by
    rcases le_total s 0 with hs | hs
    · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs, mul_neg, neg_neg]
      exact mul_le_mul_of_nonpos_right (min_le_left _ _) hs
    · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
      linarith [mul_le_mul_of_nonneg_right (min_le_right α (-β)) hs]
  linarith [(abs_le.1 (abs_cornerWeight_sub_cornerExponent_le α β s)).2]

/-! ### Functions on a complex strip -/

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous function on the strip `a ≤ Im z ≤ b` which is bounded near each end by a multiple
of `exp (cornerExponent α β (Re z))` is bounded by such a multiple on the strip. -/
theorem exists_norm_le_mul_exp_cornerExponent {F : ℂ → E} {a b R C₁ C₂ : ℝ}
    (hF : ContinuousOn F (Complex.im ⁻¹' Icc a b))
    (h₁ : ∀ z ∈ Complex.im ⁻¹' Icc a b, z.re < -R →
      ‖F z‖ ≤ C₁ * rexp (cornerExponent α β z.re))
    (h₂ : ∀ z ∈ Complex.im ⁻¹' Icc a b, R < z.re →
      ‖F z‖ ≤ C₂ * rexp (cornerExponent α β z.re)) :
    ∃ C, ∀ z ∈ Complex.im ⁻¹' Icc a b, ‖F z‖ ≤ C * rexp (cornerExponent α β z.re) := by
  have hK : IsCompact (Icc (-R) R ×ℂ Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦
    rexp (-cornerExponent α β z.re) • ‖F z‖) (((continuous_cornerExponent.comp
      Complex.continuous_re).neg.rexp.continuousOn).smul
        (hF.mono fun z hz ↦ (Complex.mem_reProdIm.1 hz).2).norm)
  have hle {C : ℝ} (hC : C ≤ max (max C₁ C₂) C₃) (z : ℂ)
      (h : ‖F z‖ ≤ C * rexp (cornerExponent α β z.re)) :
      ‖F z‖ ≤ max (max C₁ C₂) C₃ * rexp (cornerExponent α β z.re) := h.trans (by gcongr)
  refine ⟨max (max C₁ C₂) C₃, fun z hz ↦ ?_⟩
  rcases lt_or_ge z.re (-R) with hR | hR
  · exact hle ((le_max_left _ _).trans (le_max_left _ _)) z (h₁ z hz hR)
  rcases lt_or_ge R z.re with hR' | hR'
  · exact hle ((le_max_right _ _).trans (le_max_left _ _)) z (h₂ z hz hR')
  · refine hle (le_max_right _ _) z ?_
    have h := hC₃ z (Complex.mem_reProdIm.2 ⟨⟨hR, hR'⟩, hz⟩)
    rwa [norm_smul, norm_norm, norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_eq_div,
      div_le_iff₀ (exp_pos _)] at h

/-- **Cauchy's estimate with corner weights.** If `‖f‖` is at most a multiple of
`exp (cornerExponent α β (Re ζ))` at the points `ζ` of a circle around `z`, then `‖f'(z)‖` is at
most a multiple of `exp (cornerExponent α β (Re z))`, with a constant independent of `z`. -/
theorem norm_deriv_le_mul_exp_cornerExponent [NormedSpace ℂ E] {f : ℂ → E} {C r : ℝ} {z : ℂ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball z r))
    (hC : ∀ ζ ∈ sphere z r, ‖f ζ‖ ≤ C * rexp (cornerExponent α β ζ.re)) :
    ‖deriv f z‖ ≤ C * rexp ((|α| + |β|) * r) / r * rexp (cornerExponent α β z.re) := by
  have hz : z + r ∈ sphere z r := by simp [abs_of_pos hr]
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC _ hz)) (exp_pos _)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf fun ζ hζ ↦ ?_).trans_eq
    (div_mul_eq_mul_div _ _ _).symm
  refine (hC ζ hζ).trans ?_
  rw [mul_assoc, ← exp_add]
  gcongr
  have h₁ := (abs_le.1 (abs_cornerExponent_sub_le α β ζ.re z.re)).2
  have h₂ : |ζ.re - z.re| ≤ r := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (mem_sphere_iff_norm.1 hζ).le
  have h₃ : (|α| + |β|) * |ζ.re - z.re| ≤ (|α| + |β|) * r := by gcongr
  linarith

/-- A holomorphic function on a horizontal strip whose derivative is at most `C` times
`exp (cornerExponent α β (Re z))`, with `α ≥ 0 ≥ β`, is Lipschitz with constant `C`. -/
theorem norm_sub_le_of_norm_deriv_le_mul_exp_cornerExponent [NormedSpace ℂ E]
    {f : ℂ → E} {a b C : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 0)
    (hf : DifferentiableOn ℂ f (Complex.im ⁻¹' Ioo a b))
    (hC : ∀ z ∈ Complex.im ⁻¹' Ioo a b, ‖deriv f z‖ ≤ C * rexp (cornerExponent α β z.re))
    {z z' : ℂ} (hz : z ∈ Complex.im ⁻¹' Ioo a b) (hz' : z' ∈ Complex.im ⁻¹' Ioo a b) :
    ‖f z - f z'‖ ≤ C * ‖z - z'‖ := by
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC z hz)) (exp_pos _)
  exact ((convex_Ioo a b).is_linear_preimage
    Complex.imCLM.toLinearMap.isLinear).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ hf.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz))
    (fun z hz ↦ (hC z hz).trans (mul_le_of_le_one_right hC₀ (exp_le_one_iff.2
      (cornerExponent_nonpos hα hβ _)))) hz' hz

/-- A holomorphic function on a horizontal strip is bounded when its derivative is at most a
multiple of `exp (cornerExponent α β (Re z))` with `α > 0 > β`, so that it decays exponentially at
both ends. -/
theorem exists_norm_le_of_norm_deriv_le_mul_exp_cornerExponent [NormedSpace ℂ E]
    {f : ℂ → E} {a b C : ℝ} (hα : 0 < α) (hβ : β < 0)
    (hf : DifferentiableOn ℂ f (Complex.im ⁻¹' Ioo a b))
    (hC : ∀ z ∈ Complex.im ⁻¹' Ioo a b, ‖deriv f z‖ ≤ C * rexp (cornerExponent α β z.re)) :
    ∃ B, ∀ z ∈ Complex.im ⁻¹' Ioo a b, ‖f z‖ ≤ B := by
  rcases (Ioo a b).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
  · exact ⟨0, fun z hz ↦ by simp [h] at hz⟩
  have hd (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo a b) : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt
  have hC₀ : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC (y₀ * Complex.I) (by simpa using hy₀))
    exact nonneg_of_mul_nonneg_left h (exp_pos _)
  -- the vertical segment `Re z = 0`
  have hvert (y : ℝ) (hy : y ∈ Ioo a b) :
      ‖f (y * Complex.I) - f (y₀ * Complex.I)‖ ≤ C * (b - a) := by
    refine (norm_sub_le_of_norm_deriv_le_mul_exp_cornerExponent hα.le hβ.le hf hC
      (by simpa using hy) (by simpa using hy₀)).trans ?_
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
    gcongr
    exact abs_le.2 ⟨by linarith [hy.1, hy₀.2], by linarith [hy.2, hy₀.1]⟩
  -- the horizontal half-lines, in the direction `σ`
  have hhor (σ γ : ℝ) (hσ : |σ| = 1) (hγ : 0 < γ)
      (he : ∀ s, 0 ≤ s → cornerExponent α β (σ * s) = -(γ * s)) (y : ℝ) (hy : y ∈ Ioo a b)
      (s : ℝ) (hs : 0 ≤ s) : ‖f ((σ * s : ℝ) + y * Complex.I) - f (y * Complex.I)‖ ≤ C / γ := by
    have hmem (s : ℝ) : ((σ * s : ℝ) + y * Complex.I : ℂ) ∈ Complex.im ⁻¹' Ioo a b := by
      simpa using hy
    have hder (s : ℝ) : HasDerivAt (fun s : ℝ ↦ f ((σ * s : ℝ) + y * Complex.I))
        ((σ : ℂ) • deriv f ((σ * s : ℝ) + y * Complex.I)) s := by
      refine (hd _ (hmem s)).scomp s (HasDerivAt.add_const _ ?_)
      simpa using ((hasDerivAt_id s).const_mul σ).ofReal_comp
    have h := norm_sub_le_div_of_norm_deriv_right_le_exp_neg (C := C) hγ
      (fun s _ ↦ (hder s).continuousAt.continuousWithinAt) (fun s _ ↦ (hder s).hasDerivWithinAt)
      (fun s hs ↦ ?_) hs
    · simpa using h
    · rw [norm_smul, Complex.norm_real, norm_eq_abs, hσ, one_mul, sub_zero]
      refine (hC _ (hmem s)).trans_eq ?_
      rw [← he s hs]
      simp
  refine ⟨‖f (y₀ * Complex.I)‖ + C * (b - a) + max (C / α) (C / -β), fun z hz ↦ ?_⟩
  have h₁ : ‖f z - f (z.im * Complex.I)‖ ≤ max (C / α) (C / -β) := by
    rcases le_total z.re 0 with hs | hs
    · have h := hhor (-1) α (by simp) hα (fun s hs ↦ by
        rw [cornerExponent_of_nonpos (by linarith)]; ring) z.im hz (-z.re) (by linarith)
      rw [neg_one_mul, neg_neg, Complex.re_add_im] at h
      exact h.trans (le_max_left _ _)
    · have h := hhor 1 (-β) (by simp) (by linarith) (fun s hs ↦ by
        rw [one_mul, cornerExponent_of_nonneg hs]; ring) z.im hz z.re hs
      rw [one_mul, Complex.re_add_im] at h
      exact h.trans (le_max_right _ _)
  have h₂ := hvert z.im hz
  calc ‖f z‖ = ‖f (y₀ * Complex.I) + (f (z.im * Complex.I) - f (y₀ * Complex.I)) +
        (f z - f (z.im * Complex.I))‖ := by congr 1; abel
    _ ≤ _ := (norm_add₃_le).trans (by gcongr)

end TauCeti.StripSobolev
