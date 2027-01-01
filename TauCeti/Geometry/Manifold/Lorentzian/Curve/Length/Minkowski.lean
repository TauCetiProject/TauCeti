/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Length.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Minkowski
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lorentzian length in Minkowski space

In Minkowski space `ℝ × E` the Lorentzian length of a curve `γ = (t, x)` is `∫ √(t'² - ‖x'‖²)`. The
affine segment `s ↦ p + s • v` on `[a, b]` has length `(b - a) √(v₁² - ‖v₂‖²)`, and no
future-directed causal curve is longer than the straight segment between its endpoints: along such a
curve, integrating the reverse Cauchy–Schwarz inequality `√(-η(u, u)) √(-η(γ', γ')) ≤ -η(u, γ')`
for a fixed vector `u` of the closed future cone bounds the length. The checks in
`ℝ^{1+1}` at the end of the file show that null segments have length `0`, and that running through
the segment from `(0, 0)` to `(2, 0)` at speed `1` or `2` gives the same length.

## Main results

* `TauCeti.Manifold.lorentzianLength_minkowskiMetric`: the length as an integral of derivatives.
* `TauCeti.Manifold.lorentzianLength_minkowskiMetric_add_smul`: affine segments.
* `TauCeti.Manifold.lorentzianLength_le_of_isFutureCausalCurve_minkowskiTimeOrientation`: straight
  segments maximize the length among future-directed causal curves.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-- The Lorentzian length of a curve in Minkowski space. -/
theorem lorentzianLength_minkowskiMetric (γ : ℝ → ℝ × E) (a b : ℝ) :
    lorentzianLength (minkowskiMetric E k) γ a b =
      ∫ t in a..b, √((deriv γ t).1 ^ 2 - ‖(deriv γ t).2‖ ^ 2) := by
  rw [lorentzianLength_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [curveVelocity_eq_deriv]
  rw [minkowskiMetric_apply_eq_inner, real_inner_self_eq_norm_sq]
  ring_nf

/-- **The Lorentzian length of an affine segment** `s ↦ p + s • v` on `[a, b]` in Minkowski space is
`(b - a) √(v₁² - ‖v₂‖²)`. It is `0` if `v` is not timelike. -/
@[simp]
theorem lorentzianLength_minkowskiMetric_add_smul (p v : ℝ × E) (a b : ℝ) :
    lorentzianLength (minkowskiMetric E k) (fun s ↦ p + s • v) a b =
      (b - a) * √(v.1 ^ 2 - ‖v.2‖ ^ 2) := by
  rw [lorentzianLength_minkowskiMetric]
  simp only [deriv_const_add_smul, intervalIntegral.integral_const, smul_eq_mul]

/-! ### Straight segments maximize the length -/

section Maximality

open LorentzianMetric.TimeOrientation MeasureTheory Set

variable {γ : ℝ → ℝ × E} {a b : ℝ}

/-- Along a future-directed causal curve `γ` in Minkowski space, a vector `u` of the closed future
cone satisfies `√(-η(u, u)) L(γ) ≤ -η(u, γ b - γ a)`: integrate the reverse Cauchy–Schwarz
inequality `√(-η(u, u)) √(-η(γ', γ')) ≤ -η(u, γ')`. -/
private theorem sqrt_mul_lorentzianLength_le_of_isFutureCausalCurve
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) {u : ℝ × E}
    (hu : ‖u.2‖ ≤ u.1) :
    √(-minkowskiForm E u u) * lorentzianLength (minkowskiMetric E k) γ a b ≤
      -minkowskiForm E u (γ b - γ a) := by
  obtain ⟨hab, hγ, hv⟩ := isFutureCausalCurve_iff.1 h
  obtain ⟨K, hK⟩ :=
    (isLocallyLipschitzCurveOn_modelSpace_iff.1 hγ).exists_lipschitzOnWith_of_compact isCompact_Icc
  rw [← uIcc_of_le hab.le] at hK
  have hac : AbsolutelyContinuousOnInterval γ a b := hK.absolutelyContinuousOnInterval
  have hd := hac.intervalIntegrable_deriv_of_finiteDimensional
  have hint := (uIcc_of_le hab.le ▸ hγ.isLocallyAbsolutelyContinuousCurveOn :
    IsLocallyAbsolutelyContinuousCurveOn 𝓘(ℝ, ℝ × E) γ (uIcc a b))
      |>.intervalIntegrable_sqrt_neg_apply_curveVelocity (minkowskiMetric E k)
  -- The continuous linear functional `-η(u, ·)`.
  let ℓ : ℝ × E →L[ℝ] ℝ := -lorentzForm u
  have hℓ (v : ℝ × E) : ℓ v = -minkowskiForm E u v := by
    simp only [ℓ, neg_apply, lorentzForm_apply, minkowskiForm_apply]
    ring
  calc √(-minkowskiForm E u u) * lorentzianLength (minkowskiMetric E k) γ a b
      = ∫ t in a..b, √(-minkowskiForm E u u) *
          √(-minkowskiMetric E k (γ t) (curveVelocity 𝓘(ℝ, ℝ × E) γ t)
            (curveVelocity 𝓘(ℝ, ℝ × E) γ t)) := by
        rw [lorentzianLength_def, intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in a..b, ℓ (deriv γ t) := by
        refine intervalIntegral.integral_mono_ae_restrict hab.le (hint.const_mul _)
          ⟨ℓ.integrable_comp hd.1, ℓ.integrable_comp hd.2⟩ ?_
        filter_upwards [hv] with t ht
        rw [curveVelocity_eq_deriv] at ht ⊢
        obtain ⟨hvt, -⟩ := (isFutureCausal_minkowskiTimeOrientation_iff (E := E) _).1 ht
        rw [minkowskiMetric_apply_eq_inner, ← minkowskiForm_apply, hℓ]
        refine isLorentzian_minkowskiForm.sqrt_mul_sqrt_le_neg_apply ?_
        rw [minkowskiForm_apply]
        nlinarith [real_inner_le_norm u.2 (deriv γ t).2,
          mul_le_mul hu hvt (norm_nonneg _) ((norm_nonneg _).trans hu)]
    _ = -minkowskiForm E u (γ b - γ a) := by
        rw [ℓ.intervalIntegral_comp_comm hd, hac.integral_deriv_eq_sub_of_finiteDimensional, hℓ]

/-- A future-directed causal curve in Minkowski space whose displacement `w = γ b - γ a` is null
or zero has length `0`. For `w = 0` compare with `u = (1, 0)`; otherwise compare with
`u = ((1 + δ) w₁, (1 - δ) w₂)`, for which `-η(u, u) = 4 δ w₁²` and `-η(u, w) = 2 δ w₁²`, so that
`L(γ)² ≤ δ w₁²` for every `δ > 0`. -/
private theorem lorentzianLength_le_zero_of_norm_snd_sub_eq
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b)
    (hw₁ : ‖(γ b - γ a).2‖ = (γ b - γ a).1) :
    lorentzianLength (minkowskiMetric E k) γ a b ≤ 0 := by
  set w := γ b - γ a with hw
  set L := lorentzianLength (minkowskiMetric E k) γ a b
  rcases (norm_nonneg w.2).eq_or_lt with h0 | hpos
  · -- `w = 0`: compare with `u = (1, 0)`.
    have key := sqrt_mul_lorentzianLength_le_of_isFutureCausalCurve h
      (u := ((1 : ℝ), (0 : E))) (by simp)
    have hw0 : w.1 = 0 := by rw [← hw₁, ← h0]
    simpa [← hw, hw0] using key
  · -- `w ≠ 0`: compare with `u = ((1 + δ) w₁, (1 - δ) w₂)` for `δ = L² / (2 w₁²)`.
    by_contra! hLpos
    have hw₁pos : 0 < w.1 := hw₁ ▸ hpos
    set δ := L ^ 2 / (2 * w.1 ^ 2) with hδ
    have hδpos : 0 < δ := by positivity
    have key := sqrt_mul_lorentzianLength_le_of_isFutureCausalCurve h
      (u := ((1 + δ) * w.1, (1 - δ) • w.2)) (by
        rw [norm_smul, Real.norm_eq_abs, hw₁]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hw₁pos.le)
    have huu : -minkowskiForm E ((1 + δ) * w.1, (1 - δ) • w.2) ((1 + δ) * w.1, (1 - δ) • w.2) =
        4 * δ * w.1 ^ 2 := by
      rw [minkowskiForm_apply_self, norm_smul, Real.norm_eq_abs]
      simp only [mul_pow, sq_abs, hw₁]
      ring
    have huw : -minkowskiForm E ((1 + δ) * w.1, (1 - δ) • w.2) w = 2 * δ * w.1 ^ 2 := by
      rw [minkowskiForm_apply, inner_smul_left, real_inner_self_eq_norm_sq, hw₁]
      simp only [conj_trivial]; ring
    rw [huu, ← hw, huw] at key
    -- Squaring gives `4 δ w₁² L² ≤ 4 δ² w₁⁴`, so `L² ≤ δ w₁² = L² / 2`.
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
      (lorentzianLength_nonneg _ γ h.lt.le)) key 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hδw : δ * w.1 ^ 2 = L ^ 2 / 2 := by
      rw [hδ]; field_simp
    nlinarith [mul_pos hδpos (pow_pos hw₁pos 2), pow_pos hLpos 2]

/-- **Straight segments maximize the Lorentzian length in Minkowski space**: a future-directed
causal curve `γ` on `[a, b]` is at most as long as the straight segment between its endpoints,
`L(γ) ≤ √(w₁² - ‖w₂‖²)` for `w = γ b - γ a`. This is the integral form of the reverse triangle
inequality. -/
theorem lorentzianLength_le_of_isFutureCausalCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurve γ a b) :
    lorentzianLength (minkowskiMetric E k) γ a b ≤
      √((γ b - γ a).1 ^ 2 - ‖(γ b - γ a).2‖ ^ 2) := by
  set w := γ b - γ a with hw
  have hcone : ‖w.2‖ ≤ w.1 := by
    simpa [w] using norm_snd_sub_le_of_isFutureCausalCurve_minkowskiTimeOrientation h
  have hnorm := norm_nonneg w.2
  rcases (sub_nonneg.2 (pow_le_pow_left₀ hnorm hcone 2)).eq_or_lt with hN | hN
  · -- A null or zero displacement: the length vanishes.
    rw [← hN, Real.sqrt_zero]
    exact lorentzianLength_le_zero_of_norm_snd_sub_eq h (by nlinarith)
  · -- A timelike displacement: compare with `u = w`, for which `-η(w, w) = w₁² - ‖w₂‖²`.
    have key := sqrt_mul_lorentzianLength_le_of_isFutureCausalCurve h hcone
    have hww : -minkowskiForm E w w = w.1 ^ 2 - ‖w.2‖ ^ 2 := by
      rw [minkowskiForm_apply_self]; ring
    rw [← hw, hww] at key
    exact le_of_mul_le_mul_left (key.trans_eq (Real.mul_self_sqrt hN.le).symm)
      (Real.sqrt_pos.2 hN)

end Maximality

/-! ### Checks in `ℝ^{1+1}` -/

/-- The null line `s ↦ (s, s)` has length `0`. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (s, s)) 0 1 = 0 := by
  have h : (fun s : ℝ ↦ (s, s)) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

/-- The segment `s ↦ (s, 0)` on `[0, 2]` has length `2`. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (s, 0)) 0 2 = 2 := by
  have h : (fun s : ℝ ↦ (s, (0 : ℝ))) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

/-- The same segment run through at speed `2`, `s ↦ (2 * s, 0)` on `[0, 1]`, has length `2` too. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (2 * s, 0)) 0 1 = 2 := by
  have h : (fun s : ℝ ↦ (2 * s, (0 : ℝ))) = fun s ↦ (0 : ℝ × ℝ) + s • ((2, 0) : ℝ × ℝ) := by
    ext s <;> simp [mul_comm]
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

end TauCeti.Manifold
