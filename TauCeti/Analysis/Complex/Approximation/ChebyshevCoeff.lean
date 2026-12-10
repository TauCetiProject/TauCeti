/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Chebyshev coefficients of functions analytic on a Bernstein ellipse

The Joukowski map `w ↦ (w + w⁻¹) / 2` sends the unit circle onto `[-1, 1]`, with
`e^{iθ} ↦ cos θ`, and the open annulus `ρ⁻¹ < ‖w‖ < ρ` into the Bernstein ellipse
`bernsteinEllipse ρ`. Under this substitution the Chebyshev series of `f` becomes the Laurent
series of `w ↦ f ((w + w⁻¹) / 2)`, which is symmetric under `w ↦ w⁻¹`: for `k ≥ 1` the
Chebyshev coefficient `a_k` is the sum of the Laurent coefficients of degrees `k` and `-k` on
the unit circle (`TauCeti.chebyshevCoeff_eq_circleLaurentCoeff_add`).

If `f` is complex differentiable and bounded by `M` on `bernsteinEllipse ρ`, `ρ > 1`, moving the
circle of integration to radius `s` or `s⁻¹`, `1 < s < ρ`, bounds each of these Laurent
coefficients by `M s⁻ᵏ`. Letting `s` tend to `ρ` gives the geometric decay
`‖a_k‖ ≤ 2 M ρ⁻ᵏ` for `k ≥ 1`, and `‖a₀‖ ≤ M`
(`TauCeti.norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse`). Summed over `k > n`,
these bounds control the error of Chebyshev projection and interpolation of analytic functions.

## Main results

* `TauCeti.chebyshevCoeff_eq_circleLaurentCoeff_add`: `a_k = c_k + c_{-k}` for `k ≥ 1`, where
  `c_n` are the Laurent coefficients of `w ↦ g (Re w)` on the unit circle.
* `TauCeti.norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse`: Trefethen's bound
  `‖a_k‖ ≤ c_k M ρ⁻ᵏ`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 3
  (Chebyshev series as Laurent series) and Theorem 8.1.
-/

public section

open Complex Set Metric Filter
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the unit circle, the Laurent coefficient of degree `n` of `w ↦ g (Re w)` is the mean of
`e^{-inθ} g (cos θ)` over `[0, 2π]`. -/
private theorem circleLaurentCoeff_re_eq_integral (g : ℝ → E) (n : ℤ) :
    circleLaurentCoeff (fun w ↦ g w.re) 0 1 n =
      (((2 * π)⁻¹ : ℝ) : ℂ) • ∫ θ in (0 : ℝ)..2 * π,
        circleMap 0 1 ((-n : ℤ) * θ) • g (Real.cos θ) := by
  rw [circleLaurentCoeff_def, circleIntegral_sub_zpow_sub_one_smul _ _ one_ne_zero, smul_smul]
  simp only [circleMap_zero_zpow, one_zpow, circleMap_zero_re, one_mul]
  congr 1
  push_cast
  field_simp [I_ne_zero]

/-- **Chebyshev coefficients as Laurent coefficients.** If `θ ↦ g (cos θ)` is integrable on
`[0, π]` (for instance, if `g` is continuous on `[-1, 1]`) and `k ≠ 0`, the Chebyshev
coefficient `a_k` of `g` is the sum of the Laurent coefficients of degrees `k` and `-k` of
`w ↦ g (Re w)` on the unit circle, on which `Re w = (w + w⁻¹) / 2`. -/
theorem chebyshevCoeff_eq_circleLaurentCoeff_add {g : ℝ → E}
    (hg : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) MeasureTheory.volume 0 π) {k : ℕ}
    (hk : k ≠ 0) :
    chebyshevCoeff g k =
      circleLaurentCoeff (fun w ↦ g w.re) 0 1 k + circleLaurentCoeff (fun w ↦ g w.re) 0 1 (-k) := by
  -- By the symmetry `cos (2π - θ) = cos θ`, `θ ↦ g (cos θ)` is integrable on `[π, 2π]` too.
  have hgπ : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) MeasureTheory.volume π (2 * π) := by
    have h := (hg.comp_sub_left (2 * π)).symm
    simp only [Real.cos_two_pi_sub, sub_zero, show 2 * π - π = π by ring] at h
    exact h
  have hg2 := hg.trans hgπ
  set φ : ℝ → E := fun θ ↦ Real.cos (k * θ) • g (Real.cos θ) with hφ
  have hcos : Continuous fun θ : ℝ ↦ Real.cos (k * θ) := by fun_prop
  -- `φ` is symmetric about `π`, so its integral over `[0, 2π]` is twice that over `[0, π]`.
  have hrefl : ∫ θ in (0 : ℝ)..2 * π, φ θ = (2 : ℝ) • ∫ θ in (0 : ℝ)..π, φ θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hg.continuousOn_smul hcos.continuousOn) (hgπ.continuousOn_smul hcos.continuousOn),
      two_smul]
    congr 1
    calc
      ∫ θ in π..2 * π, φ θ = ∫ θ in π..2 * π, φ (2 * π - θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ by
          simp only [hφ, Real.cos_two_pi_sub, mul_sub, Real.cos_nat_mul_two_pi_sub]
      _ = ∫ θ in (0 : ℝ)..π, φ θ := by
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
  -- The two characters `e^{∓ikθ}` add up to `2 cos kθ`.
  have hpt (θ : ℝ) :
      circleMap 0 1 ((-(k : ℤ) : ℤ) * θ) • g (Real.cos θ) +
        circleMap 0 1 ((-(-(k : ℤ)) : ℤ) * θ) • g (Real.cos θ) = (2 : ℝ) • φ θ := by
    rw [← add_smul, hφ, smul_smul, ← Complex.coe_smul]
    congr 1
    simp only [circleMap_zero, ofReal_one, one_mul]
    push_cast
    rw [Complex.two_cos]
    ring_nf
  have hint (n : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ circleMap 0 1 ((n : ℤ) * θ) • g (Real.cos θ)) MeasureTheory.volume 0 (2 * π) :=
    hg2.continuousOn_smul
      ((continuous_circleMap 0 1).comp (continuous_const.mul continuous_id)).continuousOn
  rw [circleLaurentCoeff_re_eq_integral, circleLaurentCoeff_re_eq_integral, ← smul_add,
    ← intervalIntegral.integral_add (hint _) (hint _)]
  simp only [hpt, intervalIntegral.integral_smul, hrefl, Complex.coe_smul, smul_smul,
    chebyshevCoeff_of_ne_zero g hk]
  congr 1
  field_simp

/-- If `f` is complex differentiable and bounded by `M` on `bernsteinEllipse ρ`, then each Laurent
coefficient of `w ↦ f ((w + w⁻¹) / 2)` on the unit circle obeys the Cauchy estimate on every
circle of radius `R ∈ (ρ⁻¹, ρ)`, since the Joukowski map sends the annulus between radii `1`
and `R` into the ellipse. -/
private theorem norm_circleLaurentCoeff_joukowski_le {f : ℂ → E} {ρ M R : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (hR₁ : ρ⁻¹ < R) (hR₂ : R < ρ) (n : ℤ) :
    ‖circleLaurentCoeff (fun w ↦ f ((w + w⁻¹) / 2)) 0 1 n‖ ≤ M * R ^ (-n) := by
  set F : ℂ → E := fun w ↦ f ((w + w⁻¹) / 2)
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hR₀ : 0 < R := (inv_pos.mpr (zero_lt_one.trans hρ)).trans hR₁
  have hmem (w : ℂ) (h₁ : ρ⁻¹ < ‖w‖) (h₂ : ‖w‖ < ρ) : DifferentiableAt ℂ F w ∧ ‖F w‖ ≤ M := by
    have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (zero_lt_one.trans hρ)).trans h₁)
    have hJ := (joukowski_mem_bernsteinEllipse_iff_of_ne_zero hρ.le hw).mpr ⟨h₁, h₂⟩
    exact ⟨(hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds hJ)).comp w
      ((differentiableAt_id.add (differentiableAt_inv hw)).div_const 2), hM _ hJ⟩
  -- Move the circle of integration across an annulus inside `ρ⁻¹ < ‖w‖ < ρ`.
  have hshift (r R' : ℝ) (hr : ρ⁻¹ < r) (hrR : r ≤ R') (hR' : R' < ρ) :
      circleLaurentCoeff F 0 R' n = circleLaurentCoeff F 0 r n := by
    have hA (w : ℂ) (hw : w ∈ closedBall 0 R' \ ball 0 r) : ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ := by
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hw
      exact ⟨hr.trans_le hw.2, hw.1.trans_lt hR'⟩
    refine circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      ((inv_pos.mpr (zero_lt_one.trans hρ)).trans hr) hrR countable_empty
      (fun w hw ↦ (hmem w (hA w hw).1 (hA w hw).2).1.continuousAt.continuousWithinAt)
      (fun w hw ↦ ?_) n
    have hw' : w ∈ closedBall 0 R' \ ball 0 r :=
      ⟨ball_subset_closedBall hw.1.1, fun h ↦ hw.1.2 (ball_subset_closedBall h)⟩
    exact (hmem w (hA w hw').1 (hA w hw').2).1
  have hcoeff : circleLaurentCoeff F 0 1 n = circleLaurentCoeff F 0 R n := by
    rcases le_total 1 R with h | h
    · exact (hshift 1 R hρinv h hR₂).symm
    · exact hshift R 1 hR₁ h hρ
  rw [hcoeff]
  exact norm_circleLaurentCoeff_le hR₀.le (fun w hw ↦ (hmem w
    (by rwa [mem_sphere_zero_iff_norm.mp hw]) (by rwa [mem_sphere_zero_iff_norm.mp hw])).2) n

/-- **Chebyshev coefficients of analytic functions** (Trefethen, Theorem 8.1). If `f` is complex
differentiable on the Bernstein ellipse `bernsteinEllipse ρ`, `ρ > 1`, and bounded there by `M`,
then the Chebyshev coefficients of its restriction to `[-1, 1]` satisfy `‖a₀‖ ≤ M` and
`‖a_k‖ ≤ 2 M ρ⁻ᵏ` for `k ≥ 1`. -/
theorem norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse {f : ℂ → E} {ρ M : ℝ}
    (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤ (if k = 0 then 1 else 2) * M / ρ ^ k := by
  have hIcc (x : ℝ) (hx : x ∈ Icc (-1) 1) := ofReal_mem_bernsteinEllipse_of_mem_Icc hρ hx
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using norm_chebyshevCoeff_le (fun x hx ↦ hM _ (hIcc x hx)) 0
  simp only [hk, ↓reduceIte]
  have hg : IntervalIntegrable (fun θ : ℝ ↦ f (Real.cos θ)) MeasureTheory.volume 0 π :=
    ((hf.continuousOn.comp continuous_ofReal.continuousOn hIcc).comp_continuous
      Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).intervalIntegrable _ _
  -- On the unit circle, `w ↦ f (Re w)` is the Joukowski pullback `w ↦ f ((w + w⁻¹) / 2)`.
  have hFre : EqOn (fun w : ℂ ↦ f (w.re : ℂ)) (fun w ↦ f ((w + w⁻¹) / 2)) (sphere 0 1) :=
    fun w hw ↦ by
      simp only [Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp hw), ← Complex.re_eq_add_conj]
  -- For `1 < s < ρ`, estimate the coefficients of degrees `k` and `-k` on the circles of radii
  -- `s` and `s⁻¹`.
  have key (s : ℝ) (hs : 1 < s) (hsρ : s < ρ) :
      ‖chebyshevCoeff (fun x : ℝ ↦ f x) k‖ ≤ 2 * M / s ^ k := by
    have hs₀ : 0 < s := zero_lt_one.trans hs
    rw [chebyshevCoeff_eq_circleLaurentCoeff_add hg hk, circleLaurentCoeff_congr zero_le_one hFre,
      circleLaurentCoeff_congr zero_le_one hFre]
    calc
      _ ≤ M * s ^ (-(k : ℤ)) + M * s⁻¹ ^ (-(-(k : ℤ))) :=
        (norm_add_le _ _).trans (add_le_add
          (norm_circleLaurentCoeff_joukowski_le hρ hf hM
            ((inv_lt_one_of_one_lt₀ hρ).trans hs) hsρ _)
          (norm_circleLaurentCoeff_joukowski_le hρ hf hM
            ((inv_lt_inv₀ (hs₀.trans hsρ) hs₀).mpr hsρ)
            ((inv_lt_one_of_one_lt₀ hs).trans hρ) _))
      _ = 2 * M / s ^ k := by
        rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
        ring
  have ht : Tendsto (fun s : ℝ ↦ 2 * M / s ^ k) (𝓝[<] ρ) (𝓝 (2 * M / ρ ^ k)) :=
    ((continuousAt_const.div (continuousAt_id.pow k)
      (pow_ne_zero _ (zero_lt_one.trans hρ).ne')).tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with s hs using key s hs.1 hs.2

end TauCeti
