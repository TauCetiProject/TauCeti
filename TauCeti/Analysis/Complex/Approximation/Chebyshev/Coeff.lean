/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import TauCeti.Analysis.Complex.Laurent.Darboux
import TauCeti.Analysis.Fourier.FourierCoeffOn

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

* `TauCeti.chebyshevCoeff_eq_circleLaurentCoeff_add`: `a_k = b_k + b_{-k}` for `k ≥ 1`, where
  `b_n` are the Laurent coefficients of `w ↦ g (Re w)` on the unit circle.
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

/-- **Chebyshev coefficients as Laurent coefficients.** If `θ ↦ g (cos θ)` is integrable on
`[0, π]` (for instance, if `g` is continuous on `[-1, 1]`) and `k ≠ 0`, the Chebyshev
coefficient `a_k` of `g` is the sum of the Laurent coefficients of degrees `k` and `-k` of
`w ↦ g (Re w)` on the unit circle, on which `Re w = (w + w⁻¹) / 2`. -/
theorem chebyshevCoeff_eq_circleLaurentCoeff_add {g : ℝ → E}
    (hg : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) MeasureTheory.volume 0 π) {k : ℕ}
    (hk : k ≠ 0) :
    chebyshevCoeff g k =
      circleLaurentCoeff (fun w ↦ g w.re) 0 1 k + circleLaurentCoeff (fun w ↦ g w.re) 0 1 (-k) := by
  have h (n : ℤ) : circleLaurentCoeff (fun w ↦ g w.re) 0 1 n =
      π⁻¹ • ∫ θ in (0 : ℝ)..π, Real.cos (n * θ) • g (Real.cos θ) := by
    rw [← hg.fourierCoeffOn_comp_cos]
    simpa only [one_zpow, one_smul, circleMap_zero_re, one_mul] using
      zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn (fun w ↦ g w.re) 0 one_ne_zero n
  rw [chebyshevCoeff_of_ne_zero g hk, h, h]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, ← add_smul]
  congr 1
  ring

/-- If `f` is complex differentiable and bounded by `M` on `bernsteinEllipse ρ`, then each Laurent
coefficient of `w ↦ f ((w + w⁻¹) / 2)` on the unit circle obeys the Cauchy estimate on every
circle of radius `R ∈ (ρ⁻¹, ρ)`, since the Joukowski map sends the annulus between radii `1`
and `R` into the ellipse. -/
private theorem norm_circleLaurentCoeff_joukowski_le {f : ℂ → E} {ρ M R : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    (hR₁ : ρ⁻¹ < R) (hR₂ : R < ρ) (n : ℤ) :
    ‖circleLaurentCoeff (fun w ↦ f ((w + w⁻¹) / 2)) 0 1 n‖ ≤ M * R ^ (-n) := by
  set F : ℂ → E := fun w ↦ f ((w + w⁻¹) / 2)
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hR₀ : 0 < R := (inv_pos.mpr hρ₀).trans hR₁
  have hmem (w : ℂ) (h₁ : ρ⁻¹ < ‖w‖) (h₂ : ‖w‖ < ρ) : DifferentiableAt ℂ F w ∧ ‖F w‖ ≤ M := by
    have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hρ₀).trans h₁)
    have hJ := (joukowski_mem_bernsteinEllipse_iff_of_ne_zero hρ.le hw).mpr ⟨h₁, h₂⟩
    exact ⟨(hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds hJ)).comp w
      ((differentiableAt_id.add (differentiableAt_inv hw)).div_const 2), hM _ hJ⟩
  -- Move the circle of integration within the annulus `ρ⁻¹ < ‖w‖ < ρ`.
  have hA (w : ℂ) (hw : w ∈ eball (0 : ℂ) (ENNReal.ofReal ρ) \ closedBall 0 ρ⁻¹) :
      ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ := by
    simp only [Set.mem_sdiff, mem_eball, edist_dist, dist_zero_right, mem_closedBall_zero_iff,
      not_le, ENNReal.ofReal_lt_ofReal_iff hρ₀] at hw
    exact hw.symm
  have hcoeff : circleLaurentCoeff F 0 1 n = circleLaurentCoeff F 0 R n :=
    circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
      (inv_nonneg.2 hρ₀.le) hρinv hR₁ ((ENNReal.ofReal_lt_ofReal_iff hρ₀).2 hρ)
      ((ENNReal.ofReal_lt_ofReal_iff hρ₀).2 hR₂) countable_empty
      (fun w hw ↦ (hmem w (hA w hw).1 (hA w hw).2).1.continuousAt.continuousWithinAt)
      (fun w hw ↦ (hmem w (hA w hw.1).1 (hA w hw.1).2).1) n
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
    ((continuousOn_ofReal_of_differentiableOn_bernsteinEllipse hρ hf).comp_continuous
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
