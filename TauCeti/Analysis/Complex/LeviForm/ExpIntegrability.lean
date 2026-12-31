/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.PDE.GreenFunction.Representation.ExpIntegrability
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.HaarToSphere.Slice

/-!
# Exponential integrability of plurisubharmonic functions

A `C²` function `u` on an open subset of a complex normed space `E` is plurisubharmonic if its Levi
form `TauCeti.leviForm u z` is positive semidefinite at every point `z`. This file bounds the
integral of `e^{-αu}` over a ball, uniformly over the plurisubharmonic functions `u ≤ 0` on a larger
ball whose integral there is bounded below.

* If `u ≤ 0` on the sphere `sphere x₀ R` and `u(x₀) ≥ -A`, then for `r < R' < R` and
  `α A ≤ log (R / R')` the integral of `e^{-αu}` over `ball x₀ r` is at most
  `8 n r ^ (2n - 2) R'² μ(ball 0 1) (R / R') ^ ((R' + r) / (R' - r))`, where `n` is the dimension
  (`TauCeti.setLIntegral_exp_neg_mul_le_of_re_leviForm_nonneg`).
* For `r < R` there is a constant `C`, and for every `A` an exponent `α > 0`, such that every `C²`
  plurisubharmonic `u ≤ 0` on a ball `ball c R` with `∫_{ball c R} (-u) ≤ A` satisfies
  `∫_{ball c r} e^{-αu} ≤ C` (`TauCeti.exists_lintegral_exp_le_of_plurisubharmonic`). The exponent
  must depend on `A`: `c log ‖z‖²` with large `c` shows that it is at most a multiple of `1 / A`.

## The argument

The restriction of `u` to the complex line through `x₀` in the direction of a unit vector `ξ` has
Laplacian `4 Re (leviForm u z ξ ξ) ≥ 0` (`TauCeti.laplacian_comp_add_smul`) and value `u(x₀) ≥ -A`
at the centre. So the one-variable estimate
(`TauCeti.setLIntegral_exp_neg_mul_le_of_laplacian_nonneg`) bounds its integral over the disc of
radius `r`, uniformly in `ξ`, and polar coordinates along complex lines
(`TauCeti.setLIntegral_ball_eq_lintegral_toSphere_setLIntegral_ball`) integrate these bounds over
the unit sphere. For the second statement, the bound on the integral of `-u` provides a point `x₀`
near `c` at which `u` is not too negative.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., 1990,
  Chapter IV.
-/

public section

open MeasureTheory Metric Module Set
open scoped Laplacian Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Exponential integrability of plurisubharmonic functions, with a bound at the centre.** Let
`r < R' < R`, let `u` be `C²` at every point of the closed ball `closedBall x₀ R` of a nontrivial
complex normed space of dimension `n`, with positive semidefinite Levi form on the open ball,
`u ≤ 0` on the sphere `sphere x₀ R` and `u(x₀) ≥ -A`. Then for every `α` with
`α A ≤ log (R / R')`,

`∫_{ball x₀ r} e^{-α u} ≤ 8 n r ^ (2n - 2) R'² μ(ball 0 1) (R / R') ^ ((R' + r) / (R' - r))`.

For `E = ℂ` with Lebesgue measure this is
`TauCeti.setLIntegral_exp_neg_mul_le_of_laplacian_nonneg`. -/
theorem setLIntegral_exp_neg_mul_le_of_re_leviForm_nonneg [Nontrivial E] {u : E → ℝ} {x₀ : E}
    {r R' R A α : ℝ} (hrR' : r < R') (hR'R : R' < R)
    (hu : ∀ x ∈ closedBall x₀ R, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ ball x₀ R, ∀ v, 0 ≤ (leviForm u x v v).re) (hu0 : ∀ x ∈ sphere x₀ R, u x ≤ 0)
    (hA : -A ≤ u x₀) (hαA : α * A ≤ Real.log (R / R')) :
    ∫⁻ x in ball x₀ r, ENNReal.ofReal (Real.exp (-α * u x)) ∂μ ≤
      ENNReal.ofReal (8 * finrank ℂ E * r ^ (2 * finrank ℂ E - 2) * R' ^ 2 * μ.real (ball 0 1) *
        (R / R') ^ ((R' + r) / (R' - r))) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hR' : 0 < R' := hr.trans hrR'
  have hR : 0 < R := hR'.trans hR'R
  set K := 8 * π * R' ^ 2 * (R / R') ^ ((R' + r) / (R' - r)) with hK
  have : 0 ≤ K := by positivity
  have hm : Measurable
      ((ball x₀ r).indicator fun x ↦ ENNReal.ofReal (Real.exp (-α * u x))) :=
    ContinuousOn.measurable_indicator (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul fun x hx ↦
        (hu x (ball_subset_closedBall (ball_subset_ball
          (hrR'.trans hR'R).le hx))).continuousAt.continuousWithinAt))) measurableSet_ball
  -- The one-variable estimate on the slice in the direction of a unit vector `ξ`.
  have hslice (ξ : sphere (0 : E) 1) :
      ∫⁻ t in ball (0 : ℂ) r, ENNReal.ofReal (‖t‖ ^ (2 * finrank ℂ E - 2)) *
        ENNReal.ofReal (Real.exp (-α * u (x₀ + t • (ξ : E)))) ≤
      ENNReal.ofReal (r ^ (2 * finrank ℂ E - 2) * K) := by
    have hdist (t : ℂ) : dist (x₀ + t • (ξ : E)) x₀ = dist t 0 := by simp [norm_smul]
    have hd (t : ℂ) (ht : t ∈ closedBall 0 R) : ContDiffAt ℝ 2 u (x₀ + t • (ξ : E)) :=
      hu _ (by rwa [mem_closedBall, hdist])
    have hone := setLIntegral_exp_neg_mul_le_of_laplacian_nonneg (c := 0) (A := A) (α := α)
      (v := fun t : ℂ ↦ u (x₀ + t • (ξ : E))) hrR' hR'R
      (fun t ht ↦ (hd t ht).comp t (by fun_prop))
      (fun t ht ↦ by
        rw [laplacian_comp_add_smul (hd t (ball_subset_closedBall ht))]
        exact mul_nonneg zero_le_four (hL _ (by rwa [mem_ball, hdist]) _))
      (fun t ht ↦ hu0 _ (by rwa [mem_sphere, hdist])) (by simpa using hA) hαA
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right hone _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht ↦ ?_
    gcongr
    exact (mem_ball_zero_iff.1 ht).le
  calc ∫⁻ x in ball x₀ r, ENNReal.ofReal (Real.exp (-α * u x)) ∂μ
      ≤ (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ _ : sphere (0 : E) 1,
          ENNReal.ofReal (r ^ (2 * finrank ℂ E - 2) * K) ∂μ.toSphere := by
        rw [setLIntegral_ball_eq_lintegral_toSphere_setLIntegral_ball hm]
        gcongr with ξ
        exact hslice ξ
    _ = ENNReal.ofReal ((2 * π)⁻¹ * (r ^ (2 * finrank ℂ E - 2) * K *
          (2 * finrank ℂ E * μ.real (ball 0 1)))) := by
        rw [lintegral_const, ← ofReal_measureReal, Measure.toSphere_real_apply_univ,
          finrank_real_of_complex, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
    _ = _ := by
        rw [hK]
        congr 1
        field_simp

/-- A function whose negative part has integral at most `A` over a ball is at least
`-(A / μ(ball c r))` somewhere in that ball. -/
private theorem exists_mem_ball_neg_div_le {u : E → ℝ} {c : E} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hu : ContinuousOn u (ball c r))
    (hint : ∫⁻ x in ball c r, ENNReal.ofReal (-u x) ∂μ ≤ ENNReal.ofReal A) :
    ∃ x ∈ ball c r, -(A / μ.real (ball c r)) ≤ u x := by
  have hpos : 0 < μ.real (ball c r) := ENNReal.toReal_pos (measure_ball_pos μ c hr).ne' measure_ball_lt_top.ne
  obtain ⟨x, hx, hle⟩ := exists_le_setLAverage (μ := μ) (measure_ball_pos μ c hr).ne'
    measure_ball_lt_top.ne
    (ENNReal.continuous_ofReal.comp_continuousOn hu.neg |>.aemeasurable measurableSet_ball)
  refine ⟨x, hx, neg_le.1 ?_⟩
  rw [setLAverage_eq, ← ofReal_measureReal] at hle
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hle.trans ?_)
  rw [ENNReal.ofReal_div_of_pos hpos]
  gcongr
  exact hint

/-- **Local exponential integrability of plurisubharmonic functions.** On a finite-dimensional
complex normed space with an additive Haar measure `μ`, let `r < R`. There is a constant `C`, and
for every `A` an exponent `α > 0`, such that on every ball `ball c R`, every `C²` function `u ≤ 0`
with positive semidefinite Levi form and `∫_{ball c R} (-u) ≤ A` satisfies
`∫_{ball c r} e^{-α u} ≤ C`. The constant `C` depends neither on `A` nor on the centre `c`; the
exponent `α` does not depend on `c`. -/
theorem exists_lintegral_exp_le_of_plurisubharmonic (μ : Measure E) [μ.IsAddHaarMeasure] {r R : ℝ}
    (hrR : r < R) :
    ∃ C : ℝ, ∀ A : ℝ, ∃ α : ℝ, 0 < α ∧ ∀ (c : E) (u : E → ℝ), ContDiffOn ℝ 2 u (ball c R) →
      (∀ z ∈ ball c R, ∀ v, 0 ≤ (leviForm u z v v).re) → (∀ z ∈ ball c R, u z ≤ 0) →
      ∫⁻ z in ball c R, ENNReal.ofReal (-u z) ∂μ ≤ ENNReal.ofReal A →
      ∫⁻ z in ball c r, ENNReal.ofReal (Real.exp (-α * u z)) ∂μ ≤ ENNReal.ofReal C := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, fun _ ↦ ⟨1, one_pos, fun c u _ _ _ _ ↦ by simp [ball_eq_empty.2 hr]⟩⟩
  -- The radii `r < r + δ < r + 2δ < r + 3δ < R` with `R = r + 4δ`.
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ R = r + 4 * δ := ⟨(R - r) / 4, by linarith, by ring⟩
  set q := (r + 3 * δ) / (r + 2 * δ)
  have hq : 0 < Real.log q := Real.log_pos ((one_lt_div (by positivity)).2 (by linarith))
  have hm : 0 < μ.real (ball (0 : E) δ) := ENNReal.toReal_pos (measure_ball_pos μ 0 hδ).ne' measure_ball_lt_top.ne
  -- For `A' = max A 1`, the exponent `α = log q / (A' / μ (ball 0 δ))` works at every point `x₀`
  -- of `ball c δ` with `u x₀ ≥ -(A' / μ (ball 0 δ))`, and there is such a point.
  have hα (A : ℝ) : 0 < Real.log q / (max A 1 / μ.real (ball (0 : E) δ)) := by positivity
  have hαA (A : ℝ) : Real.log q / (max A 1 / μ.real (ball (0 : E) δ)) *
      (max A 1 / μ.real (ball (0 : E) δ)) = Real.log q := div_mul_cancel₀ _ (by positivity)
  have hpt (A : ℝ) (c : E) (u : E → ℝ) (hu : ContDiffOn ℝ 2 u (ball c (r + 4 * δ)))
      (hint : ∫⁻ z in ball c (r + 4 * δ), ENNReal.ofReal (-u z) ∂μ ≤ ENNReal.ofReal A) :
      ∃ x ∈ ball c δ, -(max A 1 / μ.real (ball (0 : E) δ)) ≤ u x := by
    have hsub : ball c δ ⊆ ball c (r + 4 * δ) := ball_subset_ball (by linarith)
    simpa only [Measure.real, Measure.addHaar_ball_center μ c] using
      exists_mem_ball_neg_div_le hδ (by positivity) (hu.continuousOn.mono hsub)
        ((lintegral_mono_set hsub).trans (hint.trans (ENNReal.ofReal_le_ofReal (le_max_left A 1))))
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the trivial space `u` is the constant `u x₀`.
    refine ⟨q * μ.real (ball (0 : E) r), fun A ↦ ⟨_, hα A, fun c u hu _ _ hint ↦ ?_⟩⟩
    obtain ⟨x₀, -, hx₀⟩ := hpt A c u hu hint
    have hq0 : 0 < q := by positivity
    calc ∫⁻ z in ball c r, ENNReal.ofReal
          (Real.exp (-(Real.log q / (max A 1 / μ.real (ball (0 : E) δ))) * u z)) ∂μ
        ≤ ∫⁻ _ in ball c r, ENNReal.ofReal q ∂μ := by
          refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
          rw [Subsingleton.elim z x₀, ← Real.le_log_iff_exp_le hq0]
          nlinarith [hα A, hαA A]
      _ = ENNReal.ofReal (q * μ.real (ball (0 : E) r)) := by
          rw [setLIntegral_const, Subsingleton.elim c 0, ← ofReal_measureReal,
            ← ENNReal.ofReal_mul hq0.le]
  · refine ⟨8 * finrank ℂ E * (r + δ) ^ (2 * finrank ℂ E - 2) * (r + 2 * δ) ^ 2 *
      μ.real (ball 0 1) * q ^ ((r + 2 * δ + (r + δ)) / (r + 2 * δ - (r + δ))),
      fun A ↦ ⟨_, hα A, fun c u hu hL hu0 hint ↦ ?_⟩⟩
    obtain ⟨x₀, hx₀, hAx₀⟩ := hpt A c u hu hint
    have hsub : closedBall x₀ (r + 3 * δ) ⊆ ball c (r + 4 * δ) :=
      closedBall_subset_ball' (by linarith [mem_ball.1 hx₀])
    refine (lintegral_mono_set (ball_subset_ball' ?_ : ball c r ⊆ ball x₀ (r + δ))).trans
      (setLIntegral_exp_neg_mul_le_of_re_leviForm_nonneg (R' := r + 2 * δ) (R := r + 3 * δ)
        (by linarith) (by linarith)
        (fun x hx ↦ hu.contDiffAt (isOpen_ball.mem_nhds (hsub hx)))
        (fun x hx ↦ hL x (hsub (ball_subset_closedBall hx)))
        (fun x hx ↦ hu0 x (hsub (sphere_subset_closedBall hx))) hAx₀ (hαA A).le)
    linarith [mem_ball'.1 hx₀]

end TauCeti
