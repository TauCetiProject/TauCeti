/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ScalarEquation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential decay of the curvature of a plane vortex

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has connection
`a = i (b₁ ds + b₂ dt)`, curvature `F_a = i (∂₁ b₂ - ∂₂ b₁) ds ∧ dt` and section
`α = 2 (p + i q)`, so `|α|² = 4 (p² + q²)`. The curvature equation of a vortex reads
`∂₁ b₂ - ∂₂ b₁ = -(1 - |α|²) / 8`, so the curvature is controlled by the modulus defect
`1 - |α|²`.

For a vortex on the whole plane with `|α| → 1` at infinity, the modulus defect decays
exponentially at every rate `c < 1 / 2`: there is `K` with `1 - |α(z)|² ≤ K exp (-c |z|)`. Here
`1 / 2` is the mass of the vacuum, the square root of the constant `1 / 4` in
`L₀* L₀ = -Δ + 1 / 4` (`TauCeti.Vortex.temperedVacuumAdjoint_temperedVacuumOperator`). The proof
applies the exterior comparison principle `TauCeti.le_mul_exp_of_sq_mul_le_laplacian` to
`u = -log |α|²`: off the zeros of `α` the scalar equation
`Δ log |α|² = (|α|² - 1) / 4` (`TauCeti.Vortex.laplacian_log_normSq_of_equation_eq_zero`) gives
`Δ u = (1 - |α|²) / 4 ≥ (|α|² / 4) u`, and `|α|² / 4 ≥ c²` outside a large disc. Since
`0 ≤ 1 - |α|² ≤ u`, the bound passes to the modulus defect, hence to the curvature, which is
therefore integrable for every additive Haar measure on the plane. This is the curvature
integrability needed to state the flux identity `(2π)⁻¹ ∫ i F_a = m`.

The same subsolution property gives a local estimate, uniform over all vortices. Where
`|α|² ≥ 4 c²` on a disc of radius `R` about `z`, with `0 < c ≤ 1 / 2`, the defect `-log |α|²` is
at most `log (1 / (4 c²))` and satisfies `c² u ≤ Δ u`, so the interior comparison principle
`TauCeti.le_two_mul_mul_exp_of_mul_le_laplacian` bounds it at the centre: for every `0 ≤ k < c`,

`1 - |α(z)|² ≤ -log |α(z)|² ≤ 2 log (1 / (4 c²)) exp (-k (R - 2 c / (c² - k²)))`.

The constant depends only on `c` and `k`, not on the vortex, its degree or the position of its
zeros. So, deep inside a region where `|α|` stays away from zero, for instance between widely
separated clusters of zeros, a vortex is exponentially close to the vacuum, and so is its
curvature.

## Main results

* `TauCeti.Vortex.one_sub_normSq_le_neg_log_mul_exp`: if `|α|² ≥ σ ≥ 4 c²` outside the disc of
  radius `R`, then `1 - |α(z)|² ≤ -log σ · exp (-c (|z| - R))` there.
* `TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp`: `1 - |α|² ≤ K exp (-c |z|)` for every
  `c < 1 / 2`.
* `TauCeti.Vortex.exists_abs_curvature_le_mul_exp`: the same bound for the curvature coefficient
  `∂₁ b₂ - ∂₂ b₁`.
* `TauCeti.Vortex.isBigO_norm_pow_mul_one_sub_normSq`: the modulus defect beats every polynomial
  weight.
* `TauCeti.Vortex.integrable_one_sub_normSq_smul_of_isBigO`,
  `TauCeti.Vortex.integrable_one_sub_normSq`, `TauCeti.Vortex.integrable_curvature`: the modulus
  defect against a polynomially bounded continuous weight, the modulus defect itself and the
  curvature are integrable.
* `TauCeti.Vortex.neg_log_normSq_le_mul_exp_of_forall_le_normSq`,
  `TauCeti.Vortex.one_sub_normSq_le_mul_exp_of_forall_le_normSq`,
  `TauCeti.Vortex.abs_curvature_le_mul_exp_of_forall_le_normSq`: where `|α|² ≥ 4 c²` on a disc of
  radius `R`, the logarithmic defect, the modulus defect and the curvature at its centre are at
  most constant multiples of `exp (-k R)` for every `k < c`, with constants depending only on `c`
  and `k`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Asymptotics Complex Filter Metric MeasureTheory Topology InnerProductSpace Laplacian

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- At a point where `4 c² ≤ |α|² ≤ 1` and `α ≠ 0`, the logarithmic modulus defect
`u = -log |α|²` of a vortex satisfies `c² u ≤ Δ u`: the scalar equation gives
`Δ u = (1 - |α|²) / 4`, and `|α|² u ≤ 1 - |α|²`. -/
private theorem sq_mul_neg_log_normSq_le_laplacian
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) {c : ℝ} {z : ℂ} (hc : 4 * c ^ 2 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2))
    (hpos : 0 < 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (hle : 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1) :
    c ^ 2 * -Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2)) ≤
      Δ (fun w ↦ -Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2))) z := by
  set t := 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hα : x z 2 ^ 2 + x z 3 ^ 2 ≠ 0 := fun h ↦ by simp [t, h] at hpos
  have hΔ : Δ (fun w ↦ -Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2))) z = (1 - t) / 4 := by
    rw [← Pi.neg_def, congrFun laplacian_neg z,
      Pi.neg_apply, laplacian_log_normSq_of_equation_eq_zero hp.contDiffAt hq.contDiffAt hα
        (Eventually.of_forall hsol)]
    ring
  have hu₀ : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  -- `t (-log t) ≤ 1 - t`, from `1 - t⁻¹ ≤ log t`.
  have hut : t * -Real.log t ≤ 1 - t := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h
    linarith
  have : c ^ 2 * -Real.log t ≤ t / 4 * -Real.log t :=
    mul_le_mul_of_nonneg_right (by linarith) hu₀
  rw [hΔ]
  linarith

/-- **Exponential decay from a lower bound on the modulus.** Let `x` be a vortex on the whole plane
whose section satisfies `|α| → 1` at infinity, and suppose `|α|² ≥ σ` on `‖z‖ ≥ R`, where `R > 0`,
`σ > 0` and `4 c² ≤ σ` for a rate `c ≥ 0`. Then on `‖z‖ ≥ R`,

`1 - |α(z)|² ≤ -log σ · exp (-c (‖z‖ - R))`.

The constant depends only on `σ`, `R` and `c`, not on the vortex. -/
theorem one_sub_normSq_le_neg_log_mul_exp
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {R c σ : ℝ}
    (hR : 0 < R) (hc₀ : 0 ≤ c) (hσ : 0 < σ) (hcσ : 4 * c ^ 2 ≤ σ)
    (hs : ∀ z, R ≤ ‖z‖ → σ ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) {z : ℂ} (hz : R ≤ ‖z‖) :
    1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ -Real.log σ * Real.exp (-(c * (‖z‖ - R))) := by
  set s : ℂ → ℝ := fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hs₁ : ∀ z, s z ≤ 1 := normSq_le_one_of_tendsto hp hq hsol hlim
  have hscd : ContDiff ℝ 2 s := contDiff_normSq hp hq
  have hpos : ∀ z, R ≤ ‖z‖ → 0 < s z := fun z hz ↦ hσ.trans_le (hs z hz)
  -- The logarithmic defect `u = -log |α|²` is a subsolution of `-Δ + c²` outside the disc.
  set u : ℂ → ℝ := fun z ↦ -Real.log (s z) with hu
  have hucont : ContinuousOn u {z | R ≤ ‖z‖} := fun z hz ↦
    (hscd.continuous.continuousAt.log (hpos z hz).ne').neg.continuousWithinAt
  have hucd : ∀ z, R < ‖z‖ → ContDiffAt ℝ 2 u z := fun z hz ↦
    (hscd.contDiffAt.log (hpos z hz.le).ne').neg
  have hsub : ∀ z, R < ‖z‖ → c ^ 2 * u z ≤ Δ u z := fun z hz ↦
    sq_mul_neg_log_normSq_le_laplacian hp hq hsol (hcσ.trans (hs z hz.le)) (hpos z hz.le) (hs₁ z)
  have hulim : Tendsto u (cocompact ℂ) (𝓝 0) := by
    simpa [hu] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).neg
  -- On the circle of radius `R`, `u ≤ -log σ`, which is nonnegative since `σ ≤ |α|² ≤ 1`.
  have hbdry : ∀ w, ‖w‖ = R → u w ≤ -Real.log σ := fun w hw ↦
    neg_le_neg (Real.log_le_log hσ (hs w hw.ge))
  have hM : 0 ≤ -Real.log σ := neg_nonneg.2 (Real.log_nonpos hσ.le ((hs z hz).trans (hs₁ z)))
  calc 1 - s z ≤ u z := by linarith [Real.log_le_sub_one_of_pos (hpos z hz)]
    _ ≤ -Real.log σ * Real.exp (-(c * (‖z‖ - R))) :=
      TauCeti.le_mul_exp_of_sq_mul_le_laplacian hR hc₀ hM hucont hucd hsub hbdry hulim hz

/-- The case `0 ≤ c` of `exists_one_sub_normSq_le_mul_exp`, with a nonnegative constant. -/
private theorem exists_one_sub_normSq_le_mul_exp_of_nonneg
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, 0 ≤ K ∧ ∀ z, 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ K * Real.exp (-(c * ‖z‖)) := by
  -- Outside a disc of radius `R`, `|α|² ≥ σ = (1 + 4 c²) / 2`, which exceeds `4 c²`.
  set σ : ℝ := (1 + 4 * c ^ 2) / 2
  have hσ1 : σ < 1 := by simp only [σ]; nlinarith
  obtain ⟨R₀, -, hR₀⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (cobounded_eq_cocompact (α := ℂ) ▸ hlim.eventually (lt_mem_nhds hσ1))
  set R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hdecay : ∀ z, R ≤ ‖z‖ →
      1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ -Real.log σ * Real.exp (-(c * (‖z‖ - R))) :=
    fun z hz ↦ one_sub_normSq_le_neg_log_mul_exp hp hq hsol hlim hR hc₀ (by positivity)
      (by simp only [σ]; nlinarith) (fun w hw ↦ (hR₀ ((le_max_left _ _).trans hw)).le) hz
  -- Extend the bound to the whole plane.
  obtain ⟨K, hK⟩ := exists_forall_le_mul_exp_of_eventually_le
    (continuous_const.sub (contDiff_normSq hp hq).continuous)
    (K := -Real.log σ * Real.exp (c * R)) (by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with z hz
      rw [mul_assoc, ← exp_neg_mul_sub]
      exact hdecay z hz)
  exact ⟨max K 0, le_max_right _ _, fun z ↦ (hK z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

/-- **Exponential decay of the modulus defect of a plane vortex.** A vortex on the whole plane
whose section satisfies `|α| → 1` at infinity has `1 - |α(z)|² ≤ K exp (-c |z|)` for every rate
`c < 1 / 2`, with a constant `K` depending on `c`. -/
theorem exists_one_sub_normSq_le_mul_exp
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K, ∀ z, 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ K * Real.exp (-(c * ‖z‖)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_nonneg hp hq hsol hlim
    (le_max_right c 0) (max_lt hc (by norm_num))
  refine ⟨K, fun z ↦ (hK z).trans (mul_le_mul_of_nonneg_left ?_ hK₀)⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _)))

/-- **Exponential decay of the curvature of a plane vortex.** A vortex on the whole plane whose
section satisfies `|α| → 1` at infinity has curvature coefficient bounded by `K exp (-c |z|)` for
every rate `c < 1 / 2`. -/
theorem exists_abs_curvature_le_mul_exp
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K, ∀ z, |fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I| ≤
      K * Real.exp (-(c * ‖z‖)) := by
  obtain ⟨K, hK⟩ := exists_one_sub_normSq_le_mul_exp hp hq hsol hlim hc
  refine ⟨K / 8, fun z ↦ ?_⟩
  have h₀ : 0 ≤ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
    linarith [normSq_le_one_of_tendsto hp hq hsol hlim z]
  rw [curvature_eq_of_equation_eq_zero (hsol z), abs_neg, abs_of_nonneg (by linarith)]
  linarith [hK z]

/-- **A vortex is exponentially close to the vacuum deep inside the region `|α| ≥ 2 c`.** Let `x`
be a vortex on the whole plane whose section satisfies `|α| → 1` at infinity, and let `0 ≤ k < c`.
If `|α|² ≥ 4 c²` on the closed disc of radius `R ≥ 0` about `z`, then at its centre

`-log |α(z)|² ≤ 2 log (1 / (4 c²)) exp (-k (R - 2 c / (c² - k²)))`.

The constant depends only on `c` and `k`. -/
theorem neg_log_normSq_le_mul_exp_of_forall_le_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c k R : ℝ}
    (hk : 0 ≤ k) (hkc : k < c) (hR : 0 ≤ R) {z : ℂ}
    (hball : ∀ w ∈ closedBall z R, 4 * c ^ 2 ≤ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) :
    -Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2)) ≤
      2 * -Real.log (4 * c ^ 2) * Real.exp (-(k * (R - 2 * c / (c ^ 2 - k ^ 2)))) := by
  set s : ℂ → ℝ := fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hs₁ : ∀ z, s z ≤ 1 := normSq_le_one_of_tendsto hp hq hsol hlim
  have hscd : ContDiff ℝ 2 s := contDiff_normSq hp hq
  have hc4 : 0 < 4 * c ^ 2 := by
    have : 0 < c := hk.trans_lt hkc
    positivity
  have hpos : ∀ w ∈ closedBall z R, 0 < s w := fun w hw ↦ hc4.trans_le (hball w hw)
  -- On the disc the logarithmic defect `u = -log |α|²` is at most `M = -log (4 c²) ≥ 0`.
  have hM : 0 ≤ -Real.log (4 * c ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos hc4.le ((hball z (mem_closedBall_self hR)).trans (hs₁ z)))
  have hle := TauCeti.le_two_mul_mul_exp_of_mul_le_laplacian (u := fun w ↦ -Real.log (s w))
    (V := fun _ ↦ c ^ 2) hR hk hkc hM
    (fun w hw ↦ (hscd.continuous.continuousAt.log (hpos w hw).ne').neg.continuousWithinAt)
    (fun w hw ↦ (hscd.contDiffAt.log (hpos w (ball_subset_closedBall hw)).ne').neg)
    (fun _ _ ↦ le_rfl)
    (fun w hw ↦ sq_mul_neg_log_normSq_le_laplacian hp hq hsol
      (hball w (ball_subset_closedBall hw)) (hpos w (ball_subset_closedBall hw)) (hs₁ w))
    (fun w hw ↦ neg_le_neg (Real.log_le_log hc4 (hball w (sphere_subset_closedBall hw))))
  simpa [Complex.finrank_real_complex] using hle

/-- **The modulus defect of a vortex is exponentially small deep inside the region `|α| ≥ 2 c`.**
Let `x` be a vortex on the whole plane whose section satisfies `|α| → 1` at infinity, and let
`0 ≤ k < c`. If `|α|² ≥ 4 c²` on the closed disc of radius `R ≥ 0` about `z`, then

`1 - |α(z)|² ≤ 2 log (1 / (4 c²)) exp (-k (R - 2 c / (c² - k²)))`. -/
theorem one_sub_normSq_le_mul_exp_of_forall_le_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c k R : ℝ}
    (hk : 0 ≤ k) (hkc : k < c) (hR : 0 ≤ R) {z : ℂ}
    (hball : ∀ w ∈ closedBall z R, 4 * c ^ 2 ≤ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) :
    1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤
      2 * -Real.log (4 * c ^ 2) * Real.exp (-(k * (R - 2 * c / (c ^ 2 - k ^ 2)))) := by
  have hc4 : 0 < 4 * c ^ 2 := by
    have : 0 < c := hk.trans_lt hkc
    positivity
  have hpos := hc4.trans_le (hball z (mem_closedBall_self hR))
  linarith [Real.log_le_sub_one_of_pos hpos,
    neg_log_normSq_le_mul_exp_of_forall_le_normSq hp hq hsol hlim hk hkc hR hball]

/-- **The curvature of a vortex is exponentially small deep inside the region `|α| ≥ 2 c`.** Let
`x` be a vortex on the whole plane whose section satisfies `|α| → 1` at infinity, and let
`0 ≤ k < c`. If `|α|² ≥ 4 c²` on the closed disc of radius `R ≥ 0` about `z`, then the curvature
coefficient `∂₁ b₂ - ∂₂ b₁` at `z` is at most
`log (1 / (4 c²)) exp (-k (R - 2 c / (c² - k²))) / 4` in absolute value. -/
theorem abs_curvature_le_mul_exp_of_forall_le_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c k R : ℝ}
    (hk : 0 ≤ k) (hkc : k < c) (hR : 0 ≤ R) {z : ℂ}
    (hball : ∀ w ∈ closedBall z R, 4 * c ^ 2 ≤ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) :
    |fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I| ≤
      -Real.log (4 * c ^ 2) * Real.exp (-(k * (R - 2 * c / (c ^ 2 - k ^ 2)))) / 4 := by
  have h₀ : 0 ≤ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
    linarith [normSq_le_one_of_tendsto hp hq hsol hlim z]
  rw [curvature_eq_of_equation_eq_zero (hsol z), abs_neg, abs_of_nonneg (by linarith)]
  linarith [one_sub_normSq_le_mul_exp_of_forall_le_normSq hp hq hsol hlim hk hkc hR hball]

/-- The modulus defect `1 - |α|²` of a vortex beats every polynomial weight: `‖z‖ʲ (1 - |α|²)` is
`O(exp (-‖z‖ / 8))` at infinity. -/
theorem isBigO_norm_pow_mul_one_sub_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (j : ℕ) :
    (fun z ↦ ‖z‖ ^ j * (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2))) =O[cocompact ℂ]
      fun z ↦ Real.exp (-(1 / 8 * ‖z‖)) := by
  obtain ⟨K₀, hK₀⟩ := exists_one_sub_normSq_le_mul_exp hp hq hsol hlim
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hdef : (fun z ↦ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) =O[cocompact ℂ]
      fun z ↦ Real.exp (-(1 / 4 * ‖z‖)) := by
    refine .of_bound K₀ (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (normSq_le_one_of_tendsto hp hq hsol hlim z)),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hK₀ z
  rw [← cobounded_eq_cocompact] at hdef ⊢
  simpa only [smul_eq_mul] using
    isBigO_norm_pow_smul_of_isBigO_exp_neg_mul_norm j (by norm_num : (1 / 8 : ℝ) < 1 / 4) hdef

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure]

/-- **Integrability of polynomial moments of the modulus defect.** For a `C²` vortex on the whole
plane whose section satisfies `|α| → 1` at infinity, the modulus defect `1 - |α|²` against a
continuous weight `g` with `g = O(‖z‖ᵏ)` at infinity is integrable. -/
theorem integrable_one_sub_normSq_smul_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {g : ℂ → E}
    (hg : Continuous g) {k : ℕ} (hgk : g =O[cocompact ℂ] fun z ↦ ‖z‖ ^ k) :
    Integrable (fun z ↦ (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) • g z) μ := by
  have hdec : (fun z ↦ (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) • g z) =O[cocompact ℂ]
      fun z ↦ Real.exp (-(1 / 8 * ‖z‖)) := by
    refine ((isBigO_refl (fun z ↦ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) _).smul hgk).trans ?_
    simpa only [smul_eq_mul, mul_comm] using
      isBigO_norm_pow_mul_one_sub_normSq hp hq hsol hlim k
  have hc : Continuous fun z ↦ (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) • g z :=
    (continuous_const.sub (contDiff_normSq hp hq).continuous).smul hg
  exact memLp_one_iff_integrable.1
    (hc.memLp_of_isBigO_exp_neg_mul_norm (by norm_num) hdec 1 one_ne_zero)

/-- The modulus defect `1 - |α|²` of a vortex on the whole plane with `|α| → 1` at infinity is
integrable. -/
theorem integrable_one_sub_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable (fun z ↦ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) μ := by
  simpa using integrable_one_sub_normSq_smul_of_isBigO μ hp hq hsol hlim continuous_const
    ((isBigO_refl (fun _ : ℂ ↦ (1 : ℝ)) _).congr_right fun z ↦ (pow_zero ‖z‖).symm)

/-- The modulus defect `1 - |α|²` of a vortex on the whole plane with `|α| → 1` at infinity is
square integrable. -/
theorem memLp_one_sub_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    MemLp (fun z ↦ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) 2 μ := by
  have hcont : Continuous fun z ↦ 1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2) :=
    continuous_const.sub (continuous_const.mul ((hp.continuous.pow 2).add (hq.continuous.pow 2)))
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 <|
    (integrable_one_sub_normSq μ hp hq hsol hlim).mono (hcont.pow 2).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
  have h₀ : 0 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by positivity
  have h₁ := normSq_le_one_of_tendsto hp hq hsol hlim z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith)]
  nlinarith [h₀, h₁]

/-- **Integrability of the curvature of a plane vortex.** A vortex on the whole plane whose
section satisfies `|α| → 1` at infinity has integrable curvature coefficient `∂₁ b₂ - ∂₂ b₁`. -/
theorem integrable_curvature
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable (fun z ↦ fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I) μ := by
  refine ((integrable_one_sub_normSq μ hp hq hsol hlim).div_const 8).neg.congr
    (.of_forall fun z ↦ ?_)
  exact (curvature_eq_of_equation_eq_zero (hsol z)).symm

end TauCeti.Vortex
