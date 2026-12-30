/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# Kelvin–Stuart vortices

For `ε² < 1` the Kelvin–Stuart function `ψ_ε(x, y) = log ((cosh y + ε cos x) / √(1 - ε²))`
is the stream function of a periodic row of cat's-eye vortices, and read as a magnetic flux
function it describes a chain of magnetic islands. The velocity `(∂_y ψ_ε, -∂_x ψ_ε)` has
vorticity `-Δψ_ε`, and the **Liouville equation** `-Δψ_ε = -exp (-2 ψ_ε)` makes the vorticity a
function of the stream function
(J. T. Stuart, *On finite amplitude oscillations in laminar mixing layers*, J. Fluid Mech. 29
(1967); Liao–Lin–Zhu, *On the stability and instability of Kelvin–Stuart cat's-eye flows*,
arXiv:2304.00264, (1.3)–(1.6)). With `F = cosh y + ε cos x`, the Laplacian of `log F` is
`(F ΔF - ‖∇F‖²) / F²`, and `F ΔF - ‖∇F‖² = 1 - ε²`; the normalising constant `√(1 - ε²)` makes
the nonlinearity `exp (-2 ψ_ε) = (1 - ε²) / F²` free of `ε`.

The stream function grows like the absolute vertical coordinate plus a constant. The limit holds
along every approach to either end of the strip, even when the horizontal coordinate varies
without a limit.

For `ε² < 1`, differentiating the stream function gives a velocity field whose
squared speed is at most `1 / (1 - ε²)` everywhere on the plane.

## Main results

* `TauCeti.contDiff_kelvinStuart`: `ψ_ε` is smooth, indeed analytic, on the plane.
* `TauCeti.hasGradientAt_kelvinStuart`: `∇ψ_ε = (-ε sin x, sinh y) / (cosh y + ε cos x)`.
* `TauCeti.norm_gradient_kelvinStuart_le`: the velocity is bounded by `(1 + |ε|) / (1 - |ε|)`.
* `TauCeti.kelvinStuart_velocity`: the velocity components as coordinate derivatives.
* `Real.kelvinStuart_speed_sq_le`: `(1 - ε²) |u|² ≤ 1` for the velocity `u`, for every `ε`.
* `TauCeti.laplacian_kelvinStuart`: `Δψ_ε = (1 - ε²) / (cosh y + ε cos x)²`.
* `TauCeti.neg_laplacian_kelvinStuart`: the Liouville equation `-Δψ_ε = -exp (-2 ψ_ε)`.
* `TauCeti.periodic_kelvinStuart`: `ψ_ε` is `2π`-periodic in the horizontal coordinate.
* `TauCeti.tendsto_kelvinStuart_sub_abs`: `ψ_ε - |y| → log (1 / (2 √(1 - ε²)))` as `|y| → ∞`.
-/

public section

open Filter InnerProductSpace Real
open scoped Topology Laplacian Gradient RealInnerProductSpace

namespace Real

/-- Planar lift of the Kelvin–Stuart stream function with period `2π` in the first
coordinate. The denominator normalizes the Liouville equation for `ε² < 1`. -/
noncomputable def kelvinStuart (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  log ((cosh (p 1) + ε * cos (p 0)) / √(1 - ε ^ 2))

/-- The Kelvin–Stuart stream function is the logarithm of its normalized argument. -/
theorem kelvinStuart_def (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    kelvinStuart ε p = log ((cosh (p 1) + ε * cos (p 0)) / √(1 - ε ^ 2)) := (rfl)

end Real

namespace TauCeti

/-- The far-field intercept of the Kelvin–Stuart stream function is independent of
the horizontal coordinate and the sign of the vertical coordinate. -/
theorem tendsto_kelvinStuart_sub_abs {ε : ℝ} (hε : ε ^ 2 < 1)
    {α : Type*} {l : Filter α} {p : α → EuclideanSpace ℝ (Fin 2)}
    (hp : Tendsto (fun i => |p i 1|) l atTop) :
    Tendsto (fun i => kelvinStuart ε (p i) - |p i 1|) l
      (𝓝 (log (1 / (2 * √(1 - ε ^ 2))))) := by
  have he : Tendsto (fun i => exp (-|p i 1|)) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hc : Tendsto (fun i => cos (p i 0) * exp (-|p i 1|)) l (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (f := fun i => cos (p i 0))
      (isBoundedUnder_of ⟨1, fun i => abs_cos_le_one (p i 0)⟩) he
  have hn := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
    (sqrt_pos.2 (sub_pos.mpr hε)).ne')
  have hf : Tendsto
      (fun i => ((cosh (p i 1) + ε * cos (p i 0)) / √(1 - ε ^ 2)) * exp (-|p i 1|)) l
      (𝓝 (1 / (2 * √(1 - ε ^ 2)))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (he.mul he)).div_const 2).add
      (hc.const_mul ε)
    simp only [mul_zero, add_zero] at h
    rw [← div_div]
    refine (h.div_const √(1 - ε ^ 2)).congr fun i => ?_
    have hexp : exp |p i 1| * exp (-|p i 1|) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [← cosh_abs (p i 1), cosh_eq]
    simp only [hexp, div_mul_eq_mul_div, add_mul, mul_assoc]
  refine (hf.log hn).congr' ?_
  filter_upwards [hf.eventually_ne hn] with i hi
  rw [kelvinStuart_def, log_mul (left_ne_zero_of_mul hi) (exp_pos _).ne', log_exp, ← sub_eq_add_neg]

variable {ε : ℝ}

/-- The Kelvin–Stuart stream function in the coordinates `(x, y)` of the plane. With `cos_neg`
and `cosh_neg` it shows that the stream function is even in each coordinate. -/
@[simp]
theorem kelvinStuart_toLp (ε x y : ℝ) :
    kelvinStuart ε !₂[x, y] = log ((cosh y + ε * cos x) / √(1 - ε ^ 2)) := by
  simp [kelvinStuart_def]

/-- At `ε = 0` the Kelvin–Stuart stream function is the hyperbolic-tangent shear layer
`log (cosh y)`, whose velocity is `(tanh y, 0)`. -/
@[simp]
theorem kelvinStuart_zero (p : EuclideanSpace ℝ (Fin 2)) :
    kelvinStuart 0 p = log (cosh (p 1)) := by
  simp [kelvinStuart_def]

/-- The Kelvin–Stuart stream function is `2π`-periodic in the horizontal coordinate: it is the
lift of a function on the periodic strip `(ℝ/2πℤ) × ℝ`. -/
theorem periodic_kelvinStuart (ε : ℝ) :
    Function.Periodic (kelvinStuart ε) ((2 * π) • EuclideanSpace.single 0 1) := by
  intro p
  simp [kelvinStuart_def, cos_add_two_pi]

/-- For `ε² < 1` the argument `cosh y + ε cos x` of the Kelvin–Stuart stream function is
positive, since `|ε cos x| < 1 ≤ cosh y`. -/
theorem cosh_add_mul_cos_pos (hε : ε ^ 2 < 1) (x y : ℝ) : 0 < cosh y + ε * cos x := by
  have hε' : |ε| < 1 := (sq_lt_one_iff_abs_lt_one ε).1 hε
  have h : |ε * cos x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ε) (abs_cos_le_one x)).trans_lt hε'
  linarith [one_le_cosh y, neg_abs_le (ε * cos x)]

/-- The argument `cosh y + ε cos x` of the Kelvin–Stuart stream function, written as a sum of
two plane waves, has gradient `(-ε sin x, sinh y)`. -/
private theorem hasGradientAt_cosh_add_mul_cos (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ cosh ⟪EuclideanSpace.single 1 1, z⟫ +
        ε * cos ⟪EuclideanSpace.single 0 1, z⟫)
      !₂[-(ε * sin (p 0)), sinh (p 1)] p := by
  have h1 := (hasDerivAt_cosh ⟪EuclideanSpace.single 1 1, p⟫).hasFDerivAt_comp_inner
  have h0 := ((hasDerivAt_cos ⟪EuclideanSpace.single 0 1, p⟫).hasFDerivAt_comp_inner).const_mul ε
  refine hasGradientAt_iff_hasFDerivAt.2 ((h1.add h0).congr_fderiv ?_)
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The argument `cosh y + ε cos x` of the Kelvin–Stuart stream function is smooth. -/
private theorem contDiff_cosh_add_mul_cos (ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : EuclideanSpace ℝ (Fin 2) ↦
      cosh ⟪EuclideanSpace.single 1 1, z⟫ + ε * cos ⟪EuclideanSpace.single 0 1, z⟫ :=
  (contDiff_cosh.comp (innerSL ℝ _).contDiff).add
    (contDiff_const.mul (contDiff_cos.comp (innerSL ℝ _).contDiff))

/-- The Kelvin–Stuart stream function is the logarithm of a sum of two plane waves, shifted by
the constant `log √(1 - ε²)`. -/
private theorem kelvinStuart_eq_log_sub (hε : ε ^ 2 < 1) :
    kelvinStuart ε = (fun z : EuclideanSpace ℝ (Fin 2) ↦
      log (cosh ⟪EuclideanSpace.single 1 1, z⟫ + ε * cos ⟪EuclideanSpace.single 0 1, z⟫)) -
        fun _ ↦ log √(1 - ε ^ 2) := by
  funext z
  rw [Pi.sub_apply]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [kelvinStuart_def, log_div (cosh_add_mul_cos_pos hε _ _).ne'
    (sqrt_pos.2 (by linarith)).ne']

/-- The Kelvin–Stuart stream function is smooth, indeed analytic (`n = ω`), on the whole plane.
For `ε² ≥ 1` the normalising constant `√(1 - ε²)` vanishes and the function is identically `0`. -/
theorem contDiff_kelvinStuart (ε : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kelvinStuart ε) := by
  rcases lt_or_ge (ε ^ 2) 1 with hε | hε
  swap
  · have h : kelvinStuart ε = fun _ ↦ 0 := funext fun p ↦ by
      simp [kelvinStuart_def, sqrt_eq_zero'.2 (sub_nonpos.2 hε)]
    rw [h]
    exact contDiff_const
  rw [kelvinStuart_eq_log_sub hε]
  refine ContDiff.sub (ContDiff.log (contDiff_cosh_add_mul_cos ε) fun z ↦ ?_) contDiff_const
  · simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    exact (cosh_add_mul_cos_pos hε _ _).ne'

/-- **The Kelvin–Stuart velocity.** For `ε² < 1` the gradient of the Kelvin–Stuart stream
function is `(-ε sin x, sinh y) / (cosh y + ε cos x)`; the velocity `(∂_y ψ_ε, -∂_x ψ_ε)` is
`(sinh y, ε sin x) / (cosh y + ε cos x)`. -/
theorem hasGradientAt_kelvinStuart (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (kelvinStuart ε)
      ((cosh (p 1) + ε * cos (p 0))⁻¹ • !₂[-(ε * sin (p 0)), sinh (p 1)]) p := by
  have h := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_cosh_add_mul_cos ε p)
  have hF := cosh_add_mul_cos_pos hε (p 0) (p 1)
  rw [kelvinStuart_eq_log_sub hε, hasGradientAt_iff_hasFDerivAt, map_smul]
  refine (h.log ?_).sub_const _ |>.congr_fderiv ?_ <;>
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  · exact hF.ne'

/-- The gradient of the Kelvin–Stuart stream function is
`(-ε sin x, sinh y) / (cosh y + ε cos x)`. -/
theorem gradient_kelvinStuart (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (kelvinStuart ε) p = (cosh (p 1) + ε * cos (p 0))⁻¹ • !₂[-(ε * sin (p 0)), sinh (p 1)] :=
  (hasGradientAt_kelvinStuart hε p).gradient

/-- **The Kelvin–Stuart velocity is bounded.** For `ε² < 1`,
`‖∇ψ_ε‖ ≤ (1 + |ε|) / (1 - |ε|)` on the whole plane, since `cosh y + ε cos x ≥ (1 - |ε|) cosh y`
and `|sinh y| + |ε| ≤ (1 + |ε|) cosh y`. -/
theorem norm_gradient_kelvinStuart_le (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (kelvinStuart ε) p‖ ≤ (1 + |ε|) / (1 - |ε|) := by
  have hε' : |ε| < 1 := (sq_lt_one_iff_abs_lt_one ε).1 hε
  have hF := cosh_add_mul_cos_pos hε (p 0) (p 1)
  have hc := one_le_cosh (p 1)
  have hs : |sinh (p 1)| ≤ cosh (p 1) :=
    abs_le.2 ⟨by linarith [neg_sinh_lt_cosh (x := p 1)], (sinh_lt_cosh (x := p 1)).le⟩
  have hsin : |ε * sin (p 0)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (abs_sin_le_one _)
  have hcos : |ε * cos (p 0)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (abs_cos_le_one _)
  -- The Euclidean norm of `(a, b)` is at most `|a| + |b|`.
  have hv : ‖!₂[-(ε * sin (p 0)), sinh (p 1)]‖ ≤ |ε * sin (p 0)| + |sinh (p 1)| := by
    rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, abs_neg]
    nlinarith [abs_nonneg (ε * sin (p 0)), abs_nonneg (sinh (p 1))]
  rw [gradient_kelvinStuart hε, norm_smul, norm_inv, Real.norm_of_nonneg hF.le, inv_mul_eq_div,
    div_le_div_iff₀ hF (by linarith)]
  nlinarith [neg_abs_le (ε * cos (p 0)), abs_nonneg ε,
    norm_nonneg !₂[-(ε * sin (p 0)), sinh (p 1)]]

/-- **The Laplacian of the Kelvin–Stuart stream function.** For `ε² < 1`,
`Δψ_ε = (1 - ε²) / (cosh y + ε cos x)²`: with `F = cosh y + ε cos x`,
`Δ log F = (F ΔF - ‖∇F‖²) / F²` and `F ΔF - ‖∇F‖² = 1 - ε²`. -/
theorem laplacian_kelvinStuart (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (kelvinStuart ε) p = (1 - ε ^ 2) / (cosh (p 1) + ε * cos (p 0)) ^ 2 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hp : ∀ i, ⟪EuclideanSpace.single i (1 : ℝ), p⟫ = p i := fun i ↦ by
    simp [EuclideanSpace.inner_single_left]
  have hF := cosh_add_mul_cos_pos hε (p 0) (p 1)
  have hcosh : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 2) ↦ cosh ⟪e₁, z⟫ :=
    contDiff_cosh.comp (innerSL ℝ _).contDiff
  have hcos : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 2) ↦ cos ⟪e₀, z⟫ :=
    contDiff_cos.comp (innerSL ℝ _).contDiff
  -- The Laplacian of the argument: both plane waves have unit wave vectors.
  have hΔ : Δ (fun z ↦ cosh ⟪e₁, z⟫ + ε * cos ⟪e₀, z⟫) p = cosh (p 1) - ε * cos (p 0) := by
    have h := hcosh.contDiffAt.laplacian_add (f₂ := ε • fun z ↦ cos ⟪e₀, z⟫)
      (hcos.const_smul ε).contDiffAt (x := p)
    have hfun : (fun z ↦ cosh ⟪e₁, z⟫ + ε * cos ⟪e₀, z⟫) =
        (fun z ↦ cosh ⟪e₁, z⟫) + ε • fun z ↦ cos ⟪e₀, z⟫ := by
      funext z
      simp
    rw [hfun, h, laplacian_smul _ hcos.contDiffAt, smul_eq_mul, laplacian_cos_inner,
      laplacian_comp_inner]
    simp [e₀, e₁, hp, Real.deriv_cosh, Real.deriv_sinh]
    ring
  have hF0 : cosh ⟪e₁, p⟫ + ε * cos ⟪e₀, p⟫ ≠ 0 := by
    rw [hp, hp]
    exact hF.ne'
  have hlog := (contDiff_cosh_add_mul_cos ε (n := 2)).contDiffAt.laplacian_log hF0
  rw [kelvinStuart_eq_log_sub hε,
    ContDiffAt.laplacian_sub ((contDiff_cosh_add_mul_cos ε).contDiffAt.log hF0) contDiffAt_const,
    laplacian_const, Pi.zero_apply, sub_zero, hlog, hΔ,
    (hasGradientAt_cosh_add_mul_cos ε p).gradient, hp, hp, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_sq]
  field_simp
  linear_combination cosh_sq (p 1) - ε ^ 2 * sin_sq_add_cos_sq (p 0)

/-- For `ε² < 1`, `exp (-2 ψ_ε) = (1 - ε²) / (cosh y + ε cos x)²`. -/
theorem exp_neg_two_mul_kelvinStuart (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    exp (-2 * kelvinStuart ε p) = (1 - ε ^ 2) / (cosh (p 1) + ε * cos (p 0)) ^ 2 := by
  have hF := cosh_add_mul_cos_pos hε (p 0) (p 1)
  have hc : 0 < 1 - ε ^ 2 := by linarith
  have hu := div_pos hF (sqrt_pos.2 hc)
  rw [kelvinStuart_def, ← log_rpow hu, exp_log (rpow_pos_of_pos hu _),
    div_rpow hF.le (sqrt_nonneg _), rpow_neg hF.le, rpow_neg (sqrt_nonneg _), rpow_two, rpow_two,
    sq_sqrt hc.le]
  field_simp

/-- **The Kelvin–Stuart function solves the Liouville equation.** For `ε² < 1`,
`-Δψ_ε = -exp (-2 ψ_ε)` at every point of the plane: as a stream function in the steady
convention, the Kelvin–Stuart vortex has vorticity `-exp (-2 ψ_ε)`, a function of the stream
function. -/
theorem neg_laplacian_kelvinStuart (hε : ε ^ 2 < 1) (p : EuclideanSpace ℝ (Fin 2)) :
    -Δ (kelvinStuart ε) p = -exp (-2 * kelvinStuart ε p) := by
  rw [laplacian_kelvinStuart hε, exp_neg_two_mul_kelvinStuart hε]

/-- The steady velocity components of the Kelvin–Stuart row, in the convention
`(∂y ψ, -∂x ψ)`. The normalization factor cancels from both derivatives. -/
theorem kelvinStuart_velocity (hε : ε ^ 2 < 1) (x y : ℝ) :
    deriv (fun t => kelvinStuart ε !₂[x, t]) y = sinh y / (cosh y + ε * cos x) ∧
    -deriv (fun t => kelvinStuart ε !₂[t, y]) x = ε * sin x / (cosh y + ε * cos x) := by
  have hs := (sqrt_pos.2 (sub_pos.mpr hε)).ne'
  have hn := div_ne_zero (cosh_add_mul_cos_pos hε x y).ne' hs
  simp only [kelvinStuart_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rw [((((hasDerivAt_cosh y).add_const (ε * cos x)).div_const √(1 - ε ^ 2)).log hn).deriv]
    field_simp
  · rw [(((((hasDerivAt_cos x).const_mul ε).const_add (cosh y)).div_const
        √(1 - ε ^ 2)).log hn).deriv]
    field_simp

end TauCeti

namespace Real

/-- A uniform bound on the squared speed of the Kelvin–Stuart flow. -/
theorem kelvinStuart_speed_sq_le (ε x y : ℝ) :
    (1 - ε ^ 2) * ((deriv (fun t => kelvinStuart ε !₂[x, t]) y) ^ 2 +
      (-deriv (fun t => kelvinStuart ε !₂[t, y]) x) ^ 2) ≤ 1 := by
  by_cases hε : ε ^ 2 < 1
  · obtain ⟨hu, hv⟩ := TauCeti.kelvinStuart_velocity hε x y
    rw [hu, hv, div_pow, div_pow, ← add_div, ← mul_div_assoc]
    refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    have h := add_nonneg (sq_nonneg (ε * cosh y + cos x))
      (sq_nonneg ((1 - ε ^ 2) * sin x))
    linear_combination h - (1 - ε ^ 2) * cosh_sq_sub_sinh_sq y +
      (1 - ε ^ 2) * sin_sq_add_cos_sq x
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hε))
      (by positivity)).trans zero_le_one

end Real
