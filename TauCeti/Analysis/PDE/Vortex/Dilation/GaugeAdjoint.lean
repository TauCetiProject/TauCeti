/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The deformation complex of the plane vortex equation at every coupling

A field `x = (b₁, b₂, p, q)` represents the connection `a = i (b₁ ds + b₂ dt)` and the section
`α = 2 (p + i q)`. The plane vortex equation with coupling `c` is `∂bar_a α = 0`,
`*iF_a = c (1 - |α|²) / 8` (`TauCeti.Vortex.coupledEquation c`). It arises at `c = 2 r` on the
normal plane of a pseudoholomorphic curve, before the dilation `w = √(2 r) z` normalizes the
coupling to one. At coupling `c` the natural metric on variations `(δb, δα)` is the coefficient
metric `|δb|² + c |δα|² / 4` (`TauCeti.Vortex.coupledMetric c`), which at `c = 2 r = λ²` is the
metric `|b|² + λ² |ζ|² / 4` of the gauge slice of Taubes's gluing construction. For `c = 1` it is
the Euclidean metric of the field coordinates.

The gauge-fixed linearization at coupling `c` (`TauCeti.Vortex.coupledGaugeFixedOperator c`) has
gauge-fixing row `d₀*_c y = ∂₁ y₀ + ∂₂ y₁ + c (p y₃ - q y₂)` and the three rows of the linearized
coupled equation. This file proves that it is the gauge-fixed operator of a deformation complex for
that metric:

* `d₀*_c` is the formal `L²` adjoint of the infinitesimal gauge action
  `d₀ f = (-∂₁ f, -∂₂ f, -q f, p f)` (`TauCeti.Vortex.gaugeDirection`) for the coefficient metric
  at coupling `c`: `∫ f d₀*_c y = ∫ ⟨d₀ f, y⟩_c`
  (`TauCeti.Vortex.integral_mul_coupledGaugeFixedOperator_apply_zero`), from the pointwise Green
  identity `TauCeti.Vortex.mul_coupledGaugeFixedOperator_apply_zero_eq`;
* the linearized coupled equation kills the gauge directions at a solution, `d₁ d₀ = 0`, and
  `d₀*_c d₀` is the gauge Laplacian `-Δ + c |α|² / 4`
  (`TauCeti.Vortex.coupledGaugeFixedOperator_gaugeDirection`,
  `TauCeti.Vortex.coupledGaugeFixedOperator_gaugeDirection_of_coupledEquation_eq_zero`).

Under the dilation `z ↦ t z` (`TauCeti.Vortex.dilateField`) the coefficient metric at coupling
`t² c` of two pulled-back variations is `t²` times the metric at coupling `c`
(`TauCeti.Vortex.coupledMetric_dilateField`). This is the same factor `t²` by which the gauge row
scales (`TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`), so the adjoint identities at the
couplings `c` and `t² c` correspond under the dilation. For `c = 1` these are the identities
`TauCeti.Vortex.integral_mul_gaugeAdjoint`, `TauCeti.Vortex.linearizedEquation_gaugeDirection` and
`TauCeti.Vortex.gaugeAdjoint_gaugeDirection` of the normalized equation.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory
open scoped Laplacian RealInnerProductSpace

/-! ### The coefficient metric at coupling `c` -/

/-- **The coefficient metric at coupling `c`** on variations `u = (δb₁, δb₂, δp, δq)` of a vortex
field: `⟨u, v⟩_c = u₀ v₀ + u₁ v₁ + c (u₂ v₂ + u₃ v₃)`, that is `|δb|² + c |δα|² / 4` for the
section `α = 2 (p + i q)`. For `c = 1` it is the Euclidean inner product (`coupledMetric_one`), and
for `c > 0` it is positive definite (`coupledMetric_apply_self_pos`). The gauge-fixing row of
`coupledGaugeFixedOperator c` is the formal adjoint of the gauge action for this metric
(`integral_mul_coupledGaugeFixedOperator_apply_zero`). -/
def coupledMetric (c : ℝ) : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 + c * (u 2 * v 2 + u 3 * v 3))
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- The defining formula of `coupledMetric`. -/
@[simp]
theorem coupledMetric_apply (c : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coupledMetric c u v = u 0 * v 0 + u 1 * v 1 + c * (u 2 * v 2 + u 3 * v 3) :=
  (rfl)

/-- The coefficient metric at coupling `c` is the Euclidean inner product corrected on the
section components. -/
theorem coupledMetric_apply_eq_inner_add (c : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coupledMetric c u v = ⟪u, v⟫ + (c - 1) * (u 2 * v 2 + u 3 * v 3) := by
  simp only [coupledMetric_apply, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply,
    conj_trivial]
  ring

/-- At coupling one the coefficient metric is the Euclidean inner product. -/
theorem coupledMetric_one (u v : EuclideanSpace ℝ (Fin 4)) : coupledMetric 1 u v = ⟪u, v⟫ := by
  rw [coupledMetric_apply_eq_inner_add, sub_self, zero_mul, add_zero]

/-- The coefficient metric is symmetric. -/
theorem coupledMetric_isSymm (c : ℝ) : (coupledMetric c).IsSymm :=
  ⟨fun u v ↦ by simp only [coupledMetric_apply]; ring⟩

/-- The coefficient metric at coupling `c` dominates `min 1 c` times the squared Euclidean
norm. -/
theorem min_mul_norm_sq_le_coupledMetric_apply_self (c : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    min 1 c * ‖u‖ ^ 2 ≤ coupledMetric c u u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, coupledMetric_apply]
  have h₁ : min 1 c ≤ 1 := min_le_left 1 c
  have h₂ : min 1 c ≤ c := min_le_right 1 c
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 0)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 1)),
    mul_le_mul_of_nonneg_right h₂ (add_nonneg (sq_nonneg (u 2)) (sq_nonneg (u 3)))]

/-- For positive coupling the coefficient metric is positive definite. -/
theorem coupledMetric_apply_self_pos {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ≠ 0) : 0 < coupledMetric c u u :=
  (mul_pos (lt_min one_pos hc) (pow_pos (norm_pos_iff.2 hu) 2)).trans_le
    (min_mul_norm_sq_le_coupledMetric_apply_self c u)

/-- **The dilation factor of the coefficient metric.** For variations pulled back by the dilation
`z ↦ t z`, the coefficient metric at coupling `t² c` is `t²` times the coefficient metric at
coupling `c` at the dilated point: the connection components acquire the factor `t` and the
section components the coupling factor `t²`. -/
theorem coupledMetric_dilateField (c t : ℝ) (u v : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledMetric (t ^ 2 * c) (dilateField t u z) (dilateField t v z) =
      t ^ 2 * coupledMetric c (u (t • z)) (v (t • z)) := by
  simp only [coupledMetric_apply, dilateField_apply]
  simp
  ring

/-! ### The gauge-fixing row is the adjoint of the gauge action -/

/-- The gauge-fixing row of the coupled gauge-fixed operator:
`d₀*_c y = ∂₁ y₀ + ∂₂ y₁ + c (p y₃ - q y₂)`. -/
theorem coupledGaugeFixedOperator_apply_zero (c : ℝ) (x y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedOperator c x y z 0 =
      fderiv ℝ (fun w ↦ y w 0) z 1 + fderiv ℝ (fun w ↦ y w 1) z I +
        c * (x z 2 * y z 3 - x z 3 * y z 2) := by
  simp only [coupledGaugeFixedOperator_apply, PiLp.add_apply, gaugeFixedOperator_apply_zero,
    gaugeAdjoint_def, Matrix.cons_val_zero]
  ring

/-- **The pointwise Green identity for the coupled gauge-fixing row**: `f d₀*_c y` is the
coefficient metric `⟨d₀ f, y⟩_c` plus the divergence `∂₁ (f y₀) + ∂₂ (f y₁)`. -/
theorem mul_coupledGaugeFixedOperator_apply_zero_eq (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hf : DifferentiableAt ℝ f z) :
    f z * coupledGaugeFixedOperator c x y z 0 = coupledMetric c (gaugeDirection x f z) (y z) +
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 + fderiv ℝ (fun w ↦ f w * y w 1) z I := by
  have h := mul_gaugeAdjoint_eq (x := x) hy hf
  rw [gaugeAdjoint_def] at h
  rw [coupledGaugeFixedOperator_apply_zero, coupledMetric_apply_eq_inner_add]
  simp only [gaugeDirection_apply_two, gaugeDirection_apply_three]
  linear_combination h

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- **`d₀*_c` is the formal adjoint of the gauge action for the coefficient metric at coupling
`c`, for integrable data**: `∫ f d₀*_c y = ∫ ⟨d₀ f, y⟩_c` for a field `x`, a differentiable
variation `y` and a differentiable phase `f` such that the currents `f y₀`, `f y₁` and their
derivatives `∂₁ (f y₀)`, `∂₂ (f y₁)` are integrable. When `f d₀*_c y` is not integrable, both
integrals are zero. -/
theorem integral_mul_coupledGaugeFixedOperator_apply_zero_of_integrable (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ) :
    ∫ z, f z * coupledGaugeFixedOperator c x y z 0 ∂μ =
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ := by
  have hg (i : Fin 4) : Differentiable ℝ fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hy :)
  have h (z : ℂ) : coupledMetric c (gaugeDirection x f z) (y z) =
      f z * coupledGaugeFixedOperator c x y z 0 -
        fderiv ℝ (fun w ↦ f w * y w 0) z 1 - fderiv ℝ (fun w ↦ f w * y w 1) z I := by
    rw [mul_coupledGaugeFixedOperator_apply_zero_eq c (hy z) (hf z)]
    ring
  simp_rw [h]
  by_cases hmain : Integrable (fun z ↦ f z * coupledGaugeFixedOperator c x y z 0) μ
  · rw [integral_sub _ h₁', integral_sub hmain h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 0) h₀ h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 1) h₁ h₁', sub_zero, sub_zero]
    exact hmain.sub h₀'
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain (((hn.add h₁').add h₀').congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring))

/-- **`d₀*_c` is the formal adjoint of the gauge action for the coefficient metric at coupling
`c`**: `∫ f d₀*_c y = ∫ ⟨d₀ f, y⟩_c` for a field `x`, a `C¹` variation `y` and a compactly
supported `C¹` phase `f`. At `c = 1` this is `integral_mul_gaugeAdjoint`. -/
theorem integral_mul_coupledGaugeFixedOperator_apply_zero (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, f z * coupledGaugeFixedOperator c x y z 0 ∂μ =
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ := by
  have hg (i : Fin 4) : ContDiff ℝ 1 fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :)
  have hgc (i : Fin 4) : HasCompactSupport fun w ↦ f w * y w i := hfc.mul_right
  exact integral_mul_coupledGaugeFixedOperator_apply_zero_of_integrable c
    (hy.differentiable one_ne_zero) (hf.differentiable one_ne_zero)
    ((hg 0).continuous.integrable_of_hasCompactSupport (hgc 0))
    ((hg 1).continuous.integrable_of_hasCompactSupport (hgc 1))
    (integrable_fderiv_apply_of_hasCompactSupport (hg 0) (hgc 0) 1)
    (integrable_fderiv_apply_of_hasCompactSupport (hg 1) (hgc 1) I)

/-! ### The deformation complex -/

/-- **The coupled gauge-fixed operator on gauge directions.** At a field `x` with differentiable
section components, the gauge-fixing row of `d₀ f` is the gauge Laplacian
`-Δ f + c (p² + q²) f = -Δ f + c |α|² f / 4`, the curvature row vanishes, and the two `∂bar` rows
are `f` times the `∂bar` defects of the coupled equation. -/
theorem coupledGaugeFixedOperator_gaugeDirection (c : ℝ) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f : ℂ → ℝ} {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hf : ContDiffAt ℝ 2 f z) :
    coupledGaugeFixedOperator c x (gaugeDirection x f) z =
      !₂[-Δ f z + c * (x z 2 ^ 2 + x z 3 ^ 2) * f z, 0, -f z * coupledEquation c x z 2,
        f z * coupledEquation c x z 1] := by
  have hΔ := gaugeAdjoint_gaugeDirection x hf
  have hL := linearizedEquation_gaugeDirection hp hq hf
  have hL₀ := congrArg (· 0) hL
  have hL₁ := congrArg (· 1) hL
  have hL₂ := congrArg (· 2) hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hL₀ hL₁ hL₂
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coupledGaugeFixedOperator_apply,
      PiLp.add_apply, gaugeFixedOperator_apply_zero, gaugeFixedOperator_apply_one,
      gaugeFixedOperator_apply_two, gaugeFixedOperator_apply_three, hΔ, hL₀, hL₁, hL₂,
      gaugeDirection_apply_two, gaugeDirection_apply_three, coupledEquation_apply_one,
      coupledEquation_apply_two] <;>
    simp [-mul_eq_zero] <;> ring

/-- **`d₁ d₀ = 0` at a solution of the coupled equation.** At a point where the coupled vortex
equation holds, the coupled gauge-fixed operator sends the gauge direction `d₀ f` to the gauge
Laplacian `(-Δ f + c (p² + q²) f, 0, 0, 0)`: the gauge directions lie in the kernel of the
linearized coupled equation. -/
theorem coupledGaugeFixedOperator_gaugeDirection_of_coupledEquation_eq_zero (c : ℝ)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hf : ContDiffAt ℝ 2 f z) (hsol : coupledEquation c x z = 0) :
    coupledGaugeFixedOperator c x (gaugeDirection x f) z =
      !₂[-Δ f z + c * (x z 2 ^ 2 + x z 3 ^ 2) * f z, 0, 0, 0] := by
  rw [coupledGaugeFixedOperator_gaugeDirection c hp hq hf, hsol]
  simp

end TauCeti.Vortex
