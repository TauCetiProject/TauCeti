/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts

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

**The formal adjoint.** For the coefficient metric at coupling `c` on the variations and on the
target `ℝ ⊕ ℝ ⊕ ℂ` alike, the whole operator `L_c` has the formal adjoint `L_c^†`
(`TauCeti.Vortex.coupledGaugeFixedAdjoint c`): `∫ ⟨L_c y, η⟩_c = ∫ ⟨y, L_c^† η⟩_c`
(`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedOperator`), from the pointwise Green
identity `TauCeti.Vortex.coupledMetric_coupledGaugeFixedOperator_eq`. It is the normalized adjoint
`L_x*` (`TauCeti.Vortex.gaugeFixedAdjoint`) with the factor `c` on the section values in its two
connection rows, and it is `L_x*` at `c = 1`. These are the metrics for which the dilation acts by
constant factors: the adjoint at the dilated field and coupling `t² c` has the row weights
`(t², t², t, t)` of the operator (`TauCeti.Vortex.coupledGaugeFixedAdjoint_dilateField`). With
the change of area `t⁻²` of the plane, the `L²` pairing of dilated variations for the metric at
coupling `t² c` is the pairing before dilation at coupling `c`
(`TauCeti.Vortex.integral_coupledMetric_dilateField`), while the `L²` pairings of the images
under `L_c` and `L_c^†` acquire the factor `t²`
(`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedOperator_dilateField`,
`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField`). At `t² = c = 2 r`
these compare the gauge-fixed operator of the coupled equation and its adjoint in the physical
coordinate, in the `L²` norms of the gauge slice, with those of the plane vortex.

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
  simp only [coupledMetric_apply, dilateField_apply, real_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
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
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_integrable hy hf h₀ h₁ h₀' h₁' fun z ↦
    mul_coupledGaugeFixedOperator_apply_zero_eq c (hy z) (hf z)

/-- **`d₀*_c` is the formal adjoint of the gauge action for the coefficient metric at coupling
`c`**: `∫ f d₀*_c y = ∫ ⟨d₀ f, y⟩_c` for a field `x`, a `C¹` variation `y` and a compactly
supported `C¹` phase `f`. At `c = 1` this is `integral_mul_gaugeAdjoint`. -/
theorem integral_mul_coupledGaugeFixedOperator_apply_zero (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, f z * coupledGaugeFixedOperator c x y z 0 ∂μ =
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport hy hf hfc fun z ↦
    mul_coupledGaugeFixedOperator_apply_zero_eq c (hy.differentiable one_ne_zero z)
      (hf.differentiable one_ne_zero z)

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
      coupledEquation_apply_two, equation_apply_one, equation_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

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

/-! ### The formal adjoint of the coupled gauge-fixed operator -/

/-- **The formal adjoint of the coupled gauge-fixed operator.** At coupling `c` the gauge-fixed
operator `L_c = coupledGaugeFixedOperator c x` is formally adjoint to `L_c^†` for the coefficient
metric at coupling `c` (`coupledMetric c`) on the variations and on the target `ℝ ⊕ ℝ ⊕ ℂ` alike:
`∫ ⟨L_c y, η⟩_c = ∫ ⟨y, L_c^† η⟩_c`
(`integral_coupledMetric_coupledGaugeFixedOperator`). It is the adjoint `L_x*` of the
normalized operator (`gaugeFixedAdjoint`) with the coupling factor `c` on the section values in
its two connection rows:

`L_c^† η = (-∂₁η₀ - ∂₂η₁ + c (p η₃ - q η₂), ∂₁η₁ - ∂₂η₀ - c (p η₂ + q η₃), (L_x* η)₂, (L_x* η)₃)`.

These metrics are the ones that the dilation `z ↦ t z` scales by the constant `t²`
(`coupledMetric_dilateField`), so that the adjoints at the couplings `c` and `t² c` correspond
(`coupledGaugeFixedAdjoint_dilateField`). -/
def coupledGaugeFixedAdjoint (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  gaugeFixedAdjoint x η z +
    !₂[(c - 1) * (x z 2 * η z 3 - x z 3 * η z 2),
      -((c - 1) * (x z 2 * η z 2 + x z 3 * η z 3)), 0, 0]

/-- The correction to the normalized adjoint consists of the coupling-dependent zeroth-order terms
of its two connection rows. -/
@[simp]
theorem coupledGaugeFixedAdjoint_apply (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledGaugeFixedAdjoint c x η z = gaugeFixedAdjoint x η z +
      !₂[(c - 1) * (x z 2 * η z 3 - x z 3 * η z 2),
        -((c - 1) * (x z 2 * η z 2 + x z 3 * η z 3)), 0, 0] :=
  (rfl)

/-- At coupling one the formal adjoint is that of the normalized operator. -/
@[simp]
theorem coupledGaugeFixedAdjoint_one (x η : ℂ → EuclideanSpace ℝ (Fin 4)) :
    coupledGaugeFixedAdjoint 1 x η = gaugeFixedAdjoint x η := by
  ext z i
  fin_cases i <;> simp [coupledGaugeFixedAdjoint]

/-- The first connection row of the coupled adjoint:
`(L_c^† η)₀ = -∂₁ η₀ - ∂₂ η₁ + c (p η₃ - q η₂)`. -/
theorem coupledGaugeFixedAdjoint_apply_zero (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedAdjoint c x η z 0 =
      -fderiv ℝ (fun w ↦ η w 0) z 1 - fderiv ℝ (fun w ↦ η w 1) z I +
        c * (x z 2 * η z 3 - x z 3 * η z 2) := by
  simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_zero,
    Matrix.cons_val_zero]
  ring

/-- The second connection row of the coupled adjoint:
`(L_c^† η)₁ = ∂₁ η₁ - ∂₂ η₀ - c (p η₂ + q η₃)`. -/
theorem coupledGaugeFixedAdjoint_apply_one (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedAdjoint c x η z 1 =
      -fderiv ℝ (fun w ↦ η w 0) z I + fderiv ℝ (fun w ↦ η w 1) z 1 -
        c * (x z 2 * η z 2 + x z 3 * η z 3) := by
  simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- **The pointwise Green identity for the coupled gauge-fixed operator**:
`⟨L_c y, η⟩_c - ⟨y, L_c^† η⟩_c` is the divergence `∂₁ V₁ + ∂₂ V₂` of the currents of the
normalized Green identity, paired with `(η₀, η₁, c η₂, c η₃)`. -/
theorem coupledMetric_coupledGaugeFixedOperator_eq (c : ℝ)
    {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hη : DifferentiableAt ℝ η z) :
    coupledMetric c (coupledGaugeFixedOperator c x y z) (η z) =
      coupledMetric c (y z) (coupledGaugeFixedAdjoint c x η z) +
      fderiv ℝ (fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * (c * η w 2) +
        y w 3 * (c * η w 3)) z 1 +
      fderiv ℝ (fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * (c * η w 2) +
        y w 2 * (c * η w 3)) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη :)
  simp (disch := fun_prop) [coupledMetric_apply, fderiv_fun_mul, fderiv_fun_add,
    fderiv_fun_sub]
  ring

/-- **`L_c^†` is the formal adjoint of the coupled gauge-fixed operator** for the coefficient
metric at coupling `c`: `∫ ⟨L_c y, η⟩_c = ∫ ⟨y, L_c^† η⟩_c` for a field `x` and `C¹` fields `y`,
`η`, one of which is compactly supported. At `c = 1` this is `integral_inner_gaugeFixedOperator`.
-/
theorem integral_coupledMetric_coupledGaugeFixedOperator (c : ℝ)
    {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport y ∨ HasCompactSupport η) :
    ∫ z, coupledMetric c (coupledGaugeFixedOperator c x y z) (η z) ∂μ =
      ∫ z, coupledMetric c (y z) (coupledGaugeFixedAdjoint c x η z) ∂μ := by
  -- The Green identity at coupling `c` is the normalized one for `y` and `(η₀, η₁, c η₂, c η₃)`.
  set ηc : ℂ → EuclideanSpace ℝ (Fin 4) := fun w ↦ !₂[η w 0, η w 1, c * η w 2, c * η w 3]
  have hηi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ η w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη :)
  have hηc : ContDiff ℝ 1 ηc := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    fin_cases i
    · simpa [ηc] using hηi 0
    · simpa [ηc] using hηi 1
    · simpa [ηc] using (hηi 2).const_smul c
    · simpa [ηc] using (hηi 3).const_smul c
  have hc' : HasCompactSupport y ∨ HasCompactSupport ηc :=
    hc.imp_right fun h ↦ h.mono fun w hw h0 ↦ hw (by simp [ηc, h0])
  refine integral_eq_of_eq_add_fderiv_pair_of_hasCompactSupport hy hηc hc' fun z ↦ ?_
  simpa [ηc] using coupledMetric_coupledGaugeFixedOperator_eq c (x := x)
    (hy.differentiable one_ne_zero z) (hη.differentiable one_ne_zero z)

/-! ### Dilation of the formal adjoint -/

/-- **The dilation law of the coupled adjoint.** Changing the coupling from `c` to `t² c`, the
formal adjoint at the dilated field, applied to the dilated variation, has the row weights
`(t², t², t, t)` of the operator itself (`coupledGaugeFixedOperator_dilateField`). -/
theorem coupledGaugeFixedAdjoint_dilateField (c t : ℝ)
    (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t η) z =
      !₂[t ^ 2 * coupledGaugeFixedAdjoint c x η (t • z) 0,
        t ^ 2 * coupledGaugeFixedAdjoint c x η (t • z) 1,
        t * coupledGaugeFixedAdjoint c x η (t • z) 2,
        t * coupledGaugeFixedAdjoint c x η (t • z) 3] := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_zero,
      gaugeFixedAdjoint_apply_one, gaugeFixedAdjoint_apply_two, gaugeFixedAdjoint_apply_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    simp only [fderiv_dilateField_apply] <;>
    simp [dilateField_apply] <;> ring

/-- The coefficient metric at coupling `t² c` of two vectors weighted by the row weights
`(t², t², t, t)` of the dilation laws is `t⁴` times their coefficient metric at coupling `c`. -/
private theorem coupledMetric_sq_mul_rowWeights (c t : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coupledMetric (t ^ 2 * c) !₂[t ^ 2 * u 0, t ^ 2 * u 1, t * u 2, t * u 3]
      !₂[t ^ 2 * v 0, t ^ 2 * v 1, t * v 2, t * v 3] = t ^ 4 * coupledMetric c u v := by
  simp [coupledMetric_apply]
  ring

/-- **The `L²` pullback factor of the coefficient metric.** For `t ≠ 0` the `L²` pairing of two
dilated variations for the coefficient metric at coupling `t² c` equals the pairing of the original
variations at coupling `c`: the factor `t²` of `coupledMetric_dilateField` cancels the change of
area `t⁻²` of the plane. -/
theorem integral_coupledMetric_dilateField (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (u v : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c) (dilateField t u z) (dilateField t v z) ∂μ =
      ∫ z, coupledMetric c (u z) (v z) ∂μ := by
  simp_rw [coupledMetric_dilateField]
  rw [integral_const_mul, Measure.integral_comp_smul μ (fun z ↦ coupledMetric c (u z) (v z)) t,
    Complex.finrank_real_complex, abs_of_nonneg (inv_nonneg.2 (sq_nonneg t)), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ht), one_mul]

/-- **The `L²` pullback factor of the coupled gauge-fixed operator.** For `t ≠ 0` the `L²` pairing
for the coefficient metric at coupling `t² c` of the coupled operator at the dilated field, applied
to dilated variations, is `t²` times the pairing at coupling `c` before dilation. -/
theorem integral_coupledMetric_coupledGaugeFixedOperator_dilateField (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (x y w : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c)
        (coupledGaugeFixedOperator (t ^ 2 * c) (dilateField t x) (dilateField t y) z)
        (coupledGaugeFixedOperator (t ^ 2 * c) (dilateField t x) (dilateField t w) z) ∂μ =
      t ^ 2 * ∫ z, coupledMetric c (coupledGaugeFixedOperator c x y z)
        (coupledGaugeFixedOperator c x w z) ∂μ := by
  simp_rw [coupledGaugeFixedOperator_dilateField, coupledMetric_sq_mul_rowWeights]
  rw [integral_const_mul, Measure.integral_comp_smul μ
      (fun z ↦ coupledMetric c (coupledGaugeFixedOperator c x y z)
        (coupledGaugeFixedOperator c x w z)) t,
    Complex.finrank_real_complex, abs_of_nonneg (inv_nonneg.2 (sq_nonneg t)), smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp

/-- **The `L²` pullback factor of the coupled adjoint.** For `t ≠ 0` the `L²` pairing for the
coefficient metric at coupling `t² c` of the coupled adjoint at the dilated field, applied to
dilated variations, is `t²` times the pairing at coupling `c` before dilation. -/
theorem integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (x η ζ : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c)
        (coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t η) z)
        (coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t ζ) z) ∂μ =
      t ^ 2 * ∫ z, coupledMetric c (coupledGaugeFixedAdjoint c x η z)
        (coupledGaugeFixedAdjoint c x ζ z) ∂μ := by
  simp_rw [coupledGaugeFixedAdjoint_dilateField, coupledMetric_sq_mul_rowWeights]
  rw [integral_const_mul, Measure.integral_comp_smul μ
      (fun z ↦ coupledMetric c (coupledGaugeFixedAdjoint c x η z)
        (coupledGaugeFixedAdjoint c x ζ z)) t,
    Complex.finrank_real_complex, abs_of_nonneg (inv_nonneg.2 (sq_nonneg t)), smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp

end TauCeti.Vortex
