/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.Gronwall.Power
import TauCeti.Analysis.PDE.SymmetricHyperbolic.ConeWeight
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite speed of propagation for classical wave equations

On a finite-dimensional real inner product space `E`, a classical solution of a semilinear wave
equation `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` with locally Lipschitz nonlinearity `F` at a point `(t, x)`
with `t ≥ 0` only depends on its Cauchy data on the closed ball `closedBall x t`. This file proves
the statement, by the local energy method, for functions `u : ℝ → E → ℝ` which are `C²` at every
point of the backward cone in question, so that local-in-time solutions are covered.

## Main statements

* `TauCeti.eq_zero_of_abs_waveOp_le`: if `w` is `C²` on the backward cone
  `{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}`, satisfies `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` there,
  and `w`, `∂ₜw` vanish at time `0` on `B(x₀, R)`, then `w` vanishes on the cone.
* `TauCeti.eq_zero_of_abs_waveOp_le_of_mem_closedBall`: the same with regularity and data on the
  closed cone and closed ball, and the conclusion on the closed cone
  `{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}`.
* `TauCeti.eq_of_waveOp_eq_of_eqOn_initial`,
  `TauCeti.eq_of_waveOp_eq_of_eqOn_initial_of_mem_closedBall`: two `C²` solutions of
  `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the cone, with `F` locally Lipschitz, whose Cauchy data agree on
  the (closed) ball agree on the (closed) cone.
* `TauCeti.eq_of_waveOp_add_mul_add_mul_abs_rpow_mul_eq_zero_of_mem_closedBall`: the case of the
  semilinear wave and Klein–Gordon equation `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` with `p ≥ 1`, for
  either sign of `μ`.

## The argument

For `ε ≠ 0` let `φ(t, x) = smoothTransition (R - ρ_ε(x) - t)`, with `ρ_ε(x) = √(ε² + ‖x - x₀‖²)`,
be the smooth weight `TauCeti.SymmetricHyperbolic.coneWeight ε 1 R x₀` of the cone of speed one,
and let `e = (|∂ₜw|² + ‖∇w‖² + w²) / 2`. The local energy `I(t) = ∫ φ e` has derivative
`∫ ∂ₜφ e + φ ∂ₜe`. Green's identity, applied to the compactly supported function `φ ∂ₜw`, turns
`∫ φ (⟪∇w, ∇∂ₜw⟫ + ∂ₜw Δw)` into `-∫ ∂ₜw ⟪∇w, ∇φ⟫`, so
`I' = ∫ (∂ₜφ e - ∂ₜw ⟪∇w, ∇φ⟫) + ∫ φ ∂ₜw (∂ₜ²w - Δw + w)`. The first integrand is the flux
term: `∂ₜφ = -θ'` and `∇φ = -θ' ∇ρ_ε` with `θ' ≥ 0` and `‖∇ρ_ε‖ < 1`, and `|∂ₜw| ‖∇w‖ ≤ e`, so it
is nonpositive. The second is at most `(4|C| + 1) φ e`. Hence `I' ≤ (4|C| + 1) I`, and since
`I(0) = 0`, Grönwall's inequality gives `I = 0` for `t ≥ 0`. At a point of the cone, a small `ε`
makes `φ` positive, so `w` vanishes there. No surface integral over the mantle of the cone is
needed. A function `C²` on the cone agrees near a slightly smaller closed cone with a function
`C²` on all of space-time (`IsCompact.exists_contDiff_eventuallyEq`), to which the argument
applies. The closed form follows by continuity in time at a fixed spatial point `x` (since
`(s, x)` lies in the open cone for `0 < s < t`),
and the semilinear forms apply the first statement to the difference of two solutions, for which
`|F(u, ∂ₜu, Du) - F(v, ∂ₜv, Dv)| ≤ L (|u - v| + |∂ₜ(u - v)| + ‖D(u - v)‖)` on the compact cone.

## Provenance

Adapted from `eq_on_closed_backwardCone_of_eq_cauchyData_semilinear` and
`eq_on_open_backwardCone_of_eq_cauchyData_semilinear` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/NonlinearWave/DomainOfDependence.lean` and
`PDE/Hyperbolic/Classical/EnergyFinitePropagation.lean`, Apache-2.0. PDEAtlas differentiates the
energy on the shrinking balls `B(x₀, T - t)` of `ℝⁿ` through sphere integrals and assumes a
globally Lipschitz nonlinearity `f(u)`; here the sharp balls are replaced by smooth cone weights,
the space is any finite-dimensional inner product space, and the nonlinearity `F(u, ∂ₜu, Du)` is
only locally Lipschitz.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Proposition 3.3, pp. 123–124.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §2.4.3, Theorem 6, and §12.1.2, Theorem 3.
* C. D. Sogge, *Lectures on Non-Linear Wave Equations*, 2nd ed., International Press, 2008,
  Chapter I, Theorem 2.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Function SymmetricHyperbolic InnerProductSpace
open scoped Laplacian Gradient InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {w : ℝ → E → ℝ}

/-! ### The local energy -/

/-- The energy density `(|∂ₜw|² + ‖∇w‖² + w²) / 2` of `w` at `(t, x)`. -/
private def energyDensity (w : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (deriv (fun s ↦ w s x) t ^ 2 + ‖∇ (w t) x‖ ^ 2 + w t x ^ 2) / 2

/-- The energy density of a jointly `C²` function is jointly `C¹`. -/
private theorem contDiff_energyDensity (hw : ContDiff ℝ 2 (uncurry w)) :
    ContDiff ℝ 1 (uncurry (energyDensity w)) :=
  ((((hw.deriv_fst (m := 1) (by norm_num)).pow 2).add
    ((hw.gradient_slice_right (m := 1) (by norm_num)).norm_sq ℝ)).add
    ((hw.of_le (by norm_num)).pow 2)).div_const 2

/-- The energy density is nonnegative. -/
private theorem energyDensity_nonneg (w : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ energyDensity w t x := by
  unfold energyDensity
  positivity

/-- The time derivative of the energy density. -/
private theorem hasDerivAt_energyDensity (hw : ContDiff ℝ 2 (uncurry w)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ energyDensity w s x)
      (deriv (fun s ↦ w s x) t * deriv (deriv fun s ↦ w s x) t +
        ⟪∇ (w t) x, ∇ (fun y ↦ deriv (fun s ↦ w s y) t) x⟫_ℝ +
        w t x * deriv (fun s ↦ w s x) t) t := by
  have hc := hw.uncurry_right x
  have hd : HasDerivAt (fun s ↦ deriv (fun r ↦ w r x) s) (deriv (deriv fun s ↦ w s x) t) t :=
    (hc.differentiable_deriv_two t).hasDerivAt
  have hb : HasDerivAt (fun s ↦ w s x) (deriv (fun s ↦ w s x) t) t :=
    (hc.differentiable two_ne_zero t).hasDerivAt
  have hg : HasDerivAt (fun s ↦ ∇ (w s) x) (∇ (fun y ↦ deriv (fun s ↦ w s y) t) x) t := by
    simpa only [uncurry_apply_pair] using
      hw.contDiffAt.hasDerivAt_gradient_slice_right (t := t) (x := x)
  unfold energyDensity
  convert (((hd.fun_pow 2).add hg.norm_sq).add (hb.fun_pow 2)).div_const 2 using 1
  norm_num
  ring

/-- The weighted energy density `φ e` on the cone of speed one, with
`φ = coneWeight ε 1 R x₀`. -/
private def coneEnergyDensity (ε R : ℝ) (x₀ : E) (w : ℝ → E → ℝ) (p : ℝ × E) : ℝ :=
  coneWeight ε 1 R x₀ p.1 p.2 * energyDensity w p.1 p.2

variable {ε R : ℝ} {x₀ : E}

/-- The weighted energy density of a jointly `C²` function is jointly `C¹`. -/
private theorem contDiff_coneEnergyDensity (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) :
    ContDiff ℝ 1 (coneEnergyDensity ε R x₀ w) :=
  (contDiff_coneWeight hε).mul (contDiff_energyDensity hw)

/-- The time derivative of the weighted energy density. -/
private theorem fderiv_coneEnergyDensity_apply (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0)
    (t : ℝ) (x : E) :
    fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) =
      deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x +
        coneWeight ε 1 R x₀ t x *
          (deriv (fun s ↦ w s x) t * deriv (deriv fun s ↦ w s x) t +
            ⟪∇ (w t) x, ∇ (fun y ↦ deriv (fun s ↦ w s y) t) x⟫_ℝ +
            w t x * deriv (fun s ↦ w s x) t) :=
  (hasDerivAt_slice_left
    ((contDiff_coneEnergyDensity hw hε).differentiable one_ne_zero (t, x))).unique
    ((hasDerivAt_coneWeight_time t x).differentiableAt.hasDerivAt.mul
      (hasDerivAt_energyDensity hw t x))

/-- The weighted energy density vanishes outside `closedBall x₀ (R - t + 1)` for times
`s ∈ ball t 1`. -/
private theorem coneEnergyDensity_eq_zero_of_notMem_closedBall {t s : ℝ} (hs : s ∈ ball t 1)
    {x : E} (hx : x ∉ closedBall x₀ (R - t + 1)) :
    coneEnergyDensity ε R x₀ w (s, x) = 0 := by
  simp only [coneEnergyDensity,
    coneWeight_eq_zero_of_notMem_closedBall (c := 1) (R := R) (x₀ := x₀) hs
      (by simpa using hx),
    zero_mul]

/-- **Differentiation of the local energy.** The local energy `∫ φ e` has, at every time, the
derivative `∫ ∂ₜ(φ e)`. -/
private theorem hasDerivAt_integral_coneEnergyDensity [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, coneEnergyDensity ε R x₀ w (s, x))
      (∫ x, fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0)) t := by
  have hΦ := contDiff_coneEnergyDensity (R := R) (x₀ := x₀) hw hε
  exact hasDerivAt_integral_of_compact_support (μ := volume)
    (D := fun s x ↦ coneEnergyDensity ε R x₀ w (s, x))
    (D₁ := fun s x ↦ fderiv ℝ (coneEnergyDensity ε R x₀ w) (s, x) (1, 0))
    (ball_mem_nhds t one_pos) (isCompact_closedBall x₀ (R - t + 1))
    (fun s _ ↦ hΦ.continuous.comp (continuous_const.prodMk continuous_id))
    ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    (fun s _ x ↦ hasDerivAt_slice_left (hΦ.differentiable one_ne_zero (s, x)))
    fun _ hs _ hx ↦ coneEnergyDensity_eq_zero_of_notMem_closedBall hs hx

/-- **The sign of the flux.** On the cone of speed one, the boundary terms of the derivative of the
local energy, `∂ₜφ e - ∂ₜw ⟪∇w, ∇φ⟫`, are nonpositive, because `‖∇ρ_ε‖ < 1` and
`|∂ₜw| ‖∇w‖ ≤ e`. -/
private theorem deriv_coneWeight_mul_energyDensity_sub_le (hε : ε ≠ 0) (t : ℝ) (x : E) :
    deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x -
      deriv (fun s ↦ w s x) t * ⟪∇ (w t) x, ∇ (coneWeight ε 1 R x₀ t) x⟫_ℝ ≤ 0 := by
  rw [(hasDerivAt_coneWeight_time t x).deriv]
  set d := deriv Real.smoothTransition (R - smoothRadius ε x₀ x - 1 * t)
  set a := deriv (fun s ↦ w s x) t
  set g := ∇ (w t) x
  set q := ⟪(smoothRadius ε x₀ x)⁻¹ • (x - x₀), g⟫_ℝ
  have hd : 0 ≤ d := Real.smoothTransition.deriv_nonneg _
  have hinner : ⟪g, ∇ (coneWeight ε 1 R x₀ t) x⟫_ℝ = -d * q := by
    rw [real_inner_comm, inner_gradient_left, (hasFDerivAt_coneWeight_space hε t x).fderiv]
    simp [q, d, inner_smul_left, inner_sub_left]
  have hq : |q| ≤ ‖g‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_inv_smoothRadius_smul_sub_lt_one hε x₀ x).le)
  have haq : a * q ≤ energyDensity w t x := by
    have h1 : a * q ≤ |a| * ‖g‖ := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg a))
    have h2 : |a| * ‖g‖ ≤ (a ^ 2 + ‖g‖ ^ 2) / 2 := by
      linarith [two_mul_le_add_sq |a| ‖g‖, sq_abs a]
    rw [energyDensity]
    nlinarith [sq_nonneg (w t x)]
  rw [hinner]
  calc -d * 1 * energyDensity w t x - a * (-d * q)
      = -(d * (energyDensity w t x - a * q)) := by ring
    _ ≤ 0 := neg_nonpos.2 (mul_nonneg hd (sub_nonneg.2 haq))

/-- The time derivative of the weighted energy density is integrable at every time. -/
private theorem integrable_fderiv_coneEnergyDensity [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) (t : ℝ) :
    Integrable fun x ↦ fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) := by
  have hΦ := contDiff_coneEnergyDensity (R := R) (x₀ := x₀) hw hε
  exact integrable_of_hasDerivAt_of_compact_support (μ := volume)
    (D := fun s x ↦ coneEnergyDensity ε R x₀ w (s, x))
    (ball_mem_nhds t one_pos) (isCompact_closedBall x₀ (R - t + 1))
    (continuous_fderiv_apply_slice_right hΦ t (1, 0))
    (fun x ↦ hasDerivAt_slice_left (hΦ.differentiable one_ne_zero (t, x)))
    fun _ hs _ hx ↦ coneEnergyDensity_eq_zero_of_notMem_closedBall hs hx

/-- **The bound on the source term.** If `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the slice of
the cone at time `t`, then `φ ∂ₜw (∂ₜ²w - Δw + w) ≤ (4|C| + 1) φ e` at time `t`. -/
private theorem coneWeight_mul_source_le {C t : ℝ}
    (hP : ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖)) (x : E) :
    coneWeight ε 1 R x₀ t x * (deriv (fun s ↦ w s x) t * (waveOp w t x + w t x)) ≤
      (4 * |C| + 1) * (coneWeight ε 1 R x₀ t x * energyDensity w t x) := by
  rcases (coneWeight_nonneg (ε := ε) (c := 1) (R := R) (x₀ := x₀) t x).eq_or_lt with h | h
  · simp [← h]
  refine (mul_le_mul_of_nonneg_left ?_ h.le).trans_eq (mul_left_comm _ _ _)
  set a := deriv (fun s ↦ w s x) t
  set g := ‖∇ (w t) x‖
  set e := energyDensity w t x
  have he : e = (a ^ 2 + g ^ 2 + w t x ^ 2) / 2 := rfl
  have hwa : |a| * |w t x| ≤ e := by
    linarith [he, two_mul_le_add_sq |a| |w t x|, sq_abs a, sq_abs (w t x), sq_nonneg g]
  have haa : |a| * |a| ≤ 2 * e := by
    rw [← sq, sq_abs]
    linarith [he, sq_nonneg (w t x), sq_nonneg g]
  have hag : |a| * g ≤ e := by
    linarith [he, two_mul_le_add_sq |a| g, sq_abs a, sq_nonneg (w t x)]
  have hP' : |waveOp w t x| ≤ |C| * (|w t x| + |a| + g) := by
    have hx : x ∈ ball x₀ (R - t) := by
      simpa only [one_mul] using support_coneWeight_subset t (Function.mem_support.mpr h.ne')
    have h1 := hP x hx
    rw [timeDeriv_def, ← norm_gradient_eq_norm_fderiv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc a * (waveOp w t x + w t x) ≤ |a| * (|waveOp w t x| + |w t x|) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_add_le _ _)
    _ ≤ |a| * (|C| * (|w t x| + |a| + g) + |w t x|) := by gcongr
    _ = |C| * (|a| * |w t x| + |a| * |a| + |a| * g) + |a| * |w t x| := by ring
    _ ≤ |C| * (e + 2 * e + e) + e := by gcongr
    _ = (4 * |C| + 1) * e := by ring

/-- **The differential inequality for the local energy.** If `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| +
‖Dw‖)` on the slice of the cone at time `t ≥ 0`, then `∫ ∂ₜ(φ e) ≤ (4|C| + 1) ∫ φ e`. Green's
identity turns `∫ φ (⟪∇w, ∇∂ₜw⟫ + ∂ₜw Δw)` into the flux term `-∫ ∂ₜw ⟪∇w, ∇φ⟫`. -/
private theorem integral_fderiv_coneEnergyDensity_le [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) {C t : ℝ}
    (hP : ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖)) :
    ∫ x, fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) ≤
      (4 * |C| + 1) * ∫ x, coneEnergyDensity ε R x₀ w (t, x) := by
  set φ := coneWeight ε 1 R x₀ t
  set a : E → ℝ := fun y ↦ deriv (fun s ↦ w s y) t
  have hφ : ContDiff ℝ 1 φ := (contDiff_coneWeight hε).comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ 1 a := contDiff_deriv_slice_left (n := 1) hw t
  have hwt := hw.uncurry_left t
  have hv : ContDiff ℝ 1 (fun y ↦ φ y * a y) := hφ.mul ha
  have hvc : HasCompactSupport (fun y ↦ φ y * a y) := (hasCompactSupport_coneWeight t).mul_right
  have hgreen := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun x _ ↦ hwt.contDiffAt) hv hvc
  set Q : E → ℝ := fun x ↦ deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x -
    a x * ⟪∇ (w t) x, ∇ φ x⟫_ℝ + φ x * (a x * (waveOp w t x + w t x))
  have hsplit (x : E) : fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) =
      Q x + ⟪∇ (w t) x, ∇ (fun y ↦ φ y * a y) x⟫_ℝ + φ x * a x * Δ (w t) x := by
    rw [fderiv_coneEnergyDensity_apply hw hε,
      gradient_fun_mul (hφ.differentiable one_ne_zero x) (ha.differentiable one_ne_zero x)]
    simp only [Q, waveOp_def, inner_add_right, real_inner_smul_right, conj_trivial]
    ring
  have hD := integrable_fderiv_coneEnergyDensity (R := R) (x₀ := x₀) hw hε t
  have hB : Integrable fun x ↦ ⟪∇ (w t) x, ∇ (fun y ↦ φ y * a y) x⟫_ℝ :=
    ((hwt.continuous_gradient two_ne_zero).inner (hv.continuous_gradient one_ne_zero))
      |>.integrable_of_hasCompactSupport (hvc.gradient.mono fun x hx h ↦ hx (by simp [h]))
  have hL : Integrable fun x ↦ φ x * a x * Δ (w t) x :=
    (hv.continuous.mul hwt.continuous_laplacian).integrable_of_hasCompactSupport hvc.mul_right
  have hQ : Integrable Q := ((hD.sub hB).sub hL).congr (ae_of_all _ fun x ↦ by
    simp only [Pi.sub_apply, hsplit]; ring)
  have hE : Integrable fun x ↦ coneEnergyDensity ε R x₀ w (t, x) :=
    ((contDiff_coneEnergyDensity hw hε).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_coneWeight t).mul_right
  have hQB : Integrable fun x ↦ Q x + ⟪∇ (w t) x, ∇ (fun y ↦ φ y * a y) x⟫_ℝ := hQ.add hB
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hQB hL, integral_add hQ hB,
    hgreen, neg_add_cancel_right, ← integral_const_mul]
  refine integral_mono hQ (hE.const_mul _) fun x ↦ ?_
  have hflux := deriv_coneWeight_mul_energyDensity_sub_le (w := w) (R := R) (x₀ := x₀) hε t x
  have hsrc := coneWeight_mul_source_le (ε := ε) (R := R) (x₀ := x₀) hP x
  simp only [Q, coneEnergyDensity]
  linarith

/-- Where the data vanish, the weighted energy density vanishes at time `0`. -/
private theorem coneEnergyDensity_time_zero (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0)
    (h₁ : ∀ x ∈ ball x₀ R, timeDeriv w 0 x = 0) (x : E) :
    coneEnergyDensity ε R x₀ w (0, x) = 0 := by
  rcases (coneWeight_nonneg (ε := ε) (c := 1) (R := R) (x₀ := x₀) 0 x).eq_or_lt with h | h
  · simp [coneEnergyDensity, ← h]
  have hx : x ∈ ball x₀ R := by
    simpa using support_coneWeight_subset 0 (Function.mem_support.mpr h.ne')
  have hg : ∇ (w 0) x = 0 :=
    gradient_eq_zero_iff.2 (fderiv_eq_zero_of_eqOn_const ℝ isOpen_ball (c := 0) h₀ hx)
  simp only [timeDeriv_def] at h₁
  simp [coneEnergyDensity, energyDensity, h₀ x hx, h₁ x hx, hg]

/-- **Vanishing of the local energy**, by Grönwall's inequality: if the data vanish on the ball
`B(x₀, R)` and `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the cone, the local energy `∫ φ e`
vanishes at every time `t ≥ 0`. -/
private theorem integral_coneEnergyDensity_eq_zero [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) {C : ℝ}
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0) (h₁ : ∀ x ∈ ball x₀ R, timeDeriv w 0 x = 0)
    {t : ℝ} (ht : 0 ≤ t) : ∫ x, coneEnergyDensity ε R x₀ w (t, x) = 0 := by
  have hI (s : ℝ) := hasDerivAt_integral_coneEnergyDensity (R := R) (x₀ := x₀) hw hε s
  exact eq_zero_of_deriv_le_mul_rpow (p := 1) (a := 0) (b := t) (c := 0) (C := 4 * |C| + 1) le_rfl
    (fun s _ ↦ (hI s).continuousAt.continuousWithinAt)
    (fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (coneWeight_nonneg _ _) (energyDensity_nonneg _ _ _))
    (fun s _ ↦ (hI s).hasDerivWithinAt)
    (fun s hs ↦ by
      simpa only [Real.rpow_one] using integral_fderiv_coneEnergyDensity_le hw hε (hP s hs.1.le))
    (left_mem_Icc.2 ht) (by simp [coneEnergyDensity_time_zero h₀ h₁]) t (right_mem_Icc.2 ht)

/-! ### Finite speed of propagation -/

/-- Finite speed of propagation for a wave inequality, for a function `C²` on all of space-time. -/
private theorem eq_zero_of_abs_waveOp_le_of_contDiff (hw : ContDiff ℝ 2 (uncurry w)) {x₀ : E}
    {R C : ℝ}
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0) (h₁ : ∀ x ∈ ball x₀ R, timeDeriv w 0 x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x₀ (R - t)) : w t x = 0 := by
  borelize E
  rw [mem_ball, dist_eq_norm] at hx
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (R - t - ‖x - x₀‖) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by linarith
  have hpos : 0 < coneWeight ε 1 R x₀ t x := coneWeight_pos_iff.2 (by
    linarith [smoothRadius_le_norm_sub_add_abs ε x₀ x, abs_of_pos hε0])
  have hcont : Continuous fun y ↦ coneEnergyDensity ε R x₀ w (t, y) :=
    (contDiff_coneEnergyDensity hw hε0.ne').continuous.comp (continuous_const.prodMk continuous_id)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y ↦ mul_nonneg (coneWeight_nonneg _ _) (energyDensity_nonneg _ _ _))
    (hcont.integrable_of_hasCompactSupport (hasCompactSupport_coneWeight t).mul_right)).1
    (integral_coneEnergyDensity_eq_zero hw hε0.ne' hP h₀ h₁ ht)
  have he := (mul_eq_zero.1 (congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae) x))
    |>.resolve_left hpos.ne'
  rw [energyDensity] at he
  nlinarith [sq_nonneg (deriv (fun s ↦ w s x) t), sq_nonneg ‖∇ (w t) x‖, sq_nonneg (w t x)]

/-- The closed backward cone `{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}` is compact. -/
private theorem isCompact_setOf_mem_closedBall_sub (x₀ : E) (R : ℝ) :
    IsCompact {p : ℝ × E | 0 ≤ p.1 ∧ p.2 ∈ closedBall x₀ (R - p.1)} := by
  refine ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_closedBall x₀ R)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le (continuous_snd.dist continuous_const) (continuous_const.sub continuous_fst)))
    fun p hp ↦ ?_
  have h := dist_nonneg (x := p.2) (y := x₀)
  have hp2 := mem_closedBall.1 hp.2
  exact ⟨⟨hp.1, by linarith⟩, mem_closedBall.2 (by linarith [hp.1])⟩

/-- A function `C²` at every point of the open backward cone of radius `R` agrees, near every
point of the closed backward cone of a smaller radius `R'`, with a function `C²` on all of
space-time. -/
private theorem exists_contDiff_eventuallyEq_of_contDiffAt
    (hw : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), ContDiffAt ℝ 2 (uncurry w) (t, x))
    {R' : ℝ} (hR : R' < R) :
    ∃ w' : ℝ → E → ℝ, ContDiff ℝ 2 (uncurry w') ∧
      ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R' - t), uncurry w' =ᶠ[𝓝 (t, x)] uncurry w := by
  obtain ⟨g, hg, -, hgw⟩ := (isCompact_setOf_mem_closedBall_sub x₀ R').exists_contDiff_eventuallyEq
    2 fun p hp ↦ hw p.1 hp.1 p.2 (closedBall_subset_ball (by linarith) hp.2)
  exact ⟨curry g, by simpa using hg, fun t ht x hx ↦ by simpa using hgw (t, x) ⟨ht, hx⟩⟩

/-- Two functions of time and space which agree near `(t, x)` have the same value, time
derivative, spatial derivative and wave operator at `(t, x)`. -/
private theorem jet_eq_of_eventuallyEq {w' : ℝ → E → ℝ} {t : ℝ} {x : E}
    (h : uncurry w' =ᶠ[𝓝 (t, x)] uncurry w) :
    w' t x = w t x ∧ timeDeriv w' t x = timeDeriv w t x ∧
      fderiv ℝ (w' t) x = fderiv ℝ (w t) x ∧ waveOp w' t x = waveOp w t x := by
  have hT : (fun s ↦ w' s x) =ᶠ[𝓝 t] fun s ↦ w s x :=
    h.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto' t (t, x) rfl)
  have hX : w' t =ᶠ[𝓝 x] w t :=
    h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto' x (t, x) rfl)
  refine ⟨h.eq_of_nhds, by simpa only [timeDeriv_def] using hT.deriv_eq, hX.fderiv_eq, ?_⟩
  rw [waveOp_def, waveOp_def, hT.deriv.deriv_eq, (laplacian_congr_nhds hX).eq_of_nhds]

omit [FiniteDimensional ℝ E] in
/-- A function `C²` at every point of the closed backward cone is continuous in time on `(0, t]`
at every point `x` of the slice of the cone at time `t`. -/
private theorem continuousOn_Ioc_of_contDiffAt
    (hw : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry w) (t, x))
    {t : ℝ} {x : E} (hx : x ∈ closedBall x₀ (R - t)) :
    ContinuousOn (fun s ↦ w s x) (Ioc 0 t) := fun s hs ↦
  (ContinuousAt.comp (f := fun r : ℝ ↦ (r, x))
    (hw s hs.1.le x (closedBall_subset_closedBall (by linarith [hs.2]) hx)).continuousAt
    (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt

/-- **Finite speed of propagation for a wave inequality.** Let `w` be a function of time and
space which is `C²` at every point of the backward cone `{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}` and
satisfies `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` there. If `w` and `∂ₜw` vanish at time `0` on
the ball `B(x₀, R)`, then `w` vanishes on the whole cone. -/
theorem eq_zero_of_abs_waveOp_le {x₀ : E} {R C : ℝ}
    (hw : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), ContDiffAt ℝ 2 (uncurry w) (t, x))
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0) (h₁ : ∀ x ∈ ball x₀ R, timeDeriv w 0 x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x₀ (R - t)) : w t x = 0 := by
  -- Replace `w` by a globally `C²` function agreeing with it near a slightly smaller cone.
  obtain ⟨R', hR'⟩ : ∃ R', R' = (R + t + dist x x₀) / 2 := ⟨_, rfl⟩
  rw [mem_ball] at hx
  have hR : R' < R := by linarith
  have hx' : x ∈ ball x₀ (R' - t) := mem_ball.2 (by linarith)
  obtain ⟨w', hw', hww'⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hw hR
  have hj := fun s hs y hy ↦ jet_eq_of_eventuallyEq (hww' s hs y hy)
  have h0 {y : E} (hy : y ∈ ball x₀ R') : y ∈ closedBall x₀ (R' - 0) := by
    simpa using ball_subset_closedBall hy
  rw [← (hj t ht x (ball_subset_closedBall hx')).1]
  refine eq_zero_of_abs_waveOp_le_of_contDiff hw' (C := C) (fun s hs y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) ht hx'
  · obtain ⟨e₀, e₁, e₂, e₃⟩ := hj s hs y (ball_subset_closedBall hy)
    rw [e₀, e₁, e₂, e₃]
    exact hP s hs y (ball_subset_ball (by linarith) hy)
  · rw [(hj 0 le_rfl y (h0 hy)).1]
    exact h₀ y (ball_subset_ball hR.le hy)
  · rw [(hj 0 le_rfl y (h0 hy)).2.1]
    exact h₁ y (ball_subset_ball hR.le hy)

/-- **Finite speed of propagation for a wave inequality, closed form.** Let `w` be a function of
time and space which is `C²` at every point of the closed backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}` and satisfies `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the
open backward cone. If `w` and `∂ₜw` vanish at time `0` on the closed ball of radius `R` about
`x₀`, then `w` vanishes on the closed cone. -/
theorem eq_zero_of_abs_waveOp_le_of_mem_closedBall {x₀ : E} {R C : ℝ}
    (hw : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry w) (t, x))
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |waveOp w t x| ≤ C * (|w t x| + |timeDeriv w t x| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ closedBall x₀ R, w 0 x = 0)
    (h₁ : ∀ x ∈ closedBall x₀ R, timeDeriv w 0 x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : w t x = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h₀ x (by simpa using hx)
  exact Real.ContinuousOn.eq_of_eqOn_Ioo (continuousOn_Ioc_of_contDiffAt hw hx) ht
    fun s hs ↦ eq_zero_of_abs_waveOp_le (fun s hs y hy ↦ hw s hs y (ball_subset_closedBall hy))
      hP (fun y hy ↦ h₀ y (ball_subset_closedBall hy))
      (fun y hy ↦ h₁ y (ball_subset_closedBall hy)) hs.1.le
      (mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith [hs.2])))

/-! ### Semilinear equations -/

section Semilinear

variable {u v : ℝ → E → ℝ} {F : ℝ → ℝ → (E →L[ℝ] ℝ) → ℝ} {x₀ : E} {R : ℝ}

/-- For two `C²` solutions of `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the backward cone with a locally
Lipschitz `F`, the difference satisfies the wave inequality of
`TauCeti.eq_zero_of_abs_waveOp_le` for some constant. -/
private theorem exists_abs_waveOp_sub_le (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp u t x = F (u t x) (timeDeriv u t x) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp v t x = F (v t x) (timeDeriv v t x) (fderiv ℝ (v t) x)) :
    ∃ C, ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |waveOp (u - v) t x| ≤
        C * (|(u - v) t x| + |timeDeriv (u - v) t x| + ‖fderiv ℝ ((u - v) t) x‖) := by
  have hjet {w : ℝ → E → ℝ} (hw : ContDiff ℝ 2 (uncurry w)) : Continuous fun p : ℝ × E ↦
      (w p.1 p.2, timeDeriv w p.1 p.2, fderiv ℝ (w p.1) p.2) := by
    simp only [timeDeriv_def]
    exact hw.continuous.prodMk ((hw.deriv_fst (m := 0) (by norm_num)).continuous.prodMk
      (hw.fderiv_slice (m := 0) (by norm_num)).continuous)
  set S := Icc 0 R ×ˢ closedBall x₀ R
  set ju := fun p : ℝ × E ↦ (u p.1 p.2, timeDeriv u p.1 p.2, fderiv ℝ (u p.1) p.2)
  set jv := fun p : ℝ × E ↦ (v p.1 p.2, timeDeriv v p.1 p.2, fderiv ℝ (v p.1) p.2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall x₀ R)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((hS.image (hjet hu)).union (hS.image (hjet hv))) hF.locallyLipschitzOn
  refine ⟨L, fun t ht x hx ↦ ?_⟩
  have hp : (t, x) ∈ S := by
    rw [mem_ball] at hx
    exact ⟨⟨ht, by linarith [dist_nonneg (x := x) (y := x₀)]⟩,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx⟩
  have hdu := (hu.uncurry_left t).differentiable two_ne_zero x
  have hdv := (hv.uncurry_left t).differentiable two_ne_zero x
  have hwave := (hu.uncurry_right x).contDiffAt.waveOp_sub
    (hv.uncurry_right x).contDiffAt
    (hu.uncurry_left t).contDiffAt (hv.uncurry_left t).contDiffAt
  have hdt := ((hu.uncurry_right x).differentiable two_ne_zero t).timeDeriv_sub
    ((hv.uncurry_right x).differentiable two_ne_zero t)
  rw [hwave, hue t ht x hx, hve t ht x hx, ← Real.dist_eq]
  refine (hL.dist_le_mul _ (Or.inl (mem_image_of_mem ju hp)) _
    (Or.inr (mem_image_of_mem jv hp))).trans ?_
  gcongr
  simp only [ju, jv, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ (u t) x),
    hdt, Pi.sub_apply, fderiv_sub hdu hdv]
  have h1 := abs_nonneg (u t x - v t x)
  have h2 := abs_nonneg (timeDeriv u t x - timeDeriv v t x)
  have h3 := norm_nonneg (fderiv ℝ (u t) x - fderiv ℝ (v t) x)
  rw [add_assoc]
  exact (max_le_add_of_nonneg h1 (le_max_of_le_left h2)).trans
    (add_le_add le_rfl (max_le_add_of_nonneg h2 h3))

/-- Finite speed of propagation for semilinear wave equations, for functions `C²` on all of
space-time. -/
private theorem eq_of_waveOp_eq_of_eqOn_initial_of_contDiff (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp u t x = F (u t x) (timeDeriv u t x) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp v t x = F (v t x) (timeDeriv v t x) (fderiv ℝ (v t) x))
    (h₀ : ∀ x ∈ ball x₀ R, u 0 x = v 0 x)
    (h₁ : ∀ x ∈ ball x₀ R, timeDeriv u 0 x = timeDeriv v 0 x)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x₀ (R - t)) : u t x = v t x := by
  obtain ⟨C, hC⟩ := exists_abs_waveOp_sub_le hu hv hF hue hve
  exact sub_eq_zero.1 (eq_zero_of_abs_waveOp_le_of_contDiff (w := u - v) (hu.sub hv) hC
    (fun y hy ↦ sub_eq_zero.2 (h₀ y hy)) (fun y hy ↦ by
      rw [((hu.uncurry_right y).differentiable two_ne_zero 0).timeDeriv_sub
        ((hv.uncurry_right y).differentiable two_ne_zero 0), h₁ y hy, sub_self]) ht hx)

/-- **Finite speed of propagation for semilinear wave equations.** Let `u` and `v` be functions
of time and space which are `C²` at every point of the backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}` and solve `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` there, for a locally
Lipschitz `F`. If their Cauchy data agree on the ball `B(x₀, R)`, then `u` and `v` agree on the
whole cone. -/
theorem eq_of_waveOp_eq_of_eqOn_initial
    (hu : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), ContDiffAt ℝ 2 (uncurry u) (t, x))
    (hv : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), ContDiffAt ℝ 2 (uncurry v) (t, x))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp u t x = F (u t x) (timeDeriv u t x) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp v t x = F (v t x) (timeDeriv v t x) (fderiv ℝ (v t) x))
    (h₀ : EqOn (u 0) (v 0) (ball x₀ R))
    (h₁ : EqOn (timeDeriv u 0) (timeDeriv v 0) (ball x₀ R))
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x₀ (R - t)) : u t x = v t x := by
  -- Replace `u` and `v` by globally `C²` functions agreeing with them near a smaller cone.
  obtain ⟨R', hR'⟩ : ∃ R', R' = (R + t + dist x x₀) / 2 := ⟨_, rfl⟩
  rw [mem_ball] at hx
  have hR : R' < R := by linarith
  have hx' : x ∈ ball x₀ (R' - t) := mem_ball.2 (by linarith)
  obtain ⟨u', hu', huu'⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hu hR
  obtain ⟨v', hv', hvv'⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hv hR
  have hju := fun s hs y hy ↦ jet_eq_of_eventuallyEq (huu' s hs y hy)
  have hjv := fun s hs y hy ↦ jet_eq_of_eventuallyEq (hvv' s hs y hy)
  have h0 {y : E} (hy : y ∈ ball x₀ R') : y ∈ closedBall x₀ (R' - 0) := by
    simpa using ball_subset_closedBall hy
  rw [← (hju t ht x (ball_subset_closedBall hx')).1, ← (hjv t ht x (ball_subset_closedBall hx')).1]
  refine eq_of_waveOp_eq_of_eqOn_initial_of_contDiff hu' hv' hF (fun s hs y hy ↦ ?_)
    (fun s hs y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) ht hx'
  · obtain ⟨e₀, e₁, e₂, e₃⟩ := hju s hs y (ball_subset_closedBall hy)
    rw [e₀, e₁, e₂, e₃]
    exact hue s hs y (ball_subset_ball (by linarith) hy)
  · obtain ⟨e₀, e₁, e₂, e₃⟩ := hjv s hs y (ball_subset_closedBall hy)
    rw [e₀, e₁, e₂, e₃]
    exact hve s hs y (ball_subset_ball (by linarith) hy)
  · rw [(hju 0 le_rfl y (h0 hy)).1, (hjv 0 le_rfl y (h0 hy)).1]
    exact h₀ (ball_subset_ball hR.le hy)
  · rw [(hju 0 le_rfl y (h0 hy)).2.1, (hjv 0 le_rfl y (h0 hy)).2.1]
    exact h₁ (ball_subset_ball hR.le hy)

/-- **Finite speed of propagation for semilinear wave equations, closed form.** Let `u` and `v` be
functions of time and space which are `C²` at every point of the closed backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}` and solve `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the open backward
cone, for a locally Lipschitz `F`. If their Cauchy data agree on the closed ball of radius `R`
about `x₀`, then `u` and `v` agree on the closed cone. -/
theorem eq_of_waveOp_eq_of_eqOn_initial_of_mem_closedBall
    (hu : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry u) (t, x))
    (hv : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry v) (t, x))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp u t x = F (u t x) (timeDeriv u t x) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp v t x = F (v t x) (timeDeriv v t x) (fderiv ℝ (v t) x))
    (h₀ : EqOn (u 0) (v 0) (closedBall x₀ R))
    (h₁ : EqOn (timeDeriv u 0) (timeDeriv v 0) (closedBall x₀ R))
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : u t x = v t x := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h₀ (by simpa using hx)
  exact sub_eq_zero.1 <| Real.ContinuousOn.eq_of_eqOn_Ioo (f := fun s ↦ (u - v) s x) (c := 0)
    ((continuousOn_Ioc_of_contDiffAt hu hx).sub (continuousOn_Ioc_of_contDiffAt hv hx)) ht
    fun s hs ↦ sub_eq_zero.2 <| eq_of_waveOp_eq_of_eqOn_initial
      (fun s hs y hy ↦ hu s hs y (ball_subset_closedBall hy))
      (fun s hs y hy ↦ hv s hs y (ball_subset_closedBall hy)) hF hue hve
      (h₀.mono ball_subset_closedBall) (h₁.mono ball_subset_closedBall) hs.1.le
      (mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith [hs.2])))

/-- **Finite speed of propagation for the semilinear wave and Klein–Gordon equations.** Let `u`
and `v` be functions of time and space which are `C²` at every point of the closed backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}` and solve `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on the open
backward cone, with `p ≥ 1` and a coupling `μ` of either sign. If their Cauchy data agree on the
closed ball of radius `R` about `x₀`, then `u` and `v` agree on the closed cone. -/
theorem eq_of_waveOp_add_mul_add_mul_abs_rpow_mul_eq_zero_of_mem_closedBall
    (hu : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry u) (t, x))
    (hv : ∀ t, 0 ≤ t → ∀ x ∈ closedBall x₀ (R - t), ContDiffAt ℝ 2 (uncurry v) (t, x))
    {m μ p : ℝ} (hp : 1 ≤ p)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp u t x + m ^ 2 * u t x + μ * |u t x| ^ (p - 1) * u t x = 0)
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      waveOp v t x + m ^ 2 * v t x + μ * |v t x| ^ (p - 1) * v t x = 0)
    (h₀ : EqOn (u 0) (v 0) (closedBall x₀ R))
    (h₁ : EqOn (timeDeriv u 0) (timeDeriv v 0) (closedBall x₀ R))
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : u t x = v t x := by
  have hpow : ContDiff ℝ 1 fun z : ℝ ↦ |z| ^ (p - 1) * z := by
    simpa [Real.norm_eq_abs] using contDiff_norm_rpow_smul_self (E := ℝ) (sub_nonneg.2 hp)
  refine eq_of_waveOp_eq_of_eqOn_initial_of_mem_closedBall
    (F := fun z _ _ ↦ -(m ^ 2 * z) - μ * (|z| ^ (p - 1) * z))
    hu hv ?_ (fun t ht x hx ↦ by linear_combination hue t ht x hx)
    (fun t ht x hx ↦ by linear_combination hve t ht x hx) h₀ h₁ ht hx
  exact ((contDiff_const.mul contDiff_fst).neg.sub
    (contDiff_const.mul (hpow.comp contDiff_fst))).locallyLipschitz

end Semilinear

end TauCeti
