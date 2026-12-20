/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.SymmetricHyperbolic.ConeWeight
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite speed of propagation for classical wave equations

On a finite-dimensional real inner product space `E`, a classical solution of a semilinear wave
equation at a point `(t, x)` with `t ≥ 0` only depends on its Cauchy data on the ball
`B(x, t)`. This file proves the statement for jointly `C²` functions `u : ℝ → E → ℝ`, by the
local energy method.

## Main statements

* `TauCeti.eq_zero_of_abs_wave_le`: if `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the backward
  cone `{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}` and `w`, `∂ₜw` vanish at time `0` on `B(x₀, R)`, then
  `w` vanishes on the cone.
* `TauCeti.eq_zero_of_abs_wave_le_of_mem_closedBall`: the same with data on the closed ball and
  the conclusion on the closed cone `{‖x - x₀‖ ≤ R - t}`.
* `TauCeti.eq_of_wave_eq`, `TauCeti.eq_of_wave_eq_of_mem_closedBall`: two `C²` solutions of
  `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the cone, with `F` locally Lipschitz, whose Cauchy data agree on
  the (closed) ball agree on the (closed) cone.
* `TauCeti.eq_of_nlw_of_mem_closedBall`: the case of the semilinear wave and Klein–Gordon equation
  `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` with `p ≥ 1`, for either sign of `μ`.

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
needed. The closed form follows by continuity along the segment from the vertex, and the
semilinear forms apply the first statement to the difference of two solutions, for which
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : ℝ → E → ℝ}

/-! ### Derivatives of a jointly `C²` function of time and space -/

/-- The time slices of a jointly `Cⁿ` function of time and space are `Cⁿ`. -/
private theorem contDiff_slice {n : WithTop ℕ∞} (hw : ContDiff ℝ n (uncurry w)) (t : ℝ) :
    ContDiff ℝ n (w t) :=
  hw.comp (contDiff_const.prodMk contDiff_id)

/-- The time curves of a jointly `Cⁿ` function of time and space are `Cⁿ`. -/
private theorem contDiff_curve {n : WithTop ℕ∞} (hw : ContDiff ℝ n (uncurry w)) (x : E) :
    ContDiff ℝ n (fun s ↦ w s x) :=
  hw.comp (contDiff_id.prodMk contDiff_const)

/-- The time derivative of `w` at `(t, x)` is the derivative of `uncurry w` along `(1, 0)`. -/
private theorem deriv_eq_fderiv_uncurry (hw : Differentiable ℝ (uncurry w)) (t : ℝ) (x : E) :
    deriv (fun s ↦ w s x) t = fderiv ℝ (uncurry w) (t, x) (1, 0) :=
  (hasDerivAt_parameterCurve_uncurry (hw (t, x))).deriv

/-- The spatial derivative of `w t` at `x` is the derivative of `uncurry w` restricted to the
spatial factor. -/
private theorem fderiv_eq_fderiv_uncurry (hw : Differentiable ℝ (uncurry w)) (t : ℝ) (x : E) :
    fderiv ℝ (w t) x = (fderiv ℝ (uncurry w) (t, x)).comp (.inr ℝ ℝ E) :=
  (fderiv_timeSlice (hw (t, x))).trans (spatialFDeriv_def _ _ _)

/-- The time derivative of a `C^(n+1)` function of time and space is `C^n`. -/
private theorem contDiff_uncurry_deriv {n : ℕ} (hw : ContDiff ℝ (n + 1) (uncurry w)) :
    ContDiff ℝ n (fun p : ℝ × E ↦ deriv (fun s ↦ w s p.2) p.1) := by
  have h := hw.differentiable (by simp)
  simp_rw [deriv_eq_fderiv_uncurry h]
  exact (hw.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

/-- The spatial derivative of a `C^(n+1)` function of time and space is `C^n`. -/
private theorem contDiff_uncurry_fderiv {n : ℕ} (hw : ContDiff ℝ (n + 1) (uncurry w)) :
    ContDiff ℝ n (fun p : ℝ × E ↦ fderiv ℝ (w p.1) p.2) := by
  have h := hw.differentiable (by simp)
  simp_rw [fderiv_eq_fderiv_uncurry h]
  exact (hw.fderiv_right (m := n) (by simp)).clm_comp contDiff_const

variable [FiniteDimensional ℝ E]

/-- The spatial gradient of a `C^(n+1)` function of time and space is `C^n`. -/
private theorem contDiff_uncurry_gradient {n : ℕ} (hw : ContDiff ℝ (n + 1) (uncurry w)) :
    ContDiff ℝ n (fun p : ℝ × E ↦ ∇ (w p.1) p.2) := by
  simp_rw [gradient]
  exact (toDual ℝ E).symm.contDiff.comp (contDiff_uncurry_fderiv hw)


/-- For a jointly `C²` function, the time derivative of the spatial gradient at `x` is the
gradient of the time derivative. -/
private theorem hasDerivAt_gradient (hw : ContDiff ℝ 2 (uncurry w)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ ∇ (w s) x) (∇ (fun y ↦ deriv (fun s ↦ w s y) t) x) t := by
  have hG := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (G := uncurry w)
    (W := fun y ↦ deriv (fun s ↦ w s y) t) (t := t) (x := x)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact hw.contDiffAt)
    (Eventually.of_forall fun z ↦
      ((contDiff_curve hw z).differentiable two_ne_zero t).hasDerivAt)
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hG

/-! ### The local energy -/

/-- The energy density `(|∂ₜw|² + ‖∇w‖² + w²) / 2` of `w` at `(t, x)`. -/
private def energyDensity (w : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (deriv (fun s ↦ w s x) t ^ 2 + ‖∇ (w t) x‖ ^ 2 + w t x ^ 2) / 2

/-- The energy density of a jointly `C²` function is jointly `C¹`. -/
private theorem contDiff_energyDensity (hw : ContDiff ℝ 2 (uncurry w)) :
    ContDiff ℝ 1 (uncurry (energyDensity w)) :=
  ((((contDiff_uncurry_deriv (n := 1) hw).pow 2).add
    ((contDiff_uncurry_gradient (n := 1) hw).norm_sq ℝ)).add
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
  have hc := contDiff_curve hw x
  have hd : HasDerivAt (fun s ↦ deriv (fun r ↦ w r x) s) (deriv (deriv fun s ↦ w s x) t) t :=
    ((contDiff_succ_iff_deriv.1 hc).2.2.differentiable one_ne_zero t).hasDerivAt
  have hb : HasDerivAt (fun s ↦ w s x) (deriv (fun s ↦ w s x) t) t :=
    (hc.differentiable two_ne_zero t).hasDerivAt
  unfold energyDensity
  convert (((hd.fun_pow 2).add (hasDerivAt_gradient hw t x).norm_sq).add
    (hb.fun_pow 2)).div_const 2 using 1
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Near time `t`, the weight vanishes outside the closed ball of radius `R - t + 1`. -/
private theorem coneWeight_eq_zero_of_notMem_closedBall {s t : ℝ} (hs : s ∈ ball t 1) {x : E}
    (hx : x ∉ closedBall x₀ (R - t + 1)) : coneWeight ε 1 R x₀ s x = 0 := by
  rw [mem_ball, Real.dist_eq, abs_lt] at hs
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact coneWeight_eq_zero_of_le (by linarith)

/-- The time derivative of the weighted energy density. -/
private theorem fderiv_coneEnergyDensity_apply (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0)
    (t : ℝ) (x : E) :
    fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) =
      deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x +
        coneWeight ε 1 R x₀ t x *
          (deriv (fun s ↦ w s x) t * deriv (deriv fun s ↦ w s x) t +
            ⟪∇ (w t) x, ∇ (fun y ↦ deriv (fun s ↦ w s y) t) x⟫_ℝ +
            w t x * deriv (fun s ↦ w s x) t) :=
  (timeFDeriv_apply _ _ _).symm.trans <| (hasDerivAt_parameterCurve
    ((contDiff_coneEnergyDensity hw hε).differentiable one_ne_zero (t, x))).unique
    ((hasDerivAt_coneWeight_time t x).differentiableAt.hasDerivAt.mul
      (hasDerivAt_energyDensity hw t x))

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
    (fun s _ x ↦ timeFDeriv_apply (coneEnergyDensity ε R x₀ w) s x ▸
      hasDerivAt_parameterCurve (hΦ.differentiable one_ne_zero (s, x)))
    fun s hs x hx ↦ by
      simp only [coneEnergyDensity, coneWeight_eq_zero_of_notMem_closedBall hs hx, zero_mul]

/-- **The sign of the flux.** On the cone of speed one, the boundary terms of the derivative of the
local energy, `∂ₜφ e - ∂ₜw ⟪∇w, ∇φ⟫`, are nonpositive, because `‖∇ρ_ε‖ < 1` and
`|∂ₜw| ‖∇w‖ ≤ e`. -/
private theorem deriv_coneWeight_mul_energyDensity_sub_le (hε : ε ≠ 0) (t : ℝ) (x : E) :
    deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x -
      deriv (fun s ↦ w s x) t * ⟪∇ (w t) x, ∇ (coneWeight ε 1 R x₀ t) x⟫_ℝ ≤ 0 := by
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
      nlinarith [sq_nonneg (|a| - ‖g‖), sq_abs a]
    rw [energyDensity]
    nlinarith [sq_nonneg (w t x)]
  rw [(hasDerivAt_coneWeight_time t x).deriv, hinner]
  nlinarith

/-- The arithmetic behind the bound on the source term: if `|P| ≤ C (|w| + |a| + |g|)`, then
`a (P + w) ≤ (4|C| + 1) e` for the energy `e = (a² + g² + w²) / 2`. -/
private theorem mul_add_le_energy {a g w P C : ℝ} (hg : 0 ≤ g) (hP : |P| ≤ C * (|w| + |a| + g)) :
    a * (P + w) ≤ (4 * |C| + 1) * ((a ^ 2 + g ^ 2 + w ^ 2) / 2) := by
  obtain ⟨e, he⟩ : ∃ e, e = (a ^ 2 + g ^ 2 + w ^ 2) / 2 := ⟨_, rfl⟩
  rw [← he]
  have hwa : |a| * |w| ≤ e := by nlinarith [sq_nonneg (|a| - |w|), sq_abs a, sq_abs w]
  have haa : |a| * |a| ≤ 2 * e := by nlinarith [sq_abs a, sq_nonneg w, sq_nonneg g]
  have hag : |a| * g ≤ e := by nlinarith [sq_nonneg (|a| - g), sq_abs a, sq_nonneg w]
  have hP' : |P| ≤ |C| * (|w| + |a| + g) :=
    hP.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc a * (P + w) ≤ |a| * (|P| + |w|) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_add_le P w)
    _ ≤ |a| * (|C| * (|w| + |a| + g) + |w|) := by gcongr
    _ = |C| * (|a| * |w| + |a| * |a| + |a| * g) + |a| * |w| := by ring
    _ ≤ |C| * (e + 2 * e + e) + e := by gcongr
    _ = (4 * |C| + 1) * e := by ring

/-- Outside the closed ball of radius `R - t + 1`, the time derivative of the weighted energy
density vanishes at time `t`. -/
private theorem fderiv_coneEnergyDensity_apply_eq_zero (hw : ContDiff ℝ 2 (uncurry w))
    (hε : ε ≠ 0) {t : ℝ} {x : E} (hx : x ∉ closedBall x₀ (R - t + 1)) :
    fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) = 0 := by
  have h0 : HasDerivAt (fun s ↦ coneEnergyDensity ε R x₀ w (s, x)) 0 t :=
    (hasDerivAt_const t 0).congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds t one_pos)
      fun s hs ↦ by simp [coneEnergyDensity, coneWeight_eq_zero_of_notMem_closedBall hs hx])
  exact (timeFDeriv_apply _ _ _).symm.trans ((hasDerivAt_parameterCurve
    ((contDiff_coneEnergyDensity hw hε).differentiable one_ne_zero (t, x))).unique h0)

/-- The time derivative of the weighted energy density is integrable at every time. -/
private theorem integrable_fderiv_coneEnergyDensity [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) (t : ℝ) :
    Integrable fun x ↦ fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) :=
  (((contDiff_coneEnergyDensity hw hε).continuous_fderiv one_ne_zero).clm_apply
    continuous_const |>.comp (continuous_const.prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (.intro (isCompact_closedBall x₀ (R - t + 1))
      fun _ hx ↦ fderiv_coneEnergyDensity_apply_eq_zero hw hε hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Where the weight is positive at time `t`, the point lies in the slice `B(x₀, R - t)` of the
cone. -/
private theorem mem_ball_of_coneWeight_pos {t : ℝ} {x : E} (h : 0 < coneWeight ε 1 R x₀ t x) :
    x ∈ ball x₀ (R - t) := by
  rw [mem_ball, dist_eq_norm]
  linarith [coneWeight_pos_iff.1 h, norm_sub_le_smoothRadius ε x₀ x]

/-- **The bound on the source term.** If `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the slice of
the cone at time `t`, then `φ ∂ₜw (∂ₜ²w - Δw + w) ≤ (4|C| + 1) φ e` at time `t`. -/
private theorem coneWeight_mul_source_le {C t : ℝ}
    (hP : ∀ x ∈ ball x₀ (R - t), |deriv (deriv fun s ↦ w s x) t - Δ (w t) x| ≤
      C * (|w t x| + |deriv (fun s ↦ w s x) t| + ‖fderiv ℝ (w t) x‖)) (x : E) :
    coneWeight ε 1 R x₀ t x * (deriv (fun s ↦ w s x) t *
      (deriv (deriv fun s ↦ w s x) t - Δ (w t) x + w t x)) ≤
      (4 * |C| + 1) * (coneWeight ε 1 R x₀ t x * energyDensity w t x) := by
  rcases (coneWeight_nonneg (ε := ε) (c := 1) (R := R) (x₀ := x₀) t x).eq_or_lt with h | h
  · simp [← h]
  refine (mul_le_mul_of_nonneg_left ?_ h.le).trans_eq (mul_left_comm _ _ _)
  rw [energyDensity]
  exact mul_add_le_energy (norm_nonneg _)
    (norm_gradient_eq_norm_fderiv (w t) x ▸ hP x (mem_ball_of_coneWeight_pos h))

/-- **The differential inequality for the local energy.** If `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| +
‖Dw‖)` on the slice of the cone at time `t ≥ 0`, then `∫ ∂ₜ(φ e) ≤ (4|C| + 1) ∫ φ e`. Green's
identity turns `∫ φ (⟪∇w, ∇∂ₜw⟫ + ∂ₜw Δw)` into the flux term `-∫ ∂ₜw ⟪∇w, ∇φ⟫`. -/
private theorem integral_fderiv_coneEnergyDensity_le [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) {C t : ℝ}
    (hP : ∀ x ∈ ball x₀ (R - t), |deriv (deriv fun s ↦ w s x) t - Δ (w t) x| ≤
      C * (|w t x| + |deriv (fun s ↦ w s x) t| + ‖fderiv ℝ (w t) x‖)) :
    ∫ x, fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) ≤
      (4 * |C| + 1) * ∫ x, coneEnergyDensity ε R x₀ w (t, x) := by
  set φ := coneWeight ε 1 R x₀ t
  set a : E → ℝ := fun y ↦ deriv (fun s ↦ w s y) t
  have hφ : ContDiff ℝ 1 φ := (contDiff_coneWeight hε).comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ 1 a :=
    (contDiff_uncurry_deriv (n := 1) hw).comp (contDiff_const.prodMk contDiff_id)
  have hwt := contDiff_slice hw t
  have hv : ContDiff ℝ 1 (fun y ↦ φ y * a y) := hφ.mul ha
  have hvc : HasCompactSupport (fun y ↦ φ y * a y) := (hasCompactSupport_coneWeight t).mul_right
  have hgreen := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun x _ ↦ hwt.contDiffAt) hv hvc
  set Q : E → ℝ := fun x ↦ deriv (fun s ↦ coneWeight ε 1 R x₀ s x) t * energyDensity w t x -
    a x * ⟪∇ (w t) x, ∇ φ x⟫_ℝ +
      φ x * (a x * (deriv (deriv fun s ↦ w s x) t - Δ (w t) x + w t x))
  have hsplit (x : E) : fderiv ℝ (coneEnergyDensity ε R x₀ w) (t, x) (1, 0) =
      Q x + ⟪∇ (w t) x, ∇ (fun y ↦ φ y * a y) x⟫_ℝ + φ x * a x * Δ (w t) x := by
    rw [fderiv_coneEnergyDensity_apply hw hε,
      gradient_fun_mul (hφ.differentiable one_ne_zero x) (ha.differentiable one_ne_zero x)]
    simp only [Q, inner_add_right, real_inner_smul_right, conj_trivial]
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
    (h₁ : ∀ x ∈ ball x₀ R, deriv (fun s ↦ w s x) 0 = 0) (x : E) :
    coneEnergyDensity ε R x₀ w (0, x) = 0 := by
  rcases (coneWeight_nonneg (ε := ε) (c := 1) (R := R) (x₀ := x₀) 0 x).eq_or_lt with h | h
  · simp [coneEnergyDensity, ← h]
  have hx : x ∈ ball x₀ R := by simpa using mem_ball_of_coneWeight_pos h
  have hg : ∇ (w 0) x = 0 := by
    have h0 : w 0 =ᶠ[𝓝 x] fun _ ↦ 0 := eventually_of_mem (isOpen_ball.mem_nhds hx) h₀
    rw [gradient_eq_zero_iff, h0.fderiv_eq, fderiv_const_apply]
  simp [coneEnergyDensity, energyDensity, h₀ x hx, h₁ x hx, hg]

/-- **Vanishing of the local energy**, by Grönwall's inequality: if the data vanish on the ball
`B(x₀, R)` and `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the cone, the local energy `∫ φ e`
vanishes at every time `t ≥ 0`. -/
private theorem integral_coneEnergyDensity_eq_zero [MeasurableSpace E] [BorelSpace E]
    (hw : ContDiff ℝ 2 (uncurry w)) (hε : ε ≠ 0) {C : ℝ}
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), |deriv (deriv fun s ↦ w s x) t - Δ (w t) x| ≤
      C * (|w t x| + |deriv (fun s ↦ w s x) t| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0) (h₁ : ∀ x ∈ ball x₀ R, deriv (fun s ↦ w s x) 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : ∫ x, coneEnergyDensity ε R x₀ w (t, x) = 0 := by
  have hI (s : ℝ) := hasDerivAt_integral_coneEnergyDensity (R := R) (x₀ := x₀) hw hε s
  have hle := le_gronwallBound_of_liminf_deriv_right_le (δ := 0) (ε := 0) (b := t)
    (fun s _ ↦ (hI s).continuousAt.continuousWithinAt)
    (fun s _ r hr ↦ by simpa [slope_def_field, div_eq_inv_mul] using
      (hI s).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [coneEnergyDensity_time_zero h₀ h₁])
    (fun s hs ↦ by simpa using integral_fderiv_coneEnergyDensity_le hw hε (hP s hs.1)) t
    ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hle
  exact le_antisymm hle (integral_nonneg fun x ↦
    mul_nonneg (coneWeight_nonneg _ _) (energyDensity_nonneg _ _ _))

/-! ### Finite speed of propagation -/

/-- **Finite speed of propagation for a wave inequality.** Let `w` be a jointly `C²` function of
time and space with `|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}`. If `w` and `∂ₜw` vanish at time `0` on the ball
`B(x₀, R)`, then `w` vanishes on the whole cone. -/
theorem eq_zero_of_abs_wave_le (hw : ContDiff ℝ 2 (uncurry w)) {x₀ : E} {R C : ℝ}
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), |deriv (deriv fun s ↦ w s x) t - Δ (w t) x| ≤
      C * (|w t x| + |deriv (fun s ↦ w s x) t| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ ball x₀ R, w 0 x = 0) (h₁ : ∀ x ∈ ball x₀ R, deriv (fun s ↦ w s x) 0 = 0)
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

/-- **Finite speed of propagation for a wave inequality, closed form.** If `w` and `∂ₜw` vanish
at time `0` on the closed ball of radius `R` about `x₀`, and
`|∂ₜ²w - Δw| ≤ C (|w| + |∂ₜw| + ‖Dw‖)` on the open backward cone, then `w` vanishes on the
closed cone `{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}`. -/
theorem eq_zero_of_abs_wave_le_of_mem_closedBall (hw : ContDiff ℝ 2 (uncurry w)) {x₀ : E}
    {R C : ℝ}
    (hP : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), |deriv (deriv fun s ↦ w s x) t - Δ (w t) x| ≤
      C * (|w t x| + |deriv (fun s ↦ w s x) t| + ‖fderiv ℝ (w t) x‖))
    (h₀ : ∀ x ∈ closedBall x₀ R, w 0 x = 0)
    (h₁ : ∀ x ∈ closedBall x₀ R, deriv (fun s ↦ w s x) 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : w t x = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h₀ x (by simpa using hx)
  rw [mem_closedBall, dist_eq_norm] at hx
  have hR : 0 < R := by linarith [norm_nonneg (x - x₀)]
  -- Along `λ ↦ (λ t, x₀ + λ (x - x₀))`, the points with `0 < λ < 1` lie in the open cone.
  set g : ℝ → ℝ := fun l ↦ w (l * t) (x₀ + l • (x - x₀))
  have hg : Continuous g := hw.continuous.comp
    ((continuous_id.mul continuous_const).prodMk (continuous_const.add
      (continuous_id.smul continuous_const)))
  have hzero : Ioo 0 1 ⊆ {l | g l = 0} := fun l hl ↦ by
    refine eq_zero_of_abs_wave_le hw hP (fun y hy ↦ h₀ y (ball_subset_closedBall hy))
      (fun y hy ↦ h₁ y (ball_subset_closedBall hy)) (by nlinarith [hl.1]) ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hl.1]
    nlinarith [hl.1, hl.2]
  have h1 := (isClosed_eq hg continuous_const).closure_subset_iff.2 hzero
    (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  simpa [g] using h1

/-! ### Semilinear equations -/

section Semilinear

variable {u v : ℝ → E → ℝ} {F : ℝ → ℝ → (E →L[ℝ] ℝ) → ℝ} {x₀ : E} {R : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The time derivative of a difference of `C¹` functions is the difference of the time
derivatives. -/
private theorem deriv_sub_eq (hu : ContDiff ℝ 1 (uncurry u)) (hv : ContDiff ℝ 1 (uncurry v))
    (t : ℝ) (x : E) :
    deriv (fun s ↦ u s x - v s x) t = deriv (fun s ↦ u s x) t - deriv (fun s ↦ v s x) t :=
  deriv_fun_sub ((contDiff_curve hu x).differentiable one_ne_zero t)
    ((contDiff_curve hv x).differentiable one_ne_zero t)

/-- The wave operator of a difference of `C²` functions is the difference of the wave
operators. -/
private theorem wave_sub_eq (hu : ContDiff ℝ 2 (uncurry u)) (hv : ContDiff ℝ 2 (uncurry v))
    (t : ℝ) (x : E) :
    deriv (deriv fun s ↦ u s x - v s x) t - Δ (fun y ↦ u t y - v t y) x =
      (deriv (deriv fun s ↦ u s x) t - Δ (u t) x) -
        (deriv (deriv fun s ↦ v s x) t - Δ (v t) x) := by
  have hc (w : ℝ → E → ℝ) (hw : ContDiff ℝ 2 (uncurry w)) :
      DifferentiableAt ℝ (deriv fun s ↦ w s x) t :=
    (contDiff_succ_iff_deriv.1 (contDiff_curve hw x)).2.2.differentiable
      one_ne_zero t
  have hd : deriv (fun s ↦ u s x - v s x) = fun r ↦
      deriv (fun s ↦ u s x) r - deriv (fun s ↦ v s x) r :=
    funext (deriv_sub_eq (hu.of_le one_le_two) (hv.of_le one_le_two) · x)
  have hΔ : Δ (fun y ↦ u t y - v t y) x = Δ (u t) x - Δ (v t) x :=
    (contDiff_slice hu t).contDiffAt.laplacian_sub (contDiff_slice hv t).contDiffAt
  rw [hd, deriv_fun_sub (hc u hu) (hc v hv), hΔ]
  ring

omit [FiniteDimensional ℝ E] in
/-- The jet `(w, ∂ₜw, Dw)` of a `C¹` function of time and space is continuous. -/
private theorem continuous_jet {w : ℝ → E → ℝ} (hw : ContDiff ℝ 1 (uncurry w)) :
    Continuous fun p : ℝ × E ↦ (w p.1 p.2, deriv (fun s ↦ w s p.2) p.1, fderiv ℝ (w p.1) p.2) :=
  hw.continuous.prodMk ((contDiff_uncurry_deriv (n := 0) hw).continuous.prodMk
    (contDiff_uncurry_fderiv (n := 0) hw).continuous)

/-- For two `C²` solutions of `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the backward cone with a locally
Lipschitz `F`, the difference satisfies the wave inequality of
`TauCeti.eq_zero_of_abs_wave_le` for some constant. -/
private theorem exists_abs_wave_sub_le (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ u s x) t - Δ (u t) x =
      F (u t x) (deriv (fun s ↦ u s x) t) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ v s x) t - Δ (v t) x =
      F (v t x) (deriv (fun s ↦ v s x) t) (fderiv ℝ (v t) x)) :
    ∃ C, ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t),
      |deriv (deriv fun s ↦ u s x - v s x) t - Δ (fun y ↦ u t y - v t y) x| ≤
        C * (|u t x - v t x| + |deriv (fun s ↦ u s x - v s x) t| +
          ‖fderiv ℝ (fun y ↦ u t y - v t y) x‖) := by
  set S := Icc 0 R ×ˢ closedBall x₀ R
  set ju := fun p : ℝ × E ↦ (u p.1 p.2, deriv (fun s ↦ u s p.2) p.1, fderiv ℝ (u p.1) p.2)
  set jv := fun p : ℝ × E ↦ (v p.1 p.2, deriv (fun s ↦ v s p.2) p.1, fderiv ℝ (v p.1) p.2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall x₀ R)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((hS.image (continuous_jet (hu.of_le one_le_two))).union
      (hS.image (continuous_jet (hv.of_le one_le_two)))) hF.locallyLipschitzOn
  refine ⟨L, fun t ht x hx ↦ ?_⟩
  have hp : (t, x) ∈ S := by
    rw [mem_ball] at hx
    exact ⟨⟨ht, by linarith [dist_nonneg (x := x) (y := x₀)]⟩,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx⟩
  have hdu := (contDiff_slice hu t).differentiable two_ne_zero x
  have hdv := (contDiff_slice hv t).differentiable two_ne_zero x
  rw [wave_sub_eq hu hv, hue t ht x hx, hve t ht x hx, deriv_sub_eq (hu.of_le one_le_two)
    (hv.of_le one_le_two), fderiv_fun_sub hdu hdv, ← Real.dist_eq]
  refine (hL.dist_le_mul _ (Or.inl (mem_image_of_mem ju hp)) _
    (Or.inr (mem_image_of_mem jv hp))).trans ?_
  gcongr
  simp only [ju, jv, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ (u t) x)]
  have h1 := abs_nonneg (u t x - v t x)
  have h2 := abs_nonneg (deriv (fun s ↦ u s x) t - deriv (fun s ↦ v s x) t)
  have h3 := norm_nonneg (fderiv ℝ (u t) x - fderiv ℝ (v t) x)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- **Finite speed of propagation for semilinear wave equations.** Let `u` and `v` be jointly
`C²` solutions of `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the backward cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ < R - t}`, for a locally Lipschitz `F`. If their Cauchy data agree on
the ball `B(x₀, R)`, then `u` and `v` agree on the whole cone. -/
theorem eq_of_wave_eq (hu : ContDiff ℝ 2 (uncurry u)) (hv : ContDiff ℝ 2 (uncurry v))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ u s x) t - Δ (u t) x =
      F (u t x) (deriv (fun s ↦ u s x) t) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ v s x) t - Δ (v t) x =
      F (v t x) (deriv (fun s ↦ v s x) t) (fderiv ℝ (v t) x))
    (h₀ : ∀ x ∈ ball x₀ R, u 0 x = v 0 x)
    (h₁ : ∀ x ∈ ball x₀ R, deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ ball x₀ (R - t)) : u t x = v t x := by
  obtain ⟨C, hC⟩ := exists_abs_wave_sub_le hu hv hF hue hve
  exact sub_eq_zero.1 (eq_zero_of_abs_wave_le (w := fun t x ↦ u t x - v t x) (hu.sub hv) hC
    (fun y hy ↦ sub_eq_zero.2 (h₀ y hy)) (fun y hy ↦ by
      rw [deriv_sub_eq (hu.of_le one_le_two) (hv.of_le one_le_two), h₁ y hy, sub_self]) ht hx)

/-- **Finite speed of propagation for semilinear wave equations, closed form.** Let `u` and `v` be
jointly `C²` solutions of `∂ₜ²u - Δu = F(u, ∂ₜu, Du)` on the open backward cone, for a locally
Lipschitz `F`. If their Cauchy data agree on the closed ball of radius `R` about `x₀`, then `u`
and `v` agree on the closed cone `{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}`. -/
theorem eq_of_wave_eq_of_mem_closedBall (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hF : LocallyLipschitz fun q : ℝ × ℝ × (E →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ u s x) t - Δ (u t) x =
      F (u t x) (deriv (fun s ↦ u s x) t) (fderiv ℝ (u t) x))
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ v s x) t - Δ (v t) x =
      F (v t x) (deriv (fun s ↦ v s x) t) (fderiv ℝ (v t) x))
    (h₀ : ∀ x ∈ closedBall x₀ R, u 0 x = v 0 x)
    (h₁ : ∀ x ∈ closedBall x₀ R, deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : u t x = v t x := by
  obtain ⟨C, hC⟩ := exists_abs_wave_sub_le hu hv hF hue hve
  exact sub_eq_zero.1 (eq_zero_of_abs_wave_le_of_mem_closedBall (w := fun t x ↦ u t x - v t x)
    (hu.sub hv) hC (fun y hy ↦ sub_eq_zero.2 (h₀ y hy)) (fun y hy ↦ by
      rw [deriv_sub_eq (hu.of_le one_le_two) (hv.of_le one_le_two), h₁ y hy, sub_self]) ht hx)

/-- **Finite speed of propagation for the semilinear wave and Klein–Gordon equations.** Let `u`
and `v` be jointly `C²` solutions of `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on the open backward
cone, with `p ≥ 1` and a coupling `μ` of either sign. If their Cauchy data agree on the closed ball
of radius `R` about `x₀`, then `u` and `v` agree on the closed cone
`{(t, x) : t ≥ 0, ‖x - x₀‖ ≤ R - t}`. -/
theorem eq_of_nlw_of_mem_closedBall (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v)) {m μ p : ℝ} (hp : 1 ≤ p)
    (hue : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ u s x) t - Δ (u t) x +
      m ^ 2 * u t x + μ * |u t x| ^ (p - 1) * u t x = 0)
    (hve : ∀ t, 0 ≤ t → ∀ x ∈ ball x₀ (R - t), deriv (deriv fun s ↦ v s x) t - Δ (v t) x +
      m ^ 2 * v t x + μ * |v t x| ^ (p - 1) * v t x = 0)
    (h₀ : ∀ x ∈ closedBall x₀ R, u 0 x = v 0 x)
    (h₁ : ∀ x ∈ closedBall x₀ R, deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ closedBall x₀ (R - t)) : u t x = v t x := by
  have hpow : ContDiff ℝ 1 fun z : ℝ ↦ |z| ^ (p - 1) * z := by
    simpa [Real.norm_eq_abs] using contDiff_norm_rpow_smul_self (E := ℝ) (sub_nonneg.2 hp)
  refine eq_of_wave_eq_of_mem_closedBall (F := fun z _ _ ↦ -(m ^ 2 * z) - μ * (|z| ^ (p - 1) * z))
    hu hv ?_ (fun t ht x hx ↦ by linear_combination hue t ht x hx)
    (fun t ht x hx ↦ by linear_combination hve t ht x hx) h₀ h₁ ht hx
  exact ((contDiff_const.mul contDiff_fst).neg.sub
    (contDiff_const.mul (hpow.comp contDiff_fst))).locallyLipschitz

end Semilinear

end TauCeti
