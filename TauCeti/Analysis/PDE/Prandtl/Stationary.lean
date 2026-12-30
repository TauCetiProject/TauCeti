/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.NormalDilationMap
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The stationary Prandtl equations

The stationary Prandtl equations describe the velocity `(U, V)` of a steady two-dimensional flow of
small viscosity in the thin layer next to a wall `{y = 0}`, with `x` the coordinate along the wall
and `y` the rescaled distance to it. With viscosity `ν` and pressure gradient `∂ₓ p_E` of the outer
flow they read

`U ∂ₓU + V ∂_yU - ν ∂_y²U = -∂ₓ p_E(x)`, `∂ₓU + ∂_yV = 0`.

The pressure is a datum, since it does not vary across the layer. This file defines the classical
solutions of these interior equations on an open set of points `(x, y)`. The conditions `U = V = 0`
at the wall and `U → U_E` as `y → ∞` are not part of the definition.

## Main declarations

* `TauCeti.IsStationaryPrandtlSolution`: classical solutions on an open set.
* `TauCeti.isStationaryPrandtlSolution_const`: a uniform flow is a solution with constant pressure.
* `TauCeti.IsStationaryPrandtlSolution.rescale`,
  `TauCeti.isStationaryPrandtlSolution_iff_viscosity_one`: the change of variables
  `Y = y / √ν`, `V' = V / √ν` converts the system to viscosity one.
* `TauCeti.IsStationaryPrandtlSolution.snd_eq_sub_intervalIntegral`, and
  `TauCeti.snd_eq_sub_intervalIntegral_of_deriv_add_deriv_eq_zero` for every velocity field that
  satisfies the divergence equation, stationary or not: the normal velocity is recovered from its
  limit at the lower end of a vertical segment and `∂ₓU`. If `∂ₓU(x, ·)` is integrable on `(0, y]`
  and `V(x, s) → 0` as `s ↓ 0`, then `V(x, y) = -∫₀^y ∂ₓU(x, s) ds`. For a stationary solution the
  segment `{x} × (0, y]` has to lie in the domain.

## References

* L. Prandtl, *Über Flüssigkeitsbewegung bei sehr kleiner Reibung*, Verhandlungen des III.
  Internationalen Mathematiker-Kongresses, Heidelberg, 1904.
* S. Iyer, N. Masmoudi, *Global-in-x stability of steady Prandtl expansions for 2D Navier–Stokes
  flows*, arXiv:2008.12347, equations (1.12)–(1.13).
-/

public section

open Filter Set Topology MeasureTheory

namespace TauCeti

/-- Classical solutions of the stationary two-dimensional Prandtl equations with viscosity `ν` and
outer pressure gradient `dpE = ∂ₓ p_E` on an open set `D` of points `(x, y)`. The velocity
`w = (U, V)` is continuously differentiable on `D`, the second derivative `∂_y²U` exists and is
continuous on `D`, and `U ∂ₓU + V ∂_yU - ν ∂_y²U = -dpE(x)` and `∂ₓU + ∂_yV = 0` hold at every
point of `D`. Partial derivatives are derivatives along horizontal and vertical lines. No boundary
condition is imposed. -/
structure IsStationaryPrandtlSolution (ν : ℝ) (dpE : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (w : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The equations are posed on an open set. -/
  isOpen : IsOpen D
  /-- The velocity is continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 w D
  /-- The derivative `∂_yU` is differentiable in `y`. -/
  differentiableAt_deriv : ∀ z ∈ D, DifferentiableAt ℝ (deriv fun y ↦ (w (z.1, y)).1) z.2
  /-- The second derivative `∂_y²U` is continuous. -/
  continuousOn_deriv_deriv :
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (deriv fun y ↦ (w (z.1, y)).1) z.2) D
  /-- The momentum equation `U ∂ₓU + V ∂_yU - ν ∂_y²U = -dpE(x)`. -/
  momentum : ∀ z ∈ D,
    (w z).1 * deriv (fun x ↦ (w (x, z.2)).1) z.1 + (w z).2 * deriv (fun y ↦ (w (z.1, y)).1) z.2 -
      ν * deriv (deriv fun y ↦ (w (z.1, y)).1) z.2 = -dpE z.1
  /-- The divergence equation `∂ₓU + ∂_yV = 0`. -/
  divergence : ∀ z ∈ D,
    deriv (fun x ↦ (w (x, z.2)).1) z.1 + deriv (fun y ↦ (w (z.1, y)).2) z.2 = 0

variable {ν : ℝ} {dpE : ℝ → ℝ} {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ × ℝ}

/-- A uniform flow solves the stationary Prandtl equations with constant outer pressure. In
particular the fluid at rest does, and so does `(U_E, 0)`, which satisfies the no-slip condition
only for `U_E = 0`. -/
theorem isStationaryPrandtlSolution_const (ν : ℝ) (hD : IsOpen D) (c : ℝ × ℝ) :
    IsStationaryPrandtlSolution ν 0 D fun _ ↦ c where
  isOpen := hD
  contDiffOn := contDiffOn_const
  differentiableAt_deriv z _ := by simp
  continuousOn_deriv_deriv := by simpa using continuousOn_const
  momentum z _ := by simp
  divergence z _ := by simp

/-- **The normal velocity from the divergence equation.** Let `w = (U, V)` satisfy
`∂ₓU + ∂_yV = 0` on a vertical segment `{x} × (a, b]`, with `V(x, ·)` differentiable there. If
`V(x, y) → v` as `y ↓ a` and `∂ₓU(x, ·)` is integrable on the segment, then
`V(x, b) = v - ∫_a^b ∂ₓU(x, s) ds`. No momentum equation is assumed, so this also applies to an
unsteady flow at a fixed time. -/
theorem snd_eq_sub_intervalIntegral_of_deriv_add_deriv_eq_zero {x a b v : ℝ} (hab : a < b)
    (hV : ∀ y ∈ Ioc a b, DifferentiableAt ℝ (fun y ↦ (w (x, y)).2) y)
    (hdiv : ∀ y ∈ Ioc a b,
      deriv (fun x' ↦ (w (x', y)).1) x + deriv (fun y ↦ (w (x, y)).2) y = 0)
    (hv : Tendsto (fun y ↦ (w (x, y)).2) (𝓝[>] a) (𝓝 v))
    (hint : IntervalIntegrable (fun y ↦ deriv (fun x' ↦ (w (x', y)).1) x) volume a b) :
    (w (x, b)).2 = v - ∫ y in a..b, deriv (fun x' ↦ (w (x', y)).1) x := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto_nhdsGT hab
    (fun y hy ↦ (hV y hy).hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_right (hdiv y hy)))
    hint.neg hv
  rw [_root_.intervalIntegral.integral_neg] at hFTC
  linarith

namespace IsStationaryPrandtlSolution

/-- A solution restricts to every smaller open set. -/
theorem mono (h : IsStationaryPrandtlSolution ν dpE D w) {D' : Set (ℝ × ℝ)} (hD' : IsOpen D')
    (hsub : D' ⊆ D) : IsStationaryPrandtlSolution ν dpE D' w where
  isOpen := hD'
  contDiffOn := h.contDiffOn.mono hsub
  differentiableAt_deriv z hz := h.differentiableAt_deriv z (hsub hz)
  continuousOn_deriv_deriv := h.continuousOn_deriv_deriv.mono hsub
  momentum z hz := h.momentum z (hsub hz)
  divergence z hz := h.divergence z (hsub hz)

/-- Being a solution on `D` depends only on the values of the velocity on `D` and on the outer
pressure gradient at the abscissas of the points of `D`. -/
theorem congr (h : IsStationaryPrandtlSolution ν dpE D w) {w' : ℝ × ℝ → ℝ × ℝ} {dpE' : ℝ → ℝ}
    (hw : EqOn w' w D) (hp : ∀ z ∈ D, dpE' z.1 = dpE z.1) :
    IsStationaryPrandtlSolution ν dpE' D w' := by
  have hx {z : ℝ × ℝ} (hz : z ∈ D) :
      (fun x ↦ (w' (x, z.2)).1) =ᶠ[𝓝 z.1] fun x ↦ (w (x, z.2)).1 := by
    filter_upwards [(Continuous.prodMk_left z.2).continuousAt.preimage_mem_nhds
      (h.isOpen.mem_nhds hz)] with _ hx using congrArg Prod.fst (hw hx)
  have hy {z : ℝ × ℝ} (hz : z ∈ D) : ∀ᶠ y in 𝓝 z.2, w' (z.1, y) = w (z.1, y) := by
    filter_upwards [(Continuous.prodMk_right z.1).continuousAt.preimage_mem_nhds
      (h.isOpen.mem_nhds hz)] with _ hy using hw hy
  have hU {z : ℝ × ℝ} (hz : z ∈ D) :
      (deriv fun y ↦ (w' (z.1, y)).1) =ᶠ[𝓝 z.2] deriv fun y ↦ (w (z.1, y)).1 :=
    EventuallyEq.deriv ((hy hz).mono fun _ ↦ congrArg Prod.fst)
  have hV {z : ℝ × ℝ} (hz : z ∈ D) :
      (fun y ↦ (w' (z.1, y)).2) =ᶠ[𝓝 z.2] fun y ↦ (w (z.1, y)).2 :=
    (hy hz).mono fun _ ↦ congrArg Prod.snd
  refine ⟨h.isOpen, h.contDiffOn.congr hw,
    fun z hz ↦ (h.differentiableAt_deriv z hz).congr_of_eventuallyEq (hU hz),
    h.continuousOn_deriv_deriv.congr fun z hz ↦ (hU hz).deriv_eq, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hw hz, hp z hz, (hx hz).deriv_eq, (hU hz).self_of_nhds, (hU hz).deriv_eq, h.momentum z hz]
  · rw [(hx hz).deriv_eq, (hV hz).deriv_eq, h.divergence z hz]

/-- **Rescaling the normal variable.** If `(U, V)` solves the stationary Prandtl equations with
viscosity `ν`, then its normal dilation `(U(x, c Y), V(x, c Y) / c)` solves them with viscosity
`ν / c²` and the same outer pressure gradient. -/
theorem rescale (h : IsStationaryPrandtlSolution ν dpE D w) {c : ℝ} (hc : c ≠ 0) :
    IsStationaryPrandtlSolution (ν / c ^ 2) dpE ((fun z : ℝ × ℝ ↦ (z.1, c * z.2)) ⁻¹' D)
      (normalDilationMap w c) := by
  have hdil : normalDilationMap w c =
      fun z ↦ ((w (z.1, c * z.2)).1, (w (z.1, c * z.2)).2 / c) := by
    funext z
    rw [normalDilationMap_apply, smul_eq_mul, smul_eq_mul, inv_mul_eq_div]
  rw [hdil]
  have hφ : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (z.1, c * z.2) := by fun_prop
  have hw : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ w (z.1, c * z.2))
      ((fun z : ℝ × ℝ ↦ (z.1, c * z.2)) ⁻¹' D) :=
    h.contDiffOn.comp hφ.contDiffOn (mapsTo_preimage _ _)
  have hU (x : ℝ) : (deriv fun y ↦ (w (x, c * y)).1) =
      fun y ↦ c * deriv (fun y ↦ (w (x, y)).1) (c * y) :=
    funext fun y ↦ deriv_comp_mul_left c (fun y ↦ (w (x, y)).1) y
  have hUU (x y : ℝ) : deriv (deriv fun y ↦ (w (x, c * y)).1) y =
      c ^ 2 * deriv (deriv fun y ↦ (w (x, y)).1) (c * y) :=
    deriv_deriv_comp_mul_left c (fun y ↦ (w (x, y)).1) y
  refine ⟨h.isOpen.preimage hφ.continuous, hw.fst.prodMk (hw.snd.div_const c), fun z hz ↦ ?_, ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hU]
    exact ((h.differentiableAt_deriv _ hz).comp z.2 (differentiableAt_id.const_mul c)).const_mul c
  · simp only [hUU]
    exact continuousOn_const.mul
      (h.continuousOn_deriv_deriv.comp hφ.continuous.continuousOn (mapsTo_preimage _ _))
  · rw [hUU, hU, ← h.momentum _ hz]
    field_simp
  · have hV : deriv (fun y ↦ (w (z.1, c * y)).2) z.2 =
        c * deriv (fun y ↦ (w (z.1, y)).2) (c * z.2) :=
      deriv_comp_mul_left c (fun y ↦ (w (z.1, y)).2) z.2
    rw [deriv_div_const, hV, mul_div_cancel_left₀ _ hc, ← h.divergence _ hz]

/-- **The normal velocity of a stationary solution.** If a vertical segment `{x} × (a, b]` lies
in the domain of a solution, `V(x, y) → v` as `y ↓ a`, and `∂ₓU(x, ·)` is integrable on the
segment, then `V(x, b) = v - ∫_a^b ∂ₓU(x, s) ds`. For a wall at `a = 0` with no penetration,
`v = 0`, this is `V(x, b) = -∫₀^b ∂ₓU(x, s) ds`. -/
theorem snd_eq_sub_intervalIntegral (h : IsStationaryPrandtlSolution ν dpE D w) {x a b v : ℝ}
    (hab : a < b) (hD : ∀ y ∈ Ioc a b, (x, y) ∈ D)
    (hv : Tendsto (fun y ↦ (w (x, y)).2) (𝓝[>] a) (𝓝 v))
    (hint : IntervalIntegrable (fun y ↦ deriv (fun x' ↦ (w (x', y)).1) x) volume a b) :
    (w (x, b)).2 = v - ∫ y in a..b, deriv (fun x' ↦ (w (x', y)).1) x := by
  refine snd_eq_sub_intervalIntegral_of_deriv_add_deriv_eq_zero hab (fun y hy ↦ ?_)
    (fun y hy ↦ h.divergence _ (hD y hy)) hv hint
  have hw : DifferentiableAt ℝ w (x, y) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hD y hy))).differentiableAt one_ne_zero
  exact (hw.comp y ((differentiableAt_const x).prodMk differentiableAt_id)).snd

end IsStationaryPrandtlSolution

/-- **Reduction to viscosity one.** For `ν > 0`, the variables `Y = y / √ν` and `V' = V / √ν`
convert the stationary Prandtl equations with viscosity `ν` into those with viscosity one: the
velocity becomes the normal dilation `(U(x, √ν Y), V(x, √ν Y) / √ν)`. -/
theorem isStationaryPrandtlSolution_iff_viscosity_one (hν : 0 < ν) :
    IsStationaryPrandtlSolution ν dpE D w ↔
      IsStationaryPrandtlSolution 1 dpE ((fun z : ℝ × ℝ ↦ (z.1, √ν * z.2)) ⁻¹' D)
        (normalDilationMap w √ν) := by
  have hs : √ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Real.sq_sqrt hν.le, div_self hν.ne'] using h.rescale hs
  · simpa [preimage_preimage, mul_inv_cancel_left₀ hs, Real.sq_sqrt hν.le, hs] using
      h.rescale (inv_ne_zero hs)

end TauCeti
