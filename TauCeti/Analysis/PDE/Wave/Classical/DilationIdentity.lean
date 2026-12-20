/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# The dilation identity for semilinear wave equations

On a finite-dimensional real inner product space `E` of dimension `d`, let `u : ℝ → E → ℝ` be a
function of time and space and `V : ℝ → ℝ` a potential. For a vertex `(t₀, x₀)` and a weight
`a`, the *dilation multiplier* is

`M = (t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u`,

the derivative of `u` along the generator of the dilations about `(t₀, x₀)`, corrected by `a u`.
With the Lagrangian `L = (|∂ₜu|² - ‖∇u‖²) / 2 - V(u)`, the density `e = M ∂ₜu - (t - t₀) L` and
the flux `q = M ∇u + L (x - x₀)` satisfy, at every point where `u` is `C²` and `V` is
differentiable at `u`,

`∂ₜe - div q = M (∂ₜ²u - Δu + V'(u)) + (a + 1 - (d + 1) / 2) (|∂ₜu|² - ‖∇u‖²)
  + (d + 1) V(u) - a u V'(u)`.

No equation is assumed: the wave residual `∂ₜ²u - Δu + V'(u)` stays in the identity, so it also
applies to forced equations. For `a = (d - 1) / 2` the quadratic terms cancel, and for the power
potential `V(u) = |u|^(p + 1) / (p + 1)` of the defocusing equation `∂ₜ²u - Δu + |u|^(p - 1) u = 0`
the bulk term is `((d + 1) / (p + 1) - (d - 1) / 2) |u|^(p + 1)`. For `d ≥ 2` it vanishes exactly
at the conformal power `p = (d + 3) / (d - 1)` and is negative above it, in particular at the
energy-critical power `p = (d + 2) / (d - 2)` when `d ≥ 3`; this sign is what the
non-concentration argument of Shatah and Struwe uses.

The divergence is written basis-free, as the trace of the spatial derivative of the flux.

## Main definitions

* `TauCeti.waveLagrangian`: the Lagrangian `(|∂ₜu|² - ‖∇u‖²) / 2 - V(u)`.
* `TauCeti.dilationMultiplier`: the multiplier `(t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u`.
* `TauCeti.dilationDensity`, `TauCeti.dilationFlux`: the density and flux of the dilation
  current.

## Main statements

* `TauCeti.deriv_dilationDensity_sub_trace_fderiv_dilationFlux`: the dilation identity.
* `TauCeti.deriv_dilationDensity_sub_trace_fderiv_dilationFlux_of_weight`: the identity at
  `a = (d - 1) / 2`.
* `TauCeti.deriv_dilationDensity_sub_trace_fderiv_dilationFlux_abs_rpow`: the identity at
  `a = (d - 1) / 2` for the power potential `|u|^(p + 1) / (p + 1)`, `p > 0`.

## Provenance

Adapted from `scalingCurrent_balance`, `morawetzCurrent_balance` and
`morawetzCurrent_balance_power` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Hyperbolic/NonlinearWave/Morawetz/` (`Current.lean`, `Balance.lean`,
`Power.lean`), Apache-2.0. PDEAtlas works on `ℝ^(n + 1)` with coordinate partial derivatives;
here space is any finite-dimensional inner product space, the divergence is a trace, and `u` is a
function of time and space.

## References

* J. Shatah, M. Struwe, *Regularity results for nonlinear wave equations*, Ann. of Math. 138
  (1993), 503–518, proof of Lemma 1.2, pp. 506–507.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §12.4, proof of Theorem 2, equations (6)–(8).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Function Module
open scoped Laplacian Gradient InnerProductSpace Topology

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Lagrangian `(|∂ₜu|² - ‖∇u‖²) / 2 - V(u)` of the semilinear wave equation
`∂ₜ²u - Δu + V'(u) = 0`, at time `t` and position `x`. -/
def waveLagrangian (V : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (deriv (fun s ↦ u s x) t ^ 2 - ‖∇ (u t) x‖ ^ 2) / 2 - V (u t x)

/-- The dilation multiplier `(t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u` about the vertex `(t₀, x₀)`,
with weight `a`. -/
def dilationMultiplier (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (t - t₀) * deriv (fun s ↦ u s x) t + ⟪x - x₀, ∇ (u t) x⟫_ℝ + a * u t x

/-- The density `M ∂ₜu - (t - t₀) L` of the dilation current, with `M` the dilation multiplier
and `L` the Lagrangian. -/
def dilationDensity (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  dilationMultiplier a t₀ x₀ u t x * deriv (fun s ↦ u s x) t - (t - t₀) * waveLagrangian V u t x

/-- The flux `M ∇u + L (x - x₀)` of the dilation current, with `M` the dilation multiplier and
`L` the Lagrangian. -/
def dilationFlux (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  dilationMultiplier a t₀ x₀ u t x • ∇ (u t) x + waveLagrangian V u t x • (x - x₀)

end Definitions

section Identity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- The trace of a rank-one map `h ↦ f h • v` is `f v`. -/
private theorem trace_smulRight (f : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E ((f.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) = f v :=
  LinearMap.trace_smulRight (f : E →ₗ[ℝ] ℝ) v

omit [FiniteDimensional ℝ E] in
/-- Near a point where `u` is jointly `C²`, the time derivative of `u` is jointly `C¹`. -/
private theorem contDiffAt_deriv (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (t, x) := by
  have hT : ContDiffAt ℝ 1 (fun p ↦ fderiv ℝ (uncurry u) p (1, 0)) (t, x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine hT.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  exact (hasDerivAt_parameterCurve_uncurry (hp.differentiableAt two_ne_zero)).deriv

/-- For a jointly `C²` function, the time derivative of the spatial gradient is the gradient of
the time derivative. -/
private theorem hasDerivAt_gradient (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  have hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s ↦ uncurry u (s, z)) (deriv (fun s ↦ u s z) t) t :=
    ((continuousAt_const.prodMk continuousAt_id).eventually (hu.eventually (by simp))).mono
      fun z hz ↦ (hasDerivAt_parameterCurve_uncurry (hz.differentiableAt two_ne_zero)).deriv ▸
        hasDerivAt_parameterCurve_uncurry (hz.differentiableAt two_ne_zero)
  have hG := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (G := uncurry u)
    (W := fun y ↦ deriv (fun s ↦ u s y) t)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact hu) hvel
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hG

/-- **The Hessian is symmetric**, in the form `⟪v, D∇f w⟫ = ⟪w, D∇f v⟫`, at a point where `f` is
`C²`. -/
private theorem inner_fderiv_gradient_comm {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    ⟪v, fderiv ℝ (∇ f) x w⟫_ℝ = ⟪w, fderiv ℝ (∇ f) x v⟫_ℝ := by
  have h := isSymmetric_of_hasFDerivAt_gradient
    ((hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero)
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt w v
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [real_inner_comm, h]

/-- **The dilation identity.** Let `u` be jointly `C²` at `(t, x)` and `V` differentiable at
`u(t, x)`. With `M` the dilation multiplier about `(t₀, x₀)` with weight `a`, the density `e` and
flux `q` of the dilation current satisfy
`∂ₜe - div q = M (∂ₜ²u - Δu + V'(u)) + (a + 1 - (d + 1) / 2) (|∂ₜu|² - ‖∇u‖²)
  + (d + 1) V(u) - a u V'(u)` at `(t, x)`, where `d` is the dimension of `E` and `div q` is the
trace of the spatial derivative of `q`. -/
theorem deriv_dilationDensity_sub_trace_fderiv_dilationFlux {V : ℝ → ℝ} (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    deriv (fun s ↦ dilationDensity V a t₀ x₀ u s x) t -
        LinearMap.trace ℝ E (fderiv ℝ (dilationFlux V a t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      dilationMultiplier a t₀ x₀ u t x *
          (deriv (deriv fun s ↦ u s x) t - Δ (u t) x + deriv V (u t x)) +
        (a + 1 - (finrank ℝ E + 1) / 2) *
          (deriv (fun s ↦ u s x) t ^ 2 - ‖∇ (u t) x‖ ^ 2) +
        (finrank ℝ E + 1) * V (u t x) - a * u t x * deriv V (u t x) := by
  -- Derivatives in time at `x`.
  have hcurve : ContDiffAt ℝ 2 (fun s ↦ u s x) t := hu.comp t (contDiff_prodMk_left x).contDiffAt
  have h₁ : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t :=
    (hcurve.differentiableAt two_ne_zero).hasDerivAt
  have h₂ : HasDerivAt (fun s ↦ deriv (fun r ↦ u r x) s) (deriv (deriv fun s ↦ u s x) t) t :=
    (((contDiffAt_deriv hu).comp t (contDiff_prodMk_left x).contDiffAt).differentiableAt
      one_ne_zero : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r x) s) t).hasDerivAt
  have h₃ := hasDerivAt_gradient hu
  -- Derivatives in space at time `t`.
  have hslice : ContDiffAt ℝ 2 (u t) x := hu.comp x (contDiff_prodMk_right t).contDiffAt
  have k₁ : HasFDerivAt (u t) (fderiv ℝ (u t) x) x :=
    (hslice.differentiableAt two_ne_zero).hasFDerivAt
  have k₂ : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x) x :=
    (((contDiffAt_deriv hu).comp x (contDiff_prodMk_right t).contDiffAt).differentiableAt
      one_ne_zero : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x).hasFDerivAt
  have k₃ : HasFDerivAt (∇ (u t)) (fderiv ℝ (∇ (u t)) x) x :=
    ((hslice.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  -- The time derivative of the density.
  have hM := ((((hasDerivAt_id' t).sub_const t₀).mul h₂).add
    (HasDerivAt.inner ℝ (hasDerivAt_const t (x - x₀)) h₃)).add (h₁.const_mul a)
  have hL := (((h₂.pow 2).sub h₃.norm_sq).div_const 2).sub (hV.hasDerivAt.comp t h₁)
  have hE := (show HasDerivAt (fun s ↦ dilationDensity V a t₀ x₀ u s x) _ t from
    (hM.mul h₂).sub (((hasDerivAt_id' t).sub_const t₀).mul hL))
  -- The spatial derivative of the flux.
  have hy := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  have hMx := ((k₂.const_mul (t - t₀)).add (HasFDerivAt.inner ℝ hy k₃)).add (k₁.const_mul a)
  have hLx := (((k₂.pow 2).sub k₃.norm_sq).mul_const (2 : ℝ)⁻¹).sub
    (hV.hasDerivAt.comp_hasFDerivAt x k₁)
  have hq := (show HasFDerivAt (dilationFlux V a t₀ x₀ u t) _ x from
    (hMx.smul k₃).add (hLx.smul hy))
  rw [hE.deriv, hq.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, trace_smulRight, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ← laplacian_eq_trace_fderiv_gradient, smul_eq_mul]
  simp only [one_mul, inner_gradient_right, map_sub, conj_trivial, map_zero, add_zero,
    Pi.add_apply, Pi.mul_apply, waveLagrangian, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq,
    add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, Pi.sub_apply, comp_apply, nsmul_eq_mul,
    sub_apply, coe_innerSL_apply, inner_gradient_left, dilationMultiplier]
  simp only [← inner_gradient_left, real_inner_self_eq_norm_sq]
  have hsym : ⟪x - x₀, fderiv ℝ (∇ (u t)) x (∇ (u t) x)⟫_ℝ =
      ⟪∇ (u t) x, fderiv ℝ (∇ (u t)) x x⟫_ℝ - ⟪∇ (u t) x, fderiv ℝ (∇ (u t)) x x₀⟫_ℝ := by
    rw [inner_fderiv_gradient_comm hslice, map_sub, inner_sub_right]
  linear_combination (-1 : ℝ) * hsym

/-- **The dilation identity at the conformal weight.** For `a = (d - 1) / 2` the quadratic terms
of `TauCeti.deriv_dilationDensity_sub_trace_fderiv_dilationFlux` cancel:
`∂ₜe - div q = M (∂ₜ²u - Δu + V'(u)) + (d + 1) V(u) - ((d - 1) / 2) u V'(u)`. -/
theorem deriv_dilationDensity_sub_trace_fderiv_dilationFlux_of_weight {V : ℝ → ℝ} (t₀ : ℝ)
    (x₀ : E) (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    deriv (fun s ↦ dilationDensity V ((finrank ℝ E - 1) / 2) t₀ x₀ u s x) t -
        LinearMap.trace ℝ E
          (fderiv ℝ (dilationFlux V ((finrank ℝ E - 1) / 2) t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      dilationMultiplier ((finrank ℝ E - 1) / 2) t₀ x₀ u t x *
          (deriv (deriv fun s ↦ u s x) t - Δ (u t) x + deriv V (u t x)) +
        (finrank ℝ E + 1) * V (u t x) - (finrank ℝ E - 1) / 2 * u t x * deriv V (u t x) := by
  rw [deriv_dilationDensity_sub_trace_fderiv_dilationFlux _ t₀ x₀ hu hV]
  ring

/-- **The dilation identity for a power potential.** For `p > 0`, `a = (d - 1) / 2` and the
potential `V(s) = |s|^(p + 1) / (p + 1)` of the defocusing equation
`∂ₜ²u - Δu + |u|^(p - 1) u = 0`, the bulk term is
`((d + 1) / (p + 1) - (d - 1) / 2) |u|^(p + 1)`. For `d ≥ 2` the coefficient vanishes exactly at
the conformal power `p = (d + 3) / (d - 1)` and is negative for larger `p`. -/
theorem deriv_dilationDensity_sub_trace_fderiv_dilationFlux_abs_rpow {p : ℝ} (hp : 0 < p)
    (t₀ : ℝ) (x₀ : E) (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    deriv (fun s ↦ dilationDensity (fun r ↦ |r| ^ (p + 1) / (p + 1)) ((finrank ℝ E - 1) / 2) t₀
          x₀ u s x) t -
        LinearMap.trace ℝ E (fderiv ℝ (dilationFlux (fun r ↦ |r| ^ (p + 1) / (p + 1))
          ((finrank ℝ E - 1) / 2) t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      dilationMultiplier ((finrank ℝ E - 1) / 2) t₀ x₀ u t x *
          (deriv (deriv fun s ↦ u s x) t - Δ (u t) x + |u t x| ^ (p - 1) * u t x) +
        ((finrank ℝ E + 1) / (p + 1) - (finrank ℝ E - 1) / 2) * |u t x| ^ (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hV : HasDerivAt (fun r : ℝ ↦ |r| ^ (p + 1) / (p + 1)) (|u t x| ^ (p - 1) * u t x)
      (u t x) := by
    convert (hasDerivAt_abs_rpow (u t x) (by linarith : 1 < p + 1)).div_const (p + 1) using 1
    rw [show p + 1 - 2 = p - 1 by ring]
    field_simp
  rw [deriv_dilationDensity_sub_trace_fderiv_dilationFlux_of_weight t₀ x₀ hu hV.differentiableAt,
    hV.deriv]
  -- `u · |u|^(p - 1) u = |u|^(p + 1)`, also at `u = 0`.
  have hpow : u t x * (|u t x| ^ (p - 1) * u t x) = |u t x| ^ (p + 1) := by
    rcases eq_or_ne (u t x) 0 with h | h
    · simp [h, Real.zero_rpow hp1]
    · rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add (abs_pos.2 h),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      ring
  linear_combination (-(finrank ℝ E - 1) / 2 : ℝ) * hpow

end Identity

end TauCeti
