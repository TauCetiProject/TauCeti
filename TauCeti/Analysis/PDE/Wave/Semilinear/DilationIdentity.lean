/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.PDE.Wave.NullForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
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
* `TauCeti.waveDilationMultiplier`: the multiplier `(t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u`.
* `TauCeti.waveDilationDensity`, `TauCeti.waveDilationFlux`: the density and flux of the
  dilation current.

## Main statements

* `TauCeti.waveLagrangian_def`, `TauCeti.waveDilationMultiplier_def`,
  `TauCeti.waveDilationDensity_def`, `TauCeti.waveDilationFlux_def`: unfolding lemmas for the
  definitions above.
* `TauCeti.differentiableAt_uncurry_waveDilationMultiplier`,
  `TauCeti.differentiableAt_uncurry_waveLagrangian`,
  `TauCeti.differentiableAt_uncurry_waveDilationDensity`,
  `TauCeti.differentiableAt_uncurry_waveDilationFlux`: where `u` is jointly `C²` and `V` is
  differentiable at `u`, the multiplier, Lagrangian, density and flux are jointly differentiable.
* `TauCeti.timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux`: the dilation identity.
* `TauCeti.timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux_conformalWeight`: the
  identity at `a = (d - 1) / 2`.
* `TauCeti.timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux_abs_rpow`: the identity
  at `a = (d - 1) / 2` for the power potential `|u|^(p + 1) / (p + 1)`, `p > 0`.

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
  nullFormQ₀ u u t x / 2 - V (u t x)

/-- The wave Lagrangian unfolds to `Q₀(u, u) / 2 - V(u)`, with `Q₀(u, u) = |∂ₜu|² - ‖∇u‖²` the
null form `TauCeti.nullFormQ₀`. -/
theorem waveLagrangian_def (V : ℝ → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveLagrangian V u t x = nullFormQ₀ u u t x / 2 - V (u t x) :=
  (rfl)

/-- The dilation multiplier `(t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u` about the vertex `(t₀, x₀)`,
with weight `a`. -/
def waveDilationMultiplier (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (t - t₀) * timeDeriv u t x + ⟪x - x₀, ∇ (u t) x⟫_ℝ + a * u t x

/-- The wave dilation multiplier unfolds to `(t - t₀) ∂ₜu + ⟪x - x₀, ∇u⟫ + a u`. -/
theorem waveDilationMultiplier_def (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveDilationMultiplier a t₀ x₀ u t x =
      (t - t₀) * timeDeriv u t x + ⟪x - x₀, ∇ (u t) x⟫_ℝ + a * u t x :=
  (rfl)

/-- The density `M ∂ₜu - (t - t₀) L` of the dilation current, with `M` the dilation multiplier
and `L` the Lagrangian. -/
def waveDilationDensity (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  waveDilationMultiplier a t₀ x₀ u t x * timeDeriv u t x - (t - t₀) * waveLagrangian V u t x

/-- The wave dilation density unfolds to `M ∂ₜu - (t - t₀) L`. -/
theorem waveDilationDensity_def (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveDilationDensity V a t₀ x₀ u t x =
      waveDilationMultiplier a t₀ x₀ u t x * timeDeriv u t x - (t - t₀) * waveLagrangian V u t x :=
  (rfl)

/-- The flux `M ∇u + L (x - x₀)` of the dilation current, with `M` the dilation multiplier and
`L` the Lagrangian. -/
def waveDilationFlux (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  waveDilationMultiplier a t₀ x₀ u t x • ∇ (u t) x + waveLagrangian V u t x • (x - x₀)

/-- The wave dilation flux unfolds to `M ∇u + L (x - x₀)`. -/
theorem waveDilationFlux_def (V : ℝ → ℝ) (a t₀ : ℝ) (x₀ : E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    waveDilationFlux V a t₀ x₀ u t x =
      waveDilationMultiplier a t₀ x₀ u t x • ∇ (u t) x + waveLagrangian V u t x • (x - x₀) :=
  (rfl)

end Definitions

section TimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {u : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- The time derivative of `waveDilationDensity` at a point where `u` is jointly `C²` and `V` is
differentiable at `u(t, x)`. -/
private theorem deriv_waveDilationDensity {V : ℝ → ℝ} (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    deriv (fun s ↦ waveDilationDensity V a t₀ x₀ u s x) t =
      waveDilationMultiplier a t₀ x₀ u t x * deriv (deriv fun s ↦ u s x) t -
        waveLagrangian V u t x +
        (t - t₀) * ⟪∇ (u t) x, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ +
        ⟪x - x₀, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ * deriv (fun s ↦ u s x) t +
        (a + 1) * deriv (fun s ↦ u s x) t ^ 2 +
        (t - t₀) * deriv (fun s ↦ u s x) t * deriv V (u t x) := by
  have hcurve : ContDiffAt ℝ 2 (fun s ↦ u s x) t := hu.comp t (contDiff_prodMk_left x).contDiffAt
  have h₁ : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t :=
    (hcurve.differentiableAt two_ne_zero).hasDerivAt
  have hdt : ContDiffAt ℝ 1 (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (t, x) :=
    hu.contDiffAt_deriv_fst (m := 1) (by norm_num)
  have h₂ : HasDerivAt (fun s ↦ deriv (fun r ↦ u r x) s) (deriv (deriv fun s ↦ u s x) t) t := by
    simpa only [Function.comp_def] using
      ((hdt.comp t (contDiff_prodMk_left x).contDiffAt).differentiableAt one_ne_zero).hasDerivAt
  have h₃ : HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
    simpa only [uncurry_apply_pair] using hu.hasDerivAt_gradient_slice_right
  have hM : HasDerivAt (fun s ↦ waveDilationMultiplier a t₀ x₀ u s x)
      ((a + 1) * deriv (fun s ↦ u s x) t + (t - t₀) * deriv (deriv fun s ↦ u s x) t +
        ⟪x - x₀, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ) t := by
    refine ((((((hasDerivAt_id' t).sub_const t₀).fun_mul h₂).fun_add
      (HasDerivAt.inner ℝ (hasDerivAt_const t (x - x₀)) h₃)).fun_add
      (h₁.const_mul a)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp only [waveDilationMultiplier_def, timeDeriv_def])).congr_deriv ?_
    simp only [inner_zero_left]
    ring
  have hL : HasDerivAt (fun s ↦ waveLagrangian V u s x)
      (deriv (fun s ↦ u s x) t * deriv (deriv fun s ↦ u s x) t -
        ⟪∇ (u t) x, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ -
        deriv V (u t x) * deriv (fun s ↦ u s x) t) t := by
    refine (((((h₂.fun_pow 2).fun_sub h₃.norm_sq).div_const 2).fun_sub
      (hV.hasDerivAt.comp t h₁)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by
        simp only [waveLagrangian_def, nullFormQ₀_self, timeDeriv_def,
          Function.comp_apply])).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hE : HasDerivAt (fun s ↦ waveDilationDensity V a t₀ x₀ u s x) _ t :=
    ((hM.fun_mul h₂).fun_sub (((hasDerivAt_id' t).sub_const t₀).fun_mul hL)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp only [waveDilationDensity_def, timeDeriv_def])
  rw [hE.deriv]
  ring

/-- Spatial differentiability of `waveDilationMultiplier` and its value along `∇u`. -/
private theorem exists_hasFDerivAt_waveDilationMultiplier (a t₀ : ℝ) (x₀ : E)
    (k₁ : HasFDerivAt (u t) (fderiv ℝ (u t) x) x)
    (k₂ : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x) x)
    (k₃ : HasFDerivAt (∇ (u t)) (fderiv ℝ (∇ (u t)) x) x) :
    ∃ M' : E →L[ℝ] ℝ, HasFDerivAt (waveDilationMultiplier a t₀ x₀ u t) M' x ∧
      M' (∇ (u t) x) = (t - t₀) * ⟪∇ (u t) x, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ +
        (a + 1) * ‖∇ (u t) x‖ ^ 2 + ⟪x - x₀, fderiv ℝ (∇ (u t)) x (∇ (u t) x)⟫_ℝ := by
  have hy := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  refine ⟨_, (((k₂.const_mul (t - t₀)).fun_add (HasFDerivAt.inner ℝ hy k₃)).fun_add
    (k₁.const_mul a)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp only [waveDilationMultiplier_def, timeDeriv_def, id_eq]), ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul, id_eq, ← inner_gradient_left, real_inner_self_eq_norm_sq,
    real_inner_comm (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) (∇ (u t) x)]
  ring

/-- The value, the time derivative and the spatial gradient of a function jointly `C²` at `(t, x)`
are jointly differentiable at `(t, x)`. -/
private theorem differentiableAt_jet (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    DifferentiableAt ℝ (fun p : ℝ × E ↦ u p.1 p.2) (t, x) ∧
      DifferentiableAt ℝ (fun p : ℝ × E ↦ timeDeriv u p.1 p.2) (t, x) ∧
      DifferentiableAt ℝ (fun p : ℝ × E ↦ ∇ (u p.1) p.2) (t, x) := by
  simp only [timeDeriv_def]
  exact ⟨hu.differentiableAt two_ne_zero,
    (hu.contDiffAt_deriv_fst (m := 1) (by norm_num)).differentiableAt one_ne_zero,
    (contDiffAt_gradient_slice_right (m := 1) hu (by norm_num)).differentiableAt one_ne_zero⟩

/-- The dilation multiplier of a function jointly `C²` at `(t, x)` is jointly differentiable at
`(t, x)`. -/
theorem differentiableAt_uncurry_waveDilationMultiplier (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    DifferentiableAt ℝ (uncurry (waveDilationMultiplier a t₀ x₀ u)) (t, x) := by
  obtain ⟨h₀, hT, hG⟩ := differentiableAt_jet hu
  rw [uncurry_def]
  simp only [waveDilationMultiplier_def]
  exact (((differentiableAt_fst.sub_const t₀).mul hT).add
    ((differentiableAt_snd.sub_const x₀).inner ℝ hG)).add (h₀.const_mul a)

/-- The wave Lagrangian of a function jointly `C²` at `(t, x)`, for a potential `V` differentiable
at `u(t, x)`, is jointly differentiable at `(t, x)`. -/
theorem differentiableAt_uncurry_waveLagrangian {V : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    DifferentiableAt ℝ (uncurry (waveLagrangian V u)) (t, x) := by
  obtain ⟨h₀, hT, hG⟩ := differentiableAt_jet hu
  rw [uncurry_def]
  have hVu : DifferentiableAt ℝ (fun p : ℝ × E ↦ V (u p.1 p.2)) (t, x) := by
    simpa only [Function.comp_def] using hV.comp (t, x) h₀
  simp only [waveLagrangian_def, nullFormQ₀_self, div_eq_mul_inv]
  exact (((hT.pow 2).sub (hG.norm_sq ℝ)).mul_const _).sub hVu

/-- The density of the dilation current of a function jointly `C²` at `(t, x)`, for a potential
`V` differentiable at `u(t, x)`, is jointly differentiable at `(t, x)`. -/
theorem differentiableAt_uncurry_waveDilationDensity {V : ℝ → ℝ} (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    DifferentiableAt ℝ (uncurry (waveDilationDensity V a t₀ x₀ u)) (t, x) := by
  obtain ⟨-, hT, -⟩ := differentiableAt_jet hu
  have hM := differentiableAt_uncurry_waveDilationMultiplier a t₀ x₀ hu
  have hL := differentiableAt_uncurry_waveLagrangian hu hV
  rw [uncurry_def] at hM hL ⊢
  simp only [waveDilationDensity_def]
  exact (hM.mul hT).sub ((differentiableAt_fst.sub_const t₀).mul hL)

/-- The flux of the dilation current of a function jointly `C²` at `(t, x)`, for a potential `V`
differentiable at `u(t, x)`, is jointly differentiable at `(t, x)`. -/
theorem differentiableAt_uncurry_waveDilationFlux {V : ℝ → ℝ} (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    DifferentiableAt ℝ (uncurry (waveDilationFlux V a t₀ x₀ u)) (t, x) := by
  obtain ⟨-, -, hG⟩ := differentiableAt_jet hu
  have hM := differentiableAt_uncurry_waveDilationMultiplier a t₀ x₀ hu
  have hL := differentiableAt_uncurry_waveLagrangian hu hV
  rw [uncurry_def] at hM hL ⊢
  simp only [waveDilationFlux_def]
  exact (hM.smul hG).add (hL.smul (differentiableAt_snd.sub_const x₀))

end TimeDeriv

section Identity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- The divergence (trace of the spatial derivative) of `waveDilationFlux` at a point where `u` is
jointly `C²` and `V` is differentiable at `u(t, x)`. The Hessian terms cancel by symmetry. -/
private theorem trace_fderiv_waveDilationFlux {V : ℝ → ℝ} (a t₀ : ℝ) (x₀ : E)
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    LinearMap.trace ℝ E (fderiv ℝ (waveDilationFlux V a t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      waveDilationMultiplier a t₀ x₀ u t x * Δ (u t) x +
        finrank ℝ E * waveLagrangian V u t x +
        (t - t₀) * ⟪∇ (u t) x, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ +
        ⟪x - x₀, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ * deriv (fun s ↦ u s x) t +
        (a + 1) * ‖∇ (u t) x‖ ^ 2 -
        ⟪x - x₀, ∇ (u t) x⟫_ℝ * deriv V (u t x) := by
  have hslice : ContDiffAt ℝ 2 (u t) x := hu.uncurry_left
  have k₁ := (hslice.differentiableAt two_ne_zero).hasFDerivAt
  have k₂ : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x) x :=
    ((contDiffAt_deriv_slice_left (n := 1) hu).differentiableAt one_ne_zero).hasFDerivAt
  have k₃ := ((hslice.gradient_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  obtain ⟨M', hMx, hMg⟩ := exists_hasFDerivAt_waveDilationMultiplier a t₀ x₀ k₁ k₂ k₃
  have hLx : HasFDerivAt (waveLagrangian V u t) _ x :=
    ((((k₂.pow 2).fun_sub k₃.norm_sq).mul_const (2 : ℝ)⁻¹).fun_sub
      (hV.hasDerivAt.comp_hasFDerivAt x k₁)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by
        simp only [waveLagrangian_def, nullFormQ₀_self, timeDeriv_def, div_eq_mul_inv,
          Function.comp_apply])
  have hy : DifferentiableAt ℝ (fun y ↦ y - x₀) x := differentiableAt_id.sub_const x₀
  have hLx₀ : fderiv ℝ (waveLagrangian V u t) x (x - x₀) =
      ⟪x - x₀, ∇ (fun y ↦ deriv (fun s ↦ u s y) t) x⟫_ℝ * deriv (fun s ↦ u s x) t -
        ⟪∇ (u t) x, fderiv ℝ (∇ (u t)) x (x - x₀)⟫_ℝ -
        ⟪x - x₀, ∇ (u t) x⟫_ℝ * deriv V (u t x) := by
    rw [hLx.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, ← inner_gradient_left,
      real_inner_comm (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) (x - x₀),
      real_inner_comm (∇ (u t) x) (x - x₀)]
    ring
  -- The two Hessian pairings cancel by symmetry of `D∇u`.
  have hH := isSymmetric_of_hasFDerivAt_gradient
    ((hslice.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero) k₃
  have hsym : ⟪x - x₀, fderiv ℝ (∇ (u t)) x (∇ (u t) x)⟫_ℝ =
      ⟪∇ (u t) x, fderiv ℝ (∇ (u t)) x (x - x₀)⟫_ℝ := by
    rw [real_inner_comm, hH.apply_clm]
  -- The divergence of `y ↦ y - x₀` is the dimension.
  have htr : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ y - x₀) x : E →ₗ[ℝ] E) = finrank ℝ E := by
    simp [fderiv_sub_const]
  -- The Leibniz rule for the divergence of each of the two flux terms.
  rw [funext (waveDilationFlux_def V a t₀ x₀ u t),
    fderiv_fun_add (hMx.differentiableAt.fun_smul k₃.differentiableAt)
      (hLx.differentiableAt.fun_smul hy),
    ContinuousLinearMap.toLinearMap_add, map_add,
    trace_fderiv_smul hMx.differentiableAt k₃.differentiableAt,
    trace_fderiv_smul hLx.differentiableAt hy, ← laplacian_eq_trace_fderiv_gradient]
  rw [hMx.fderiv, hMg, hLx₀, hsym, htr]
  ring

/-- **The dilation identity.** Let `u` be jointly `C²` at `(t, x)` and `V` differentiable at
`u(t, x)`. With `M` the dilation multiplier about `(t₀, x₀)` with weight `a`, the density `e` and
flux `q` of the dilation current satisfy
`∂ₜe - div q = M (∂ₜ²u - Δu + V'(u)) + (a + 1 - (d + 1) / 2) (|∂ₜu|² - ‖∇u‖²)
  + (d + 1) V(u) - a u V'(u)` at `(t, x)`, where `d` is the dimension of `E` and `div q` is the
trace of the spatial derivative of `q`. -/
theorem timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux {V : ℝ → ℝ} (a t₀ : ℝ)
    (x₀ : E) (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    timeDeriv (waveDilationDensity V a t₀ x₀ u) t x -
        LinearMap.trace ℝ E (fderiv ℝ (waveDilationFlux V a t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      waveDilationMultiplier a t₀ x₀ u t x * (waveOp u t x + deriv V (u t x)) +
        (a + 1 - (finrank ℝ E + 1) / 2) * nullFormQ₀ u u t x +
        (finrank ℝ E + 1) * V (u t x) - a * u t x * deriv V (u t x) := by
  -- The mixed-partial terms cancel between `∂ₜe` and `div q`.
  rw [timeDeriv_def, deriv_waveDilationDensity a t₀ x₀ hu hV,
    trace_fderiv_waveDilationFlux a t₀ x₀ hu hV, waveOp_def]
  simp only [waveDilationMultiplier_def, waveLagrangian_def, nullFormQ₀_self, timeDeriv_def]
  ring

/-- **The dilation identity at the conformal weight.** For `a = (d - 1) / 2` the quadratic terms
of `TauCeti.timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux` cancel:
`∂ₜe - div q = M (∂ₜ²u - Δu + V'(u)) + (d + 1) V(u) - ((d - 1) / 2) u V'(u)`. -/
theorem timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux_conformalWeight {V : ℝ → ℝ}
    (t₀ : ℝ) (x₀ : E) (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hV : DifferentiableAt ℝ V (u t x)) :
    timeDeriv (waveDilationDensity V ((finrank ℝ E - 1) / 2) t₀ x₀ u) t x -
        LinearMap.trace ℝ E
          (fderiv ℝ (waveDilationFlux V ((finrank ℝ E - 1) / 2) t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      waveDilationMultiplier ((finrank ℝ E - 1) / 2) t₀ x₀ u t x *
          (waveOp u t x + deriv V (u t x)) +
        (finrank ℝ E + 1) * V (u t x) - (finrank ℝ E - 1) / 2 * u t x * deriv V (u t x) := by
  rw [timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux _ t₀ x₀ hu hV]
  ring

/-- **The dilation identity for a power potential.** For `p > 0`, `a = (d - 1) / 2` and the
potential `V(s) = |s|^(p + 1) / (p + 1)` of the defocusing equation
`∂ₜ²u - Δu + |u|^(p - 1) u = 0`, the bulk term is
`((d + 1) / (p + 1) - (d - 1) / 2) |u|^(p + 1)`. For `d ≥ 2` the coefficient vanishes exactly at
the conformal power `p = (d + 3) / (d - 1)` and is negative for larger `p`. -/
theorem timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux_abs_rpow {p : ℝ}
    (hp : 0 < p) (t₀ : ℝ) (x₀ : E) (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    timeDeriv (waveDilationDensity (fun r ↦ |r| ^ (p + 1) / (p + 1)) ((finrank ℝ E - 1) / 2)
          t₀ x₀ u) t x -
        LinearMap.trace ℝ E (fderiv ℝ (waveDilationFlux (fun r ↦ |r| ^ (p + 1) / (p + 1))
          ((finrank ℝ E - 1) / 2) t₀ x₀ u t) x : E →ₗ[ℝ] E) =
      waveDilationMultiplier ((finrank ℝ E - 1) / 2) t₀ x₀ u t x *
          (waveOp u t x + |u t x| ^ (p - 1) * u t x) +
        ((finrank ℝ E + 1) / (p + 1) - (finrank ℝ E - 1) / 2) * |u t x| ^ (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hV : HasDerivAt (fun r : ℝ ↦ |r| ^ (p + 1) / (p + 1)) (|u t x| ^ (p - 1) * u t x)
      (u t x) := by
    convert (hasDerivAt_abs_rpow (u t x) (by linarith : 1 < p + 1)).div_const (p + 1) using 1
    rw [show p + 1 - 2 = p - 1 by ring]
    field_simp
  rw [timeDeriv_waveDilationDensity_sub_trace_fderiv_waveDilationFlux_conformalWeight t₀ x₀ hu
    hV.differentiableAt, hV.deriv]
  have hpow := inner_ofReal_rpow_sub_two_smul (𝕜 := ℝ) hp1 (u t x)
  simp only [Real.inner_apply, Real.norm_eq_abs, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq,
    show p + 1 - 2 = p - 1 by ring] at hpow
  linear_combination (-(finrank ℝ E - 1) / 2 : ℝ) * hpow

end Identity

end TauCeti
