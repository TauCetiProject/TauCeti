/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Vorticity and the classical vorticity equation

The *vorticity* of a velocity field `u : E → E` on a real inner product space is the
antisymmetric part of its gradient, the skew-adjoint operator `Ω = ∇u − (∇u)†`, where
`∇u = fderiv ℝ u x` and `†` is the adjoint. In an orthonormal basis its entries are
`Ωⱼₖ = ∂ₖuⱼ − ∂ⱼuₖ`. It is twice Mathlib's `skewAdjointPart` of the gradient, which carries the
factor `1/2`.

For a velocity `u` and pressure `p` satisfying the momentum equation of the incompressible Euler
equations, `∂ₜu + (u·∇)u + ∇p = 0`, pointwise near `x` at time `t`, with `u` jointly `C²` in
`(t, x)` and `p t` spatially `C²`, the vorticity satisfies the **vorticity equation**

`∂ₜΩ + (u·∇)Ω + Ω ∇u + (∇u)† Ω = 0`

at `(t, x)`. Here the convective term is the spatial derivative of `Ω` in the direction `u`. The
pressure drops out because its Hessian is self-adjoint. The equation needs no incompressibility.
Taking the trace of the differentiated momentum equation instead gives, for a velocity that is
divergence-free near `(t, x)`, the Poisson equation `−Δp = trace ((∇u)²)` for the pressure.

On an oriented two-dimensional space with rotation `J` by `π/2`, the vorticity is a multiple of
`J`: `Ω = ω J`, where the *scalar vorticity* `ω = −trace (J ∇u)` is `∂₁u₂ − ∂₂u₁` in every
positively oriented orthonormal frame. The vorticity equation then becomes the scalar equation
`∂ₜω + u·∇ω + ω div u = 0`, which for divergence-free `u` is the transport equation
`∂ₜω + u·∇ω = 0`. The rigid rotation `u x = J x` has scalar vorticity `2`.

## Main definitions

* `TauCeti.vorticity`: the vorticity tensor `∇u − (∇u)†`.
* `Orientation.scalarVorticity`: the scalar vorticity `ω` of a planar velocity field.
* `Orientation.weakScalarVorticity`: the scalar vorticity `−trace (J U)` of a planar velocity
  field with weak derivative `U`, which is `∂₁u₂ − ∂₂u₁` in every positively oriented orthonormal
  frame (`Orientation.weakScalarVorticity_eq_inner_sub_inner`).

## Main results

* `TauCeti.vorticity_gradient`: a gradient has no vorticity.
* `TauCeti.deriv_vorticity_add_fderiv_vorticity_add_comp_fderiv_add_adjoint_comp_eq_zero`: the
  vorticity equation in every dimension.
* `TauCeti.neg_laplacian_eq_trace_fderiv_mul_fderiv`: the pressure Poisson equation
  `−Δp = trace ((∇u)²)` for divergence-free velocities.
* `Orientation.vorticity_eq_scalarVorticity_smul`: `Ω = ω J` in the plane.
* `Orientation.scalarVorticity_eq_inner_sub_inner`: `ω = ∂₁u₂ − ∂₂u₁` in an oriented frame.
* `Orientation.deriv_scalarVorticity_add_fderiv_scalarVorticity_add_mul_trace_eq_zero`:
  `∂ₜω + u·∇ω + ω div u = 0` in the plane.
* `Orientation.deriv_scalarVorticity_add_fderiv_scalarVorticity_eq_zero`: `∂ₜω + u·∇ω = 0` for
  divergence-free planar velocities.
* `Orientation.scalarVorticity_rightAngleRotation_gradient`: the stream-function field `J ∇ψ`
  has scalar vorticity `Δψ`.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 1 (the vorticity equation, its two-dimensional form and the pressure Poisson
  equation).
* T. Tao, *254A: Incompressible fluid equations*, Notes 3, 2018 (the vorticity tensor as the
  antisymmetric part of the gradient in every dimension).
-/

public section

open Filter Topology ContinuousLinearMap Module
open scoped Gradient InnerProductSpace Laplacian

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section CompleteSpace

variable [CompleteSpace E]

/-- The **vorticity** of a velocity field `u` at `x`: the antisymmetric part `∇u − (∇u)†` of its
gradient, a skew-adjoint operator (`TauCeti.vorticity_eq_fderiv_sub_adjoint`). It is twice
`skewAdjointPart ℝ (∇u)`, which is normalized as `(∇u − (∇u)†) / 2`. In an orthonormal basis its
entries are `∂ₖuⱼ − ∂ⱼuₖ`. -/
noncomputable def vorticity (u : E → E) (x : E) : E →L[ℝ] E :=
  (2 : ℝ) • (skewAdjointPart ℝ (fderiv ℝ u x) : E →L[ℝ] E)

theorem vorticity_def (u : E → E) (x : E) :
    vorticity u x = (2 : ℝ) • (skewAdjointPart ℝ (fderiv ℝ u x) : E →L[ℝ] E) :=
  (rfl)

/-- The vorticity is the gradient minus its adjoint: `Ω = ∇u − (∇u)†`. -/
theorem vorticity_eq_fderiv_sub_adjoint (u : E → E) (x : E) :
    vorticity u x = fderiv ℝ u x - adjoint (fderiv ℝ u x) := by
  rw [vorticity_def, skewAdjointPart_apply_coe, smul_invOf_smul, star_eq_adjoint]

/-- The vorticity paired with two vectors: `⟪Ω v, w⟫ = ⟪∇u v, w⟫ − ⟪v, ∇u w⟫`. -/
theorem inner_vorticity_apply (u : E → E) (x v w : E) :
    ⟪vorticity u x v, w⟫_ℝ = ⟪fderiv ℝ u x v, w⟫_ℝ - ⟪v, fderiv ℝ u x w⟫_ℝ := by
  rw [vorticity_eq_fderiv_sub_adjoint, sub_apply, inner_sub_left, adjoint_inner_left]

/-- The vorticity is skew-adjoint. -/
@[simp]
theorem adjoint_vorticity (u : E → E) (x : E) : adjoint (vorticity u x) = -vorticity u x := by
  rw [vorticity_eq_fderiv_sub_adjoint, map_sub, adjoint_adjoint, neg_sub]

/-- The vorticity vanishes exactly where the gradient is self-adjoint. -/
@[simp]
theorem vorticity_eq_zero_iff (u : E → E) (x : E) :
    vorticity u x = 0 ↔ IsSelfAdjoint (fderiv ℝ u x) := by
  rw [vorticity_eq_fderiv_sub_adjoint, sub_eq_zero, IsSelfAdjoint, star_eq_adjoint, eq_comm]

/-- A constant velocity field has no vorticity. -/
@[simp]
theorem vorticity_const (c : E) (x : E) : vorticity (fun _ : E ↦ c) x = 0 := by
  simp [vorticity_eq_fderiv_sub_adjoint]

/-- **A gradient has no vorticity.** The gradient of a function that is `C²` at `x` has
vorticity zero at `x`, since its derivative, the Hessian, is self-adjoint. -/
theorem vorticity_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    vorticity (∇ f) x = 0 := by
  rw [vorticity_eq_zero_iff, fderiv_gradient]
  exact hf.isSelfAdjoint_hessianOperator

/-- The vorticity is additive in velocity fields differentiable at the point. -/
theorem vorticity_add {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) : vorticity (u + v) x = vorticity u x + vorticity v x := by
  simp only [vorticity_def, fderiv_add hu hv, map_add, AddSubgroup.coe_add, smul_add]

/-- The vorticity is subtractive in velocity fields differentiable at the point. -/
theorem vorticity_sub {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) : vorticity (u - v) x = vorticity u x - vorticity v x := by
  simp only [vorticity_def, fderiv_sub hu hv, map_sub, AddSubgroup.coe_sub, smul_sub]

/-- The vorticity is at most twice the gradient: `‖Ω(x)‖ ≤ 2 ‖∇u(x)‖`. -/
theorem norm_vorticity_le (u : E → E) (x : E) : ‖vorticity u x‖ ≤ 2 * ‖fderiv ℝ u x‖ := by
  rw [vorticity_eq_fderiv_sub_adjoint]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, two_mul]

/-- The vorticity of a velocity field with continuous gradient is continuous. -/
theorem continuous_vorticity {u : E → E} (hu : Continuous (fderiv ℝ u)) :
    Continuous (vorticity u) := by
  simp_rw [funext (vorticity_eq_fderiv_sub_adjoint u)]
  exact hu.sub (adjoint.continuous.comp hu)

/-- The vorticity commutes with real scalar multiplication of the velocity field. -/
@[simp]
theorem vorticity_const_smul (c : ℝ) (u : E → E) (x : E) :
    vorticity (c • u) x = c • vorticity u x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]
    exact vorticity_const 0 x
  · have := invertibleOfNonzero hc
    rw [vorticity_def, fderiv_const_smul_of_invertible, map_smul, skewAdjoint.val_smul,
      smul_comm, vorticity_def]

/-- **The velocity-gradient equation.** Differentiating the momentum equation
`∂ₜu + (u·∇)u + ∇p = 0` in space gives `∂ₜ∇u + (u·∇)∇u + (∇u)² + ∇²p = 0`, with a self-adjoint
Hessian `∇²p`. The time derivative of `∇u` is identified with the spatial derivative of `∂ₜu`
through the symmetry of mixed partial derivatives. -/
private theorem exists_hasDerivAt_fderiv {u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0) :
    ∃ Adot : E →L[ℝ] E, ∃ D : E →L[ℝ] E →L[ℝ] E,
      HasDerivAt (fun s ↦ fderiv ℝ (u s) x) Adot t ∧ HasFDerivAt (fderiv ℝ (u t)) D x ∧
      Adot + D (u t x) + fderiv ℝ (u t) x * fderiv ℝ (u t) x + fderiv ℝ (∇ (p t)) x = 0 := by
  have hu2 : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry u) (t, x) := by simpa using hu
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ (Function.uncurry u) z :=
    (hu.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  -- the time derivative of `∇u` and the spatial derivative of `∂ₜu` are the same operator
  have hAdot : HasDerivAt (fun s ↦ fderiv ℝ (u s) x)
      (fderiv ℝ (timeFDeriv (Function.uncurry u) t) x) t := by
    refine (hasDerivAt_spatialFDeriv hu2).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with s hs
    simpa using fderiv_timeSlice hs
  have hdt : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
      (fderiv ℝ (timeFDeriv (Function.uncurry u) t) x) x :=
    hu.differentiableAt_timeFDeriv.hasFDerivAt.congr_of_eventuallyEq
      (hu.of_le (by norm_num)).deriv_parameterCurve_eventuallyEq_timeFDeriv
  -- the spatial second derivatives of `u t` and `p t`
  have hut : ContDiffAt ℝ 2 (u t) x := hu.comp x (contDiff_prodMk_right t).contDiffAt
  have hA : HasFDerivAt (fderiv ℝ (u t)) (fderiv ℝ (fderiv ℝ (u t)) x) x :=
    ((hut.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD : ∀ v w, fderiv ℝ (fderiv ℝ (u t)) x v w = fderiv ℝ (fderiv ℝ (u t)) x w v :=
    hut.isSymmSndFDerivAt (by simp)
  have hH : HasFDerivAt (∇ (p t)) (fderiv ℝ (∇ (p t)) x) x :=
    ((hp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨_, _, hAdot, hA, ?_⟩
  -- the momentum equation holds near `x`, so its spatial derivative at `x` vanishes
  have hF := (hdt.add (hA.clm_apply (hut.differentiableAt (by simp)).hasFDerivAt)).add hH
  have h0 : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y)
      (0 : E →L[ℝ] E) x := (hasFDerivAt_const (0 : E) x).congr_of_eventuallyEq heq
  ext v
  have hv := congrArg (fun T : E →L[ℝ] E ↦ T v) (hF.unique h0)
  simp only [add_apply, comp_apply, flip_apply, zero_apply, mul_def] at hv ⊢
  rw [hD] at hv
  rw [← hv]
  abel

/-- The vorticity version of `exists_hasDerivAt_fderiv`: the vorticity is differentiable in time
and space at `(t, x)`, and its derivatives satisfy the vorticity equation. -/
private theorem exists_hasDerivAt_vorticity {u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0) :
    ∃ Ωdot : E →L[ℝ] E, ∃ Ω' : E →L[ℝ] E →L[ℝ] E,
      HasDerivAt (fun s ↦ vorticity (u s) x) Ωdot t ∧ HasFDerivAt (vorticity (u t)) Ω' x ∧
      Ωdot + Ω' (u t x) + vorticity (u t) x ∘L fderiv ℝ (u t) x +
        adjoint (fderiv ℝ (u t) x) ∘L vorticity (u t) x = 0 := by
  obtain ⟨Adot, D, hAdot, hD, hsum⟩ := exists_hasDerivAt_fderiv hu hp heq
  set H := fderiv ℝ (∇ (p t)) x
  -- the Hessian of the pressure is self-adjoint, so the pressure drops out of the vorticity
  have hH : IsSelfAdjoint H := isSelfAdjoint_iff_isSymmetric.mpr <|
    isSymmetric_of_hasFDerivAt_gradient
      ((hp.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
      ((hp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hvort : ∀ (v : E → E) (y : E), vorticity v y = fderiv ℝ v y - star (fderiv ℝ v y) :=
    fun v y ↦ by rw [vorticity_eq_fderiv_sub_adjoint, star_eq_adjoint]
  refine ⟨Adot - star Adot, D - ((starL' ℝ : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E)) :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)).comp D, ?_, ?_, ?_⟩
  · exact (hAdot.sub hAdot.star).congr_of_eventuallyEq (.of_forall fun s ↦ hvort _ _)
  · exact (hD.sub hD.star).congr_of_eventuallyEq (.of_forall fun y ↦ hvort _ _)
  -- the algebra: `∂ₜΩ + Ω'u = (∂ₜA + Du) − (∂ₜA + Du)†` and `∂ₜA + Du = −(∇u)² − ∇²p`
  set A := fderiv ℝ (u t) x
  have hkey : Adot + D (u t x) = -(A * A) - H := by
    rw [← sub_eq_zero, ← hsum]
    abel
  have hstar : star Adot + star (D (u t x)) = -(star A * star A) - H := by
    rw [← star_add, hkey, star_sub, star_neg, star_mul, hH.star_eq]
  simp only [sub_apply, coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    starL'_apply, vorticity_eq_fderiv_sub_adjoint, ← star_eq_adjoint, ← mul_def]
  calc Adot - star Adot + (D (u t x) - star (D (u t x))) + (A - star A) * A +
        star A * (A - star A)
      = (Adot + D (u t x)) - (star Adot + star (D (u t x))) + (A - star A) * A +
        star A * (A - star A) := by abel
    _ = 0 := by rw [hkey, hstar]; noncomm_ring

/-- **The vorticity equation.** Let `u` be jointly `C²` in `(t, x)` and `p t` be `C²` at `x`,
and suppose that the momentum equation of the Euler equations,
`∂ₜu + (u·∇)u + ∇p = 0`, holds at time `t` near `x`. Then the vorticity `Ω = ∇u − (∇u)†`
satisfies `∂ₜΩ + (u·∇)Ω + Ω ∇u + (∇u)† Ω = 0` at `(t, x)`. No incompressibility is needed. -/
theorem deriv_vorticity_add_fderiv_vorticity_add_comp_fderiv_add_adjoint_comp_eq_zero
    {u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0) :
    deriv (fun s ↦ vorticity (u s) x) t + fderiv ℝ (vorticity (u t)) x (u t x) +
        vorticity (u t) x ∘L fderiv ℝ (u t) x + adjoint (fderiv ℝ (u t) x) ∘L vorticity (u t) x =
      0 := by
  obtain ⟨Ωdot, Ω', hΩdot, hΩ', h⟩ := exists_hasDerivAt_vorticity hu hp heq
  rwa [hΩdot.deriv, hΩ'.fderiv]

end CompleteSpace

/-- **The pressure Poisson equation.** Let `u` be jointly `C²` in `(t, x)`, divergence-free near
`(t, x)`, and `p t` be `C²` at `x`, and suppose that `∂ₜu + (u·∇)u + ∇p = 0` holds at time `t`
near `x`. Then `−Δp = trace ((∇u)²)` at `(t, x)`. -/
theorem neg_laplacian_eq_trace_fderiv_mul_fderiv [FiniteDimensional ℝ E] {u : ℝ → E → E}
    {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0)
    (hdiv : ∀ᶠ z in 𝓝 (t, x), LinearMap.trace ℝ E (fderiv ℝ (u z.1) z.2 : E →ₗ[ℝ] E) = 0) :
    -Δ (p t) x =
      LinearMap.trace ℝ E (fderiv ℝ (u t) x * fderiv ℝ (u t) x : E →L[ℝ] E) := by
  obtain ⟨Adot, D, hAdot, hD, hsum⟩ := exists_hasDerivAt_fderiv hu hp heq
  -- the trace, as a continuous linear functional on operators
  set τ := traceCLM ℝ E
  -- the divergence vanishes near `(t, x)`, so its time and space derivatives vanish there
  have ht : τ Adot = 0 := by
    have h₀ : HasDerivAt (fun s ↦ τ (fderiv ℝ (u s) x)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
        (((continuous_id.prodMk continuous_const).tendsto t).eventually hdiv).mono
          fun _ h ↦ by simpa only [τ, traceCLM_apply, id_eq] using h
    exact (τ.hasFDerivAt.comp_hasDerivAt t hAdot).unique h₀
  have hx : τ (D (u t x)) = 0 := by
    have h₀ : HasFDerivAt (fun y ↦ τ (fderiv ℝ (u t) y)) (0 : E →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq <|
        (((continuous_const.prodMk continuous_id).tendsto x).eventually hdiv).mono
          fun _ h ↦ by simpa only [τ, traceCLM_apply, id_eq] using h
    simpa using congrArg (fun T : E →L[ℝ] ℝ ↦ T (u t x)) ((τ.hasFDerivAt.comp x hD).unique h₀)
  have hΔ : Δ (p t) x = τ (fderiv ℝ (∇ (p t)) x) := by
    simp [τ, laplacian_eq_trace_iteratedGradientChain_one]
  have := congrArg τ hsum
  rw [map_add, map_add, map_add, ht, hx, map_zero, ← hΔ] at this
  rw [← traceCLM_apply]
  linarith

end TauCeti

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

local notation "J" => o.rightAngleRotation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- The **scalar vorticity** of a planar velocity field: `ω = −trace (J ∇u)`, which is
`∂₁u₂ − ∂₂u₁` in every positively oriented orthonormal frame
(`Orientation.scalarVorticity_eq_inner_sub_inner`) and satisfies `Ω = ω J`
(`Orientation.vorticity_eq_scalarVorticity_smul`). -/
noncomputable def scalarVorticity (u : E → E) (x : E) : ℝ :=
  -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L fderiv ℝ u x : E →L[ℝ] E)

theorem scalarVorticity_def (u : E → E) (x : E) :
    o.scalarVorticity u x = -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L fderiv ℝ u x : E →L[ℝ] E) :=
  (rfl)

/-- The **weak scalar vorticity** `ω = −trace (J U)` of a planar velocity field with weak
derivative `U`: the scalar vorticity with the classical derivative replaced by `U`
(`Orientation.scalarVorticity_eq_weakScalarVorticity`). It is `∂₁u₂ − ∂₂u₁` in every positively
oriented orthonormal frame (`Orientation.weakScalarVorticity_eq_inner_sub_inner`). -/
noncomputable def weakScalarVorticity (U : E → E →L[ℝ] E) (x : E) : ℝ :=
  -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L U x : E →L[ℝ] E)

theorem weakScalarVorticity_def (U : E → E →L[ℝ] E) (x : E) :
    o.weakScalarVorticity U x = -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L U x : E →L[ℝ] E) :=
  (rfl)

/-- The scalar vorticity of a field is the weak scalar vorticity of its derivative. -/
theorem scalarVorticity_eq_weakScalarVorticity (u : E → E) :
    o.scalarVorticity u = o.weakScalarVorticity (fderiv ℝ u) :=
  (rfl)

/-- The weak scalar vorticity in the positively oriented orthonormal frame `(e, J e)`:
`ω = ⟪J e, U e⟫ − ⟪e, U (J e)⟫`, that is, `∂₁u₂ − ∂₂u₁` for the weak derivative `U` of `u`. -/
theorem weakScalarVorticity_eq_inner_sub_inner (U : E → E →L[ℝ] E) (x : E) {e : E}
    (he : ‖e‖ = 1) : o.weakScalarVorticity U x = ⟪J e, U x e⟫_ℝ - ⟪e, U x (J e)⟫_ℝ := by
  rw [weakScalarVorticity_def, o.trace_eq_inner_add_inner he]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, o.inner_rightAngleRotation_swap,
    o.rightAngleRotation_rightAngleRotation, inner_neg_left]
  ring

/-- The weak scalar vorticity is additive in the derivative field. -/
@[simp]
theorem weakScalarVorticity_add (U V : E → E →L[ℝ] E) (x : E) :
    o.weakScalarVorticity (U + V) x = o.weakScalarVorticity U x + o.weakScalarVorticity V x := by
  simp only [weakScalarVorticity_def, Pi.add_apply, comp_add, toLinearMap_add, map_add, neg_add]

/-- The weak scalar vorticity commutes with negation of the derivative field. -/
@[simp]
theorem weakScalarVorticity_neg (U : E → E →L[ℝ] E) (x : E) :
    o.weakScalarVorticity (-U) x = -o.weakScalarVorticity U x := by
  simp [weakScalarVorticity_def]

/-- The weak scalar vorticity commutes with real scalar multiplication of the derivative field. -/
@[simp]
theorem weakScalarVorticity_const_smul (c : ℝ) (U : E → E →L[ℝ] E) (x : E) :
    o.weakScalarVorticity (c • U) x = c * o.weakScalarVorticity U x := by
  simp [weakScalarVorticity_def]

/-- A constant planar velocity field has scalar vorticity zero. -/
@[simp]
theorem scalarVorticity_const (c : E) (x : E) : o.scalarVorticity (fun _ : E ↦ c) x = 0 := by
  simp [scalarVorticity_def]

/-- The scalar vorticity is additive in velocity fields differentiable at the point. -/
theorem scalarVorticity_add {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    o.scalarVorticity (u + v) x = o.scalarVorticity u x + o.scalarVorticity v x := by
  simp only [scalarVorticity_def, fderiv_add hu hv, comp_add, toLinearMap_add,
    map_add, neg_add]

/-- The scalar vorticity commutes with real scalar multiplication of the velocity field. -/
@[simp]
theorem scalarVorticity_const_smul (c : ℝ) (u : E → E) (x : E) :
    o.scalarVorticity (c • u) x = c * o.scalarVorticity u x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_mul]
    exact o.scalarVorticity_const 0 x
  · have := invertibleOfNonzero hc
    simp only [scalarVorticity_def, fderiv_const_smul_of_invertible, comp_smul,
      toLinearMap_smul, map_smul, smul_eq_mul, mul_neg]

/-- The scalar vorticity of a planar velocity field with a continuous derivative is continuous. -/
theorem continuous_scalarVorticity {u : E → E} (hu : Continuous (fderiv ℝ u)) :
    Continuous (o.scalarVorticity u) := by
  have h : o.scalarVorticity u =
      fun x ↦ -traceCLM ℝ E ((J : E →L[ℝ] E) ∘L fderiv ℝ u x) := by
    ext x
    rw [scalarVorticity_def, traceCLM_apply]
  rw [h]
  fun_prop

/-- The scalar vorticity in the positively oriented orthonormal frame `(e, J e)`:
`ω = ⟪J e, ∇u e⟫ − ⟪e, ∇u (J e)⟫`, that is, `∂₁u₂ − ∂₂u₁`. -/
theorem scalarVorticity_eq_inner_sub_inner (u : E → E) (x : E) {e : E} (he : ‖e‖ = 1) :
    o.scalarVorticity u x = ⟪J e, fderiv ℝ u x e⟫_ℝ - ⟪e, fderiv ℝ u x (J e)⟫_ℝ := by
  rw [scalarVorticity_eq_weakScalarVorticity, o.weakScalarVorticity_eq_inner_sub_inner _ x he]

/-- **The planar vorticity is a multiple of the rotation.** In an oriented plane, the vorticity
tensor is `Ω = ω J`, with `ω` the scalar vorticity. -/
theorem vorticity_eq_scalarVorticity_smul (u : E → E) (x : E) :
    vorticity u x = o.scalarVorticity u x • (J : E →L[ℝ] E) := by
  rw [vorticity_eq_fderiv_sub_adjoint, o.sub_adjoint_eq_neg_trace_smul_rightAngleRotation,
    scalarVorticity_def]

/-- The scalar vorticity vanishes exactly where the gradient is self-adjoint, that is, where the
vorticity tensor vanishes. -/
@[simp]
theorem scalarVorticity_eq_zero_iff (u : E → E) (x : E) :
    o.scalarVorticity u x = 0 ↔ IsSelfAdjoint (fderiv ℝ u x) := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have hJ : (J : E →L[ℝ] E) ≠ 0 := fun h ↦ by
    simpa [he] using congrArg (fun T : E →L[ℝ] E ↦ ‖T e‖) h
  rw [← vorticity_eq_zero_iff, o.vorticity_eq_scalarVorticity_smul, smul_eq_zero, or_iff_left hJ]

/-- **The scalar vorticity equation.** Let `u` be jointly `C²` in `(t, x)` on an oriented plane
and `p t` be `C²` at `x`, and suppose that `∂ₜu + (u·∇)u + ∇p = 0` holds at time `t` near `x`.
Then the scalar vorticity satisfies `∂ₜω + u·∇ω + ω div u = 0` at `(t, x)`, where
`div u = trace ∇u`. -/
theorem deriv_scalarVorticity_add_fderiv_scalarVorticity_add_mul_trace_eq_zero
    {u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0) :
    deriv (fun s ↦ o.scalarVorticity (u s) x) t +
        fderiv ℝ (o.scalarVorticity (u t)) x (u t x) +
        o.scalarVorticity (u t) x * LinearMap.trace ℝ E (fderiv ℝ (u t) x : E →ₗ[ℝ] E) = 0 := by
  obtain ⟨Ωdot, Ω', hΩdot, hΩ', h⟩ := exists_hasDerivAt_vorticity hu hp heq
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  -- the scalar vorticity is the entry `⟪J e, Ω e⟫` of the vorticity tensor
  obtain ⟨ℓ, hℓJ⟩ : ∃ ℓ : (E →L[ℝ] E) →L[ℝ] ℝ, ∀ a : ℝ, ℓ (a • (J : E →L[ℝ] E)) = a :=
    ⟨(innerSL ℝ (J e)).comp (apply ℝ E e), fun a ↦ by simp [he]⟩
  have hℓ : ∀ (v : E → E) (y : E), ℓ (vorticity v y) = o.scalarVorticity v y := fun v y ↦ by
    rw [o.vorticity_eq_scalarVorticity_smul, hℓJ]
  have h₁ : HasDerivAt (fun s ↦ o.scalarVorticity (u s) x) (ℓ Ωdot) t := by
    simpa only [Function.comp_def, hℓ] using ℓ.hasFDerivAt.comp_hasDerivAt t hΩdot
  have h₂ : HasFDerivAt (o.scalarVorticity (u t)) (ℓ ∘L Ω') x := by
    simpa only [Function.comp_def, hℓ] using ℓ.hasFDerivAt.comp x hΩ'
  rw [h₁.deriv, h₂.fderiv, ContinuousLinearMap.comp_apply]
  rw [o.vorticity_eq_scalarVorticity_smul, smul_comp, comp_smul, add_assoc _ (_ • _), ← smul_add,
    o.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation, smul_smul] at h
  -- apply `ℓ` to the vorticity equation, whose last term is now a multiple of `J`
  simpa only [map_add, hℓJ, map_zero] using congrArg ℓ h

/-- **Transport of the scalar vorticity.** For a velocity field that is divergence-free at
`(t, x)` and satisfies the momentum equation `∂ₜu + (u·∇)u + ∇p = 0` at time `t` near `x`, the
scalar vorticity is transported by the flow: `∂ₜω + u·∇ω = 0` at `(t, x)`. -/
theorem deriv_scalarVorticity_add_fderiv_scalarVorticity_eq_zero
    {u : ℝ → E → E} {p : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) (hp : ContDiffAt ℝ 2 (p t) x)
    (heq : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t + fderiv ℝ (u t) y (u t y) + ∇ (p t) y = 0)
    (hdiv : LinearMap.trace ℝ E (fderiv ℝ (u t) x : E →ₗ[ℝ] E) = 0) :
    deriv (fun s ↦ o.scalarVorticity (u s) x) t +
      fderiv ℝ (o.scalarVorticity (u t)) x (u t x) = 0 := by
  simpa [hdiv] using
    o.deriv_scalarVorticity_add_fderiv_scalarVorticity_add_mul_trace_eq_zero hu hp heq

/-- **Rigid rotation.** The rotation `u x = J x` by `π/2` has scalar vorticity `2`. -/
@[simp]
theorem scalarVorticity_rightAngleRotation (x : E) : o.scalarVorticity J x = 2 := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  rw [o.scalarVorticity_eq_inner_sub_inner _ x he, LinearIsometryEquiv.fderiv]
  simp [he]
  norm_num

/-- **The vorticity of a stream-function field is the Laplacian of the stream function.** For a
function `ψ` on an oriented plane, the scalar vorticity of `J ∇ψ` is `Δψ`. Both sides use Mathlib's
totalized derivatives, so no regularity of `ψ` is needed. -/
theorem scalarVorticity_rightAngleRotation_gradient {ψ : E → ℝ} (x : E) :
    o.scalarVorticity (fun y ↦ J (∇ ψ y)) x = Δ ψ x := by
  have hderiv : fderiv ℝ (fun y ↦ J (∇ ψ y)) x = (J : E →L[ℝ] E) ∘L fderiv ℝ (∇ ψ) x :=
    o.rightAngleRotation.comp_fderiv
  have hJJ : (J : E →L[ℝ] E) ∘L ((J : E →L[ℝ] E) ∘L fderiv ℝ (∇ ψ) x) = -fderiv ℝ (∇ ψ) x := by
    ext v
    simp
  rw [o.scalarVorticity_def, hderiv, hJJ, laplacian_eq_trace_iteratedGradientChain_one]
  simp

end Orientation
