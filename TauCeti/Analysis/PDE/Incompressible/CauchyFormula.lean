/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.Calculus.FDeriv.ExactPullback
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.PDE.Incompressible.Circulation
import TauCeti.Dynamics.Flow.Volume

/-!
# Cauchy's vorticity formula

Let the velocity field `u` and the pressure `p` satisfy the momentum equation of the Euler
equations, `∂ₜu + (u·∇)u + ∇p = 0`, on a time interval `[a, b]`, and let `X` be the flow of `u`
with `X a = id`. **Cauchy's formula** states that the vorticity tensor `Ω = ∇u - (∇u)†` is
transported by the flow as a two-form:

`(DX_t(x))† Ω_t(X_t x) DX_t(x) = Ω_a(x)`.

If `u` is divergence-free, then `det DX_t = 1`, and the formula takes its classical forms:

* in the plane, the scalar vorticity is constant along trajectories, `ω_t(X_t x) = ω_a(x)`;
* in `ℝ³`, where `Ω h = ω × h`, the vorticity vector is stretched by the deformation of the fluid,
  `ω_t(X_t x) = DX_t(x) ω_a(x)`.

Since the flow of a divergence-free field also preserves volume, the distribution of the scalar
vorticity of a planar flow is conserved, and with it the integral of every function of the
vorticity and every `L^q` norm of the vorticity, `q = ∞` included.

Differentiating the momentum equation to obtain the vorticity equation
(`TauCeti.deriv_vorticity_add_fderiv_vorticity_add_comp_fderiv_add_adjoint_comp_eq_zero`) uses a
`C²` velocity. Here the velocity has one continuous derivative in space and the pressure has a
continuous gradient. Cauchy's formula is the equality of the exterior derivatives of the two sides
of Weber's formula (`TauCeti.IsFlowOn.exists_hasFDerivAt_innerSL_comp_fderiv_sub_innerSL`).

## Main results

* `TauCeti.IsFlowOn.adjoint_comp_vorticity_comp_fderiv`: Cauchy's formula in every dimension.
* `TauCeti.IsFlowOn.det_fderiv_smul_eq_fderiv_apply` and
  `TauCeti.IsFlowOn.eq_fderiv_apply_of_vorticity_eq`: Cauchy's formula in `ℝ³`.
* `Orientation.scalarVorticity_mul_det_fderiv` and `Orientation.scalarVorticity_flow_eq`: Cauchy's
  formula in the plane.
* `Orientation.map_scalarVorticity_eq`, `Orientation.integral_comp_scalarVorticity_eq` and
  `Orientation.eLpNorm_scalarVorticity_eq`: conservation of the distribution, of the integrals of
  functions and of the `L^q` norms of the scalar vorticity.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Proposition 1.8 and Section 1.6.
-/

public section

open ContinuousLinearMap MeasureTheory Module Set
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.IsFlowOn

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {u X : ℝ → E → E} {p : ℝ → E → ℝ} {a b t : ℝ} {K : ℝ≥0}
  (hX : IsFlowOn u X a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (u s))
  (hu : ∀ s ∈ Icc a b, Differentiable ℝ (u s))
  (hu' : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2) (Icc a b ×ˢ univ))
  (hp : ∀ s ∈ Icc a b, Differentiable ℝ (p s))
  (hp' : ContinuousOn (fun q : ℝ × E ↦ ∇ (p q.1) q.2) (Icc a b ×ˢ univ))
  (heq : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (u · x)
    (-(fderiv ℝ (u s) x (u s x) + ∇ (p s) x)) (Icc a b) s)

include hX hLip hu hu' hp hp' heq in
/-- **Cauchy's vorticity formula.** Let the velocity `u` and the pressure `p` satisfy
`∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and let `X` be the flow of `u`. The vorticity tensor is
transported by the flow as a two-form: `(DX_t)† Ω_t(X_t x) DX_t = Ω_a(x)`, where `DX_t` is the
derivative of `X t` at `x`. No incompressibility is needed. -/
theorem adjoint_comp_vorticity_comp_fderiv (ht : t ∈ Icc a b) (x : E) :
    adjoint (fderiv ℝ (X t) x) ∘L vorticity (u t) (X t x) ∘L fderiv ℝ (X t) x =
      vorticity (u a) x := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hcont (y : E) : ContinuousOn (u · y) (Icc a b) := fun s hs ↦ (heq s hs y).continuousWithinAt
  have hXd (y : E) := (hX.differentiable hcont hLip hu hu' ht y).hasFDerivAt
  have hXc' : ContinuousAt (fderiv ℝ (X t)) x :=
    ((hX.continuousOn_fderiv hcont hLip hu hu').comp_continuous
      (f := fun y ↦ (t, y)) (by fun_prop) fun _ ↦ ⟨ht, mem_univ _⟩).continuousAt
  obtain ⟨Q, hQ⟩ := hX.exists_hasFDerivAt_innerSL_comp_fderiv_sub_innerSL hLip hu hu' hp hp' heq ht
  refine ContinuousLinearMap.ext fun h ↦ ext_inner_right ℝ fun k ↦ ?_
  have key := sub_eq_sub_of_hasFDerivAt_comp_sub (.of_forall hQ) (.of_forall hXd) hXc'
    ((innerSL ℝ).hasFDerivAt.comp x ((hu t ht (X t x)).hasFDerivAt.comp x (hXd x)))
    ((innerSL ℝ).hasFDerivAt.comp x (hu a ha x).hasFDerivAt) h k
  simp only [comp_apply] at key
  rw [comp_apply, adjoint_inner_left, comp_apply, inner_vorticity_apply, inner_vorticity_apply,
    real_inner_comm _ (fderiv ℝ (X t) x h), real_inner_comm _ h]
  exact key

end General

section Three

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {u X : ℝ → ℝ³ → ℝ³} {p : ℝ → ℝ³ → ℝ} {a b t : ℝ} {K : ℝ≥0}
  (hX : IsFlowOn u X a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (u s))
  (hu : ∀ s ∈ Icc a b, Differentiable ℝ (u s))
  (hu' : ContinuousOn (fun q : ℝ × ℝ³ ↦ fderiv ℝ (u q.1) q.2) (Icc a b ×ˢ univ))
  (hp : ∀ s ∈ Icc a b, Differentiable ℝ (p s))
  (hp' : ContinuousOn (fun q : ℝ × ℝ³ ↦ ∇ (p q.1) q.2) (Icc a b ×ˢ univ))
  (heq : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (u · x)
    (-(fderiv ℝ (u s) x (u s x) + ∇ (p s) x)) (Icc a b) s)

include hX hLip hu hu' hp hp' heq

/-- **Cauchy's vorticity formula in `ℝ³`, for a compressible velocity.** Let the velocity `u` and
the pressure `p` satisfy `∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and let `X` be the flow of `u`. If
`ω₀` and `ω` are the vorticity vectors at `x` at time `a` and at `X t x` at time `t`, so that the
vorticity tensor is the cross product with them, then `det DX_t(x) • ω = DX_t(x) ω₀`. -/
theorem det_fderiv_smul_eq_fderiv_apply (ht : t ∈ Icc a b) {x ω₀ ω : ℝ³}
    (hω₀ : ∀ h, vorticity (u a) x h = euclideanCrossProduct ω₀ h)
    (hω : ∀ h, vorticity (u t) (X t x) h = euclideanCrossProduct ω h) :
    (fderiv ℝ (X t) x).det • ω = fderiv ℝ (X t) x ω₀ := by
  have hcont (y : ℝ³) : ContinuousOn (u · y) (Icc a b) :=
    fun s hs ↦ (heq s hs y).continuousWithinAt
  set M := fderiv ℝ (X t) x
  have hdet : M.det ≠ 0 := by
    rw [hX.det_fderiv hcont hLip hu hu' ht]
    exact (Real.exp_pos _).ne'
  obtain ⟨η, rfl⟩ : ∃ η, M η = ω :=
    (LinearMap.equivOfDetNeZero (M : ℝ³ →ₗ[ℝ] ℝ³) hdet).surjective ω
  rw [← map_smul]
  congr 1
  -- `M† [M η]ₓ M = det M • [η]ₓ`, so Cauchy's formula reads `det M • [η]ₓ = [ω₀]ₓ`.
  refine euclideanSoThreeEquiv.injective (Subtype.ext (LinearMap.ext fun h ↦ ?_))
  refine ext_inner_right ℝ fun k ↦ ?_
  have key := congrArg (fun T : ℝ³ →L[ℝ] ℝ³ ↦ ⟪T h, k⟫_ℝ)
    (hX.adjoint_comp_vorticity_comp_fderiv hLip hu hu' hp hp' heq ht x)
  simp only [comp_apply, adjoint_inner_left, hω₀, hω] at key
  have hmap := inner_euclideanCrossProduct_map_map (M : ℝ³ →ₗ[ℝ] ℝ³) η h k
  simp only [ContinuousLinearMap.coe_coe] at hmap
  rw [coe_euclideanSoThreeEquiv, coe_euclideanSoThreeEquiv, map_smul, LinearMap.smul_apply,
    real_inner_smul_left, ← key]
  exact hmap.symm

/-- **Cauchy's vorticity formula in `ℝ³`.** Let the divergence-free velocity `u` and the pressure
`p` satisfy the Euler equations on `[a, b]`, and let `X` be the flow of `u`. If `ω₀` and `ω` are
the vorticity vectors at `x` at time `a` and at `X t x` at time `t`, so that the vorticity tensor
is the cross product with them, then `ω = DX_t(x) ω₀`. -/
theorem eq_fderiv_apply_of_vorticity_eq
    (hdiv : ∀ s ∈ Icc a b, ∀ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ (u s) x : ℝ³ →ₗ[ℝ] ℝ³) = 0)
    (ht : t ∈ Icc a b) {x ω₀ ω : ℝ³}
    (hω₀ : ∀ h, vorticity (u a) x h = euclideanCrossProduct ω₀ h)
    (hω : ∀ h, vorticity (u t) (X t x) h = euclideanCrossProduct ω h) :
    ω = fderiv ℝ (X t) x ω₀ := by
  have h := hX.det_fderiv_smul_eq_fderiv_apply hLip hu hu' hp hp' heq ht hω₀ hω
  rwa [hX.det_fderiv_eq_one (fun y s hs ↦ (heq s hs y).continuousWithinAt) hLip hu hu' hdiv ht,
    one_smul] at h

end Three

end TauCeti.IsFlowOn

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2)) {u X : ℝ → E → E} {p : ℝ → E → ℝ} {a b t : ℝ} {K : ℝ≥0}

local notation "J" => o.rightAngleRotation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable (hX : IsFlowOn u X a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (u s))
  (hu : ∀ s ∈ Icc a b, Differentiable ℝ (u s))
  (hu' : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2) (Icc a b ×ˢ univ))
  (hp : ∀ s ∈ Icc a b, Differentiable ℝ (p s))
  (hp' : ContinuousOn (fun q : ℝ × E ↦ ∇ (p q.1) q.2) (Icc a b ×ˢ univ))
  (heq : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (u · x)
    (-(fderiv ℝ (u s) x (u s x) + ∇ (p s) x)) (Icc a b) s)
  (hdiv : ∀ s ∈ Icc a b, ∀ x, LinearMap.trace ℝ E (fderiv ℝ (u s) x : E →ₗ[ℝ] E) = 0)

include hX hLip hu hu' hp hp' heq

/-- **Cauchy's vorticity formula in the plane, for a compressible velocity.** Let the velocity `u`
and the pressure `p` satisfy `∂ₜu + (u·∇)u + ∇p = 0` on `[a, b]`, and let `X` be the flow of `u`.
Then the scalar vorticity satisfies `ω_t(X_t x) det DX_t(x) = ω_a(x)`. -/
theorem scalarVorticity_mul_det_fderiv (ht : t ∈ Icc a b) (x : E) :
    o.scalarVorticity (u t) (X t x) * (fderiv ℝ (X t) x).det = o.scalarVorticity (u a) x := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have hJ : (J : E →L[ℝ] E) ≠ 0 := fun h ↦ by
    simpa [he] using congrArg (fun T : E →L[ℝ] E ↦ ‖T e‖) h
  have h := hX.adjoint_comp_vorticity_comp_fderiv hLip hu hu' hp hp' heq ht x
  -- In the plane, `M† Ω M = det M • Ω` for a skew-adjoint `Ω`.
  have hskew : vorticity (u t) (X t x) ∈ skewAdjoint (E →L[ℝ] E) :=
    skewAdjoint.mem_iff.2 (by rw [star_eq_adjoint, adjoint_vorticity])
  have hdet := mul_mul_star_eq_det_smul Fact.out hskew (star (fderiv ℝ (X t) x))
  have hstar : (star (fderiv ℝ (X t) x)).det = (fderiv ℝ (X t) x).det := by
    rw [star_eq_adjoint, ContinuousLinearMap.det, ← adjoint_toLinearMap, LinearMap.det_adjoint,
      star_trivial, ContinuousLinearMap.det]
  rw [star_star, mul_assoc, hstar, star_eq_adjoint, mul_def, mul_def, h,
    o.vorticity_eq_scalarVorticity_smul, o.vorticity_eq_scalarVorticity_smul, smul_smul] at hdet
  rw [mul_comm]
  exact (smul_left_injective ℝ hJ hdet).symm

include hdiv

/-- **The vorticity of a planar flow is constant along trajectories.** Let the divergence-free
velocity `u` and the pressure `p` satisfy the Euler equations on `[a, b]`, and let `X` be the flow
of `u`. Then the scalar vorticity satisfies `ω_t(X_t x) = ω_a(x)`. -/
theorem scalarVorticity_flow_eq (ht : t ∈ Icc a b) (x : E) :
    o.scalarVorticity (u t) (X t x) = o.scalarVorticity (u a) x := by
  have h := o.scalarVorticity_mul_det_fderiv hX hLip hu hu' hp hp' heq ht x
  rwa [hX.det_fderiv_eq_one (fun y s hs ↦ (heq s hs y).continuousWithinAt) hLip hu hu' hdiv ht,
    mul_one] at h

/-- The scalar vorticity at the initial time is the scalar vorticity at time `t` composed with the
time map `X t` of the flow, which is a measurable embedding and preserves volume. -/
private theorem measurePreserving_and_measurableEmbedding_and_comp_eq [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (ht : t ∈ Icc a b) :
    MeasurePreserving (X t) μ μ ∧ MeasurableEmbedding (X t) ∧
      o.scalarVorticity (u t) ∘ X t = o.scalarVorticity (u a) := by
  have hcont (y : E) : ContinuousOn (u · y) (Icc a b) := fun s hs ↦ (heq s hs y).continuousWithinAt
  obtain ⟨e, he, -⟩ := hX.exists_homeomorph hcont hLip ht
  exact ⟨hX.measurePreserving hcont hLip hu hu' hdiv ht μ, he ▸ e.measurableEmbedding,
    funext (o.scalarVorticity_flow_eq hX hLip hu hu' hp hp' heq hdiv ht)⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Conservation of the distribution of the vorticity.** For a planar solution of the Euler
equations, the distribution of the scalar vorticity does not depend on time. -/
theorem map_scalarVorticity_eq (ht : t ∈ Icc a b) :
    μ.map (o.scalarVorticity (u t)) = μ.map (o.scalarVorticity (u a)) := by
  obtain ⟨hμ, -, hω⟩ := o.measurePreserving_and_measurableEmbedding_and_comp_eq hX hLip hu hu'
    hp hp' heq hdiv μ ht
  rw [← hω, ← Measure.map_map (o.continuous_scalarVorticity ?_).measurable hμ.measurable,
    hμ.map_eq]
  exact hu'.comp_continuous (f := fun x ↦ (t, x)) (by fun_prop) fun _ ↦ ⟨ht, mem_univ _⟩

/-- For a planar solution of the Euler equations, a function `Φ` of the scalar vorticity is
integrable at time `t` exactly when it is integrable at the initial time. -/
theorem integrable_comp_scalarVorticity_iff (ht : t ∈ Icc a b) {G : Type*} [NormedAddCommGroup G]
    (Φ : ℝ → G) :
    Integrable (fun x ↦ Φ (o.scalarVorticity (u t) x)) μ ↔
      Integrable (fun x ↦ Φ (o.scalarVorticity (u a) x)) μ := by
  obtain ⟨hμ, hemb, hω⟩ := o.measurePreserving_and_measurableEmbedding_and_comp_eq hX hLip hu hu'
    hp hp' heq hdiv μ ht
  rw [← hω]
  exact (hμ.integrable_comp_emb hemb).symm

/-- **Conservation of the integrals of functions of the vorticity.** For a planar solution of the
Euler equations, the integral of a function `Φ` of the scalar vorticity does not depend on
time. -/
theorem integral_comp_scalarVorticity_eq (ht : t ∈ Icc a b) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Φ : ℝ → G) :
    ∫ x, Φ (o.scalarVorticity (u t) x) ∂μ = ∫ x, Φ (o.scalarVorticity (u a) x) ∂μ := by
  obtain ⟨hμ, hemb, hω⟩ := o.measurePreserving_and_measurableEmbedding_and_comp_eq hX hLip hu hu'
    hp hp' heq hdiv μ ht
  rw [← hω]
  exact (hμ.integral_comp hemb _).symm

/-- **Conservation of the `L^q` norms of the vorticity.** For a planar solution of the Euler
equations, the `L^q` norm of the scalar vorticity, `0 ≤ q ≤ ∞`, does not depend on time. -/
theorem eLpNorm_scalarVorticity_eq (ht : t ∈ Icc a b) (q : ℝ≥0∞) :
    eLpNorm (o.scalarVorticity (u t)) q μ = eLpNorm (o.scalarVorticity (u a)) q μ := by
  obtain ⟨hμ, -, hω⟩ := o.measurePreserving_and_measurableEmbedding_and_comp_eq hX hLip hu hu'
    hp hp' heq hdiv μ ht
  rw [← hω, eLpNorm_comp_measurePreserving
    (o.continuous_scalarVorticity ?_).aestronglyMeasurable hμ]
  exact hu'.comp_continuous (f := fun x ↦ (t, x)) (by fun_prop) fun _ ↦ ⟨ht, mem_univ _⟩

end Orientation
