/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Strip
public import TauCeti.Analysis.Sobolev.Strip.Slicing.TrajectoryOperator
public import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev
public import TauCeti.Geometry.Symplectic.Lagrangian.Rotation
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.Geometry.Symplectic.AlmostComplex.Rotation
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Geometry.Symplectic.Lagrangian.CompatibleMetric
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Slicing `W^{1,2}` of the strip at Lagrangian boundary conditions

Let `V` be a finite-dimensional real inner product space with a symplectic form `ω` and an almost
complex structure `J` compatible with it, `ω(v, J w) = ⟪v, w⟫`, and let `L₀` and `L₁` be Lagrangian
subspaces, not necessarily transverse. Slicing a section of the strip into the path of its slices
is a continuous linear map `TauCeti.StripSobolev.sliceH1L` from the Sobolev space
`W^{1,2}_L(ℝ × [0, 1], V)` of sections with boundary values in `L₀` and `L₁` to the space
`L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` of paths of paths, and it is bounded below
(`TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`). This file proves that it is onto
(`TauCeti.StripSobolev.surjective_sliceH1L`), so that slicing is an isomorphism of Banach spaces,
`TauCeti.StripSobolev.sliceH1Equiv (surjective_sliceH1L hg hL₀ hL₁)`.

Surjectivity is read off from a model operator which is an isomorphism in both realizations.
At transverse boundary conditions the Cauchy–Riemann operator `∂s + J ∂t` is one
(`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). In general it is not: when `L₀` and `L₁` meet,
the constant sections in `L₀ ∩ L₁` make `0` an eigenvalue of the asymptotic operator `-J ∂t`.
Instead the model is `∂s + J ∂t - θ = ∂s + J (∂t + θ J)` for an angle `θ` at which the rotated
subspace `R_θ L₁` is transverse to `L₀`, where `R_θ = cos θ + sin θ J`; such angles exist in every
interval (`TauCeti.SymplecticForm.IsIsotropic.exists_mem_Ioo_disjoint_map_rotation`).

* **The Sobolev realization.** In the frame `e^{-θ t J} = cos (θ t) - sin (θ t) J`, which is the
  identity at `t = 0` and carries `R_θ L₁` to `L₁` at `t = 1`, reading sections is an isomorphism
  `W^{1,2}(L₀, R_θ L₁) ≃ W^{1,2}(L₀, L₁)` (`TauCeti.StripSobolev.frameSobolevEquiv`). Since
  `∂t e^{-θ t J} = -θ J e^{-θ t J}`, it carries `∂s + J ∂t` at the transverse boundary conditions
  `L₀` and `R_θ L₁` to `∂s + J ∂t - θ` at `L₀` and `L₁`, followed by the frame. So
  `∂s + J ∂t - θ` is an isomorphism on `W^{1,2}_L(ℝ × [0, 1], V)`
  (`TauCeti.StripSobolev.isInvertible_jetOperator_firstOrderJetCoeff_neg_smul_id`).
* **The trajectory realization.** The coefficient `S₀ = -θ J` is `J`-symmetric, and the boundary
  value problem `w' + θ J w = f`, `w 0 ∈ L₀`, `w 1 ∈ L₁` is uniquely solvable, since its solutions
  of `w' = -θ J w` are `w t = e^{-θ t J} w 0` and `e^{-θ J} L₀` is transverse to `L₁`. So the
  trajectory realization `u ↦ (ι ∘ u)' + J (u' - S₀ u)` is an isomorphism
  (`TauCeti.PathSobolev.isInvertible_domainTrajectoryOperator_valueL`).

Slicing intertwines the two (`TauCeti.StripSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`).
Given a path `u`, let `x` be the section whose image under the model operator is the section whose
slices are the trajectory operator of `u`; then `u` and the path of slices of `x` have the same
image under the injective trajectory operator, so they agree.

**Strips between nondegenerate chords.** Since slicing is onto, the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` and the trajectory operator of the operators
`J (d/dt - S(s))` are Fredholm together, with the same index
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`). For a
continuous path `S` of coefficients converging to `J`-symmetric coefficients `S₋` and `S₊` whose
boundary value problems are uniquely solvable, which are the nondegenerate chords at the two ends
of a Floer strip, the trajectory operator is Fredholm with an index depending only on `S₋` and
`S₊` (`TauCeti.Analysis.ODE.BoundaryValue.Strip`). Hence the realization of
`∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` is Fredholm
(`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`), its index depends only on
the end chords (`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_of_tendsto`), and it is
zero when every chord along the strip is nondegenerate
(`TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible`). This is
the linearized Floer operator along a strip, read in a unitary trivialization in which the
boundary conditions are the constant Lagrangian subspaces `L₀` and `L₁`, which need not be
transverse.

This is the strip counterpart of the slicing isomorphism `TauCeti.CylinderSobolev.sliceH1Equiv` of
the cylinder and of the Fredholm theory of cylinder operators through paths of loops in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops`.

## Main results

* `TauCeti.StripSobolev.isInvertible_jetOperator_firstOrderJetCoeff_neg_smul_id`: if `R_θ L₁` is
  transverse to `L₀`, then `∂s + J ∂t - θ` is an isomorphism on `W^{1,2}_L(ℝ × [0, 1], V)`.
* `TauCeti.StripSobolev.surjective_sliceH1L`: at Lagrangian boundary conditions, every path in
  `L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` is the path of slices of a section of
  `W^{1,2}_L(ℝ × [0, 1], V)`.
* `TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`,
  `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_of_tendsto`: between nondegenerate
  chords, `∂s + J (∂t - S(s, t))` is Fredholm on `W^{1,2}`, with an index depending only on the
  chords.
* `TauCeti.StripSobolev.index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible`: a strip
  along nondegenerate chords has index zero.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the Fredholm theory of `∂s + A(s)` over a common domain, and its
  application to Cauchy–Riemann operators on strips with Lagrangian boundary conditions).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  (real Cauchy–Riemann operators read in trivializations).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Real
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- A finite-dimensional real inner product space is complete, as slicing needs. -/
local instance instCompleteSpaceStripSlice : CompleteSpace V := FiniteDimensional.completeSpace ℝ V

/-! ### Rotating the boundary condition at `t = 1` -/

section Gauge

variable (K : AlmostComplexStructure V) (θ : ℝ)

/-- The frame `(s, t) ↦ cos (θ t) + sin (θ t) K` of the strip is smooth. -/
private theorem contDiff_rotation_cos_sin :
    ContDiff ℝ 2 fun z : ℝ × ℝ ↦ K.rotation (cos (θ * z.2), sin (θ * z.2)) := by
  simp only [AlmostComplexStructure.rotation_def]
  exact ((contDiff_cos.comp (contDiff_const.mul contDiff_snd)).smul contDiff_const).add
    ((contDiff_sin.comp (contDiff_const.mul contDiff_snd)).smul contDiff_const)

/-- The frame `(s, t) ↦ cos (θ t) + sin (θ t) K` is bounded by `1 + ‖K‖`. -/
private theorem norm_rotation_cos_sin_le (z : ℝ × ℝ) :
    ‖K.rotation (cos (θ * z.2), sin (θ * z.2))‖ ≤
      1 + ‖LinearMap.toContinuousLinearMap K.toLinearMap‖ :=
  K.norm_rotation_le (cos_sq_add_sin_sq _)

/-- The derivative of the frame `(s, t) ↦ cos (θ t) + sin (θ t) K` in the direction `(a, b)` is
`b θ K (cos (θ t) + sin (θ t) K)`. -/
private theorem fderiv_rotation_cos_sin_apply (z a : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ K.rotation (cos (θ * z.2), sin (θ * z.2))) z a =
      a.2 • θ • (LinearMap.toContinuousLinearMap K.toLinearMap).comp
        (K.rotation (cos (θ * z.2), sin (θ * z.2))) := by
  rw [← Function.comp_def (fun t ↦ K.rotation (cos (θ * t), sin (θ * t))) Prod.snd,
    fderiv_comp_snd, (K.hasDerivAt_rotation_cos_sin θ z.2).hasFDerivAt.fderiv]
  simp

/-- The derivative of the frame `(s, t) ↦ cos (θ t) + sin (θ t) K` is bounded by
`|θ| ‖K‖ (1 + ‖K‖)`. -/
private theorem norm_fderiv_rotation_cos_sin_le (z : ℝ × ℝ) :
    ‖fderiv ℝ (fun z : ℝ × ℝ ↦ K.rotation (cos (θ * z.2), sin (θ * z.2))) z‖ ≤
      |θ| * (‖LinearMap.toContinuousLinearMap K.toLinearMap‖ *
        (1 + ‖LinearMap.toContinuousLinearMap K.toLinearMap‖)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  have h₁ : ‖a.2‖ ≤ ‖a‖ := norm_snd_le a
  have h₂ := (ContinuousLinearMap.opNorm_comp_le (LinearMap.toContinuousLinearMap K.toLinearMap)
    (K.rotation (cos (θ * z.2), sin (θ * z.2)))).trans
    (mul_le_mul_of_nonneg_left (norm_rotation_cos_sin_le K θ z) (norm_nonneg _))
  rw [fderiv_rotation_cos_sin_apply, norm_smul, norm_smul, Real.norm_eq_abs θ]
  calc ‖a.2‖ * (|θ| * ‖(LinearMap.toContinuousLinearMap K.toLinearMap).comp
          (K.rotation (cos (θ * z.2), sin (θ * z.2)))‖)
      ≤ ‖a‖ * (|θ| * (‖LinearMap.toContinuousLinearMap K.toLinearMap‖ *
          (1 + ‖LinearMap.toContinuousLinearMap K.toLinearMap‖))) := by gcongr
    _ = _ := by ring

variable {K θ} in
/-- In the frame `e^{-θ t J} = cos (θ t) - sin (θ t) J`, the operator `∂s + J ∂t - θ` reads as
`∂s + J ∂t`: changing the frame and then applying `∂s + J ∂t - θ` is applying `∂s + J ∂t` and then
the frame. -/
private theorem firstOrderJetCoeff_comp_frameJetCoeff_rotation (z : ℝ × ℝ) :
    (firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap)
        (-θ • ContinuousLinearMap.id ℝ V)).comp
      (frameJetCoeff (fun z : ℝ × ℝ ↦ (-J).rotation (cos (θ * z.2), sin (θ * z.2))) z) =
      ((-J).rotation (cos (θ * z.2), sin (θ * z.2))).comp (cauchyRiemannJetCoeff J) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, fderiv_rotation_cos_sin_apply,
    firstOrderJetCoeff_apply, cauchyRiemannJetCoeff_apply]
  simp [J.apply_add, J.apply_smul, J.apply_apply]
  module

end Gauge

/-- **Rotating the boundary condition.** Let `J` be compatible with `ω` in the inner product, let
`L₀` and `L₁` be Lagrangian subspaces, not necessarily transverse, and let `θ` be an angle at which
the rotated subspace `R_θ L₁` is transverse to `L₀`, where `R_θ = cos θ + sin θ J`. Then the
operator `∂s + J ∂t - θ` is an isomorphism from `W^{1,2}_L(ℝ × [0, 1], V)` onto
`L²(ℝ × [0, 1], V)`. Reading sections in the frame `e^{-θ t J}` identifies it with the
Cauchy–Riemann operator `∂s + J ∂t` at the transverse boundary conditions `L₀` and `R_θ L₁`,
followed by the frame. Such angles exist in every interval
(`TauCeti.SymplecticForm.IsIsotropic.exists_mem_Ioo_disjoint_map_rotation`). -/
theorem isInvertible_jetOperator_firstOrderJetCoeff_neg_smul_id
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) {θ : ℝ}
    (hθ : Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))) :
    ((jetOperator 2 stripMeasure fun _ ↦ firstOrderJetCoeff
        (LinearMap.toContinuousLinearMap J.toLinearMap) (-θ • ContinuousLinearMap.id ℝ V)).comp
      (H1 L₀ L₁).subtypeL).IsInvertible := by
  set F₁ := L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)
  set Φ : ℝ × ℝ → V →L[ℝ] V := fun z ↦ (-J).rotation (cos (θ * z.2), sin (θ * z.2))
  set Ψ : ℝ × ℝ → V →L[ℝ] V := fun z ↦ J.rotation (cos (θ * z.2), sin (θ * z.2))
  have hΨΦ (z : ℝ × ℝ) : (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V :=
    J.rotation_comp_rotation_neg (cos_sq_add_sin_sq _)
  have hΦΨ (z : ℝ × ℝ) : (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ V :=
    J.rotation_neg_comp_rotation (cos_sq_add_sin_sq _)
  -- Along `t = 0` both frames are the identity; along `t = 1` they exchange `L₁` and `R_θ L₁`.
  have hΦ₀ (s : ℝ) : Set.MapsTo (Φ (s, 0)) L₀ L₀ := fun v hv ↦ by simpa [Φ] using hv
  have hΨ₀ (s : ℝ) : Set.MapsTo (Ψ (s, 0)) L₀ L₀ := fun v hv ↦ by simpa [Ψ] using hv
  have hΨ₁ (s : ℝ) : Set.MapsTo (Ψ (s, 1)) L₁ F₁ := fun v hv ↦ by
    simpa [Ψ, F₁] using Submodule.mem_map_of_mem (f := (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)) hv
  have hΦ₁ (s : ℝ) : Set.MapsTo (Φ (s, 1)) F₁ L₁ := by
    rintro _ ⟨w, hw, rfl⟩
    have h := congrArg (· w) (J.rotation_neg_comp_rotation (c := (cos θ, sin θ))
      (cos_sq_add_sin_sq θ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    simp only [Φ, mul_one, ContinuousLinearMap.coe_coe]
    rwa [h]
  set E := frameSobolevEquiv (p := 2) (contDiff_rotation_cos_sin (-J) θ) hΦ₀ hΦ₁
    (norm_rotation_cos_sin_le (-J) θ) (norm_fderiv_rotation_cos_sin_le (-J) θ)
    (contDiff_rotation_cos_sin J θ) hΨ₀ hΨ₁ (norm_rotation_cos_sin_le J θ)
    (norm_fderiv_rotation_cos_sin_le J θ) hΨΦ hΦΨ
  have hΦm : MemLp Φ ∞ stripMeasure :=
    memLp_top_of_bound (contDiff_rotation_cos_sin (-J) θ).continuous.aestronglyMeasurable _
      (ae_of_all _ (norm_rotation_cos_sin_le (-J) θ))
  have hΨm : MemLp Ψ ∞ stripMeasure :=
    memLp_top_of_bound (contDiff_rotation_cos_sin J θ).continuous.aestronglyMeasurable _
      (ae_of_all _ (norm_rotation_cos_sin_le J θ))
  have hN := memLp_top_const (μ := stripMeasure) (firstOrderJetCoeff
    (LinearMap.toContinuousLinearMap J.toLinearMap) (-θ • ContinuousLinearMap.id ℝ V))
  have hCR := memLp_top_const (μ := stripMeasure) (cauchyRiemannJetCoeff J)
  -- In the frame `Φ` the operator is `∂s + J ∂t` at `L₀` and `R_θ L₁`, followed by `Φ`.
  have hkey : ((jetOperator 2 stripMeasure fun _ ↦ firstOrderJetCoeff
        (LinearMap.toContinuousLinearMap J.toLinearMap) (-θ • ContinuousLinearMap.id ℝ V)).comp
      (H1 L₀ L₁).subtypeL).comp (E : H1 L₀ F₁ →L[ℝ] H1 L₀ L₁) =
      (Lp.operatorMultiplication 2 (hΦm.toLp Φ)).comp (cauchyRiemann J L₀ F₁) := by
    rw [coe_frameSobolevEquiv, jetOperator_comp_subtypeL_comp_frameSobolevL
        (contDiff_rotation_cos_sin (-J) θ) hΦ₀ hΦ₁ (norm_rotation_cos_sin_le (-J) θ)
        (norm_fderiv_rotation_cos_sin_le (-J) θ) hN,
      funext firstOrderJetCoeff_comp_frameJetCoeff_rotation,
      jetOperator_comp_eq_operatorMultiplication_comp hΦm hCR]
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, cauchyRiemann_apply]
  rw [← ContinuousLinearMap.isInvertible_comp_equiv (e := E), hkey]
  exact (Lp.isInvertible_operatorMultiplication_of_comp_eq_id hΦm hΨm (ae_of_all _ hΨΦ)
    (ae_of_all _ hΦΨ)).comp
    (isInvertible_cauchyRiemann hg hL₀ (hL₁.map_rotation hg θ) hθ)

/-! ### Slicing is onto -/

/-- The propagator of `w' = -θ J w` is the rotation `cos θ - sin θ J` at time one. -/
private theorem dysonSeriesLeft_neg_smul_one (θ : ℝ) :
    dysonSeriesLeft (fun _ ↦ -θ • LinearMap.toContinuousLinearMap J.toLinearMap) 1 =
      (-J).rotation (cos θ, sin θ) := by
  have h := eq_dysonSeriesLeft_mul (p := fun _ ↦ -θ • LinearMap.toContinuousLinearMap J.toLinearMap)
    continuous_const (f := fun t ↦ (-J).rotation (cos (θ * t), sin (θ * t))) (fun t ↦ by
      convert (-J).hasDerivAt_rotation_cos_sin θ t using 1
      ext v
      simp) 1
  have h0 : (-J).rotation (cos (θ * 0), sin (θ * 0)) = 1 := by
    ext v
    simp
  rw [h0, mul_one, mul_one] at h
  exact h.symm

/-- The trajectory realization `u ↦ (ι ∘ u)' + J (u' + θ J u)` of `∂s + J ∂t - θ` is an isomorphism
when the rotated subspace `R_θ L₁` is transverse to `L₀`: the coefficient `-θ J` is `J`-symmetric,
and the boundary value problem `w' + θ J w = f`, `w 0 ∈ L₀`, `w 1 ∈ L₁` is uniquely solvable since
`e^{-θ J} L₀` is transverse to `L₁`. -/
private theorem isInvertible_domainTrajectoryOperator_neg_smul (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) {θ : ℝ}
    (hθ : Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))) :
    (WeakDerivStep.domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := 2)
      (PathSobolev.valueL L₀ L₁)
      (((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
        (PathSobolev.boundaryValueOperator L₀ L₁ ((memLp_top_const (μ := μ₁)
          (-θ • LinearMap.toContinuousLinearMap J.toLinearMap)).toLp _)))).IsInvertible := by
  set S₀ : V →L[ℝ] V := -θ • LinearMap.toContinuousLinearMap J.toLinearMap
  have hdim : Module.finrank ℝ L₀ + Module.finrank ℝ L₁ = Module.finrank ℝ V := by
    have h₀ := hL₀.two_mul_finrank
    have h₁ := hL₁.two_mul_finrank
    omega
  refine PathSobolev.isInvertible_domainTrajectoryOperator_valueL
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    ((memLp_top_const S₀).coeFn_toLp.mono fun t ht u v ↦ by
      rw [ht]
      simp [S₀, inner_smul_left, inner_smul_right])
    (PathSobolev.isInvertible_boundaryValueOperator (memLp_top_const S₀).coeFn_toLp
      continuous_const ?_ hdim)
  rw [dysonSeriesLeft_neg_smul_one]
  -- Rotating back by `R_{-θ}` carries `L₀ ∩ R_θ L₁ = 0` to `R_{-θ} L₀ ∩ L₁ = 0`.
  have hinv : ((-J).rotation (cos θ, sin θ) : V →ₗ[ℝ] V).comp
      (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V) = LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    simpa using congrArg (· v) (J.rotation_neg_comp_rotation (c := (cos θ, sin θ))
      (cos_sq_add_sin_sq θ))
  have hinj : Function.Injective ((-J).rotation (cos θ, sin θ) : V →ₗ[ℝ] V) :=
    Function.LeftInverse.injective (g := J.rotation (cos θ, sin θ)) fun v ↦ by
      simpa using congrArg (· v) (J.rotation_comp_rotation_neg (c := (cos θ, sin θ))
        (cos_sq_add_sin_sq θ))
  have h := Submodule.disjoint_map hinj hθ
  rwa [← Submodule.map_comp, hinv, Submodule.map_id] at h

/-- **Slicing is onto** at Lagrangian boundary conditions: for `J` compatible with `ω` in the inner
product and Lagrangian subspaces `L₀` and `L₁`, every path
`u ∈ L²(ℝ, H1 L₀ L₁) ∩ W^{1,2}(ℝ, L²((0, 1], V))` is the path of slices of a section of
`W^{1,2}_L(ℝ × [0, 1], V)`. -/
theorem surjective_sliceH1L (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) : Function.Surjective (sliceH1L L₀ L₁) := by
  -- The model operator is `∂s + J ∂t - θ = ∂s + J (∂t - S₀)`, `S₀ = -θ J`, for an angle `θ` at
  -- which `R_θ L₁` is transverse to `L₀`.
  obtain ⟨θ, -, hθ⟩ :=
    hL₀.isIsotropic.exists_mem_Ioo_disjoint_map_rotation hg hL₁.isIsotropic zero_lt_one
  intro u
  set Jc : V →L[ℝ] V := LinearMap.toContinuousLinearMap J.toLinearMap
  set S₀ : V →L[ℝ] V := -θ • Jc
  set Sc : Lp (V →L[ℝ] V) ∞ μ₁ := (memLp_top_const (μ := μ₁) S₀).toLp _
  set A₀ : PathSobolev.H1 L₀ L₁ →L[ℝ] Lp V 2 μ₁ :=
    (Jc.compLpL 2 μ₁).comp (PathSobolev.boundaryValueOperator L₀ L₁ Sc)
  set T := WeakDerivStep.domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := 2)
    (PathSobolev.valueL L₀ L₁) A₀
  have hT : Function.Injective T := ((ContinuousLinearMap.isInvertible_iff_bijective (f := T)).1
    (isInvertible_domainTrajectoryOperator_neg_smul hg hL₀ hL₁ hθ)).1
  have hD := ((ContinuousLinearMap.isInvertible_iff_bijective).1
    (isInvertible_jetOperator_firstOrderJetCoeff_neg_smul_id hg hL₀ hL₁ hθ)).2
  obtain ⟨x, hx⟩ := hD ((sliceLpEquiv (E := V) (p := 2) ENNReal.ofNat_ne_top).symm (T u))
  refine ⟨x, hT ?_⟩
  -- The trajectory operator of the path of slices of `x` is the path of slices of
  -- `(∂s + J ∂t - θ) x`, that is the trajectory operator of `u`.
  have hM : ∀ᵐ _ : ℝ, ∀ᵐ t ∂μ₁, ∀ v : V × V × V,
      firstOrderJetCoeff Jc (-θ • ContinuousLinearMap.id ℝ V) v = v.2.1 + Jc (v.2.2 - Sc t v.1) :=
    ae_of_all _ fun _ ↦ (memLp_top_const S₀).coeFn_toLp.mono fun t ht v ↦ by
      rw [ht]
      simp [S₀, Jc, firstOrderJetCoeff_apply, J.apply_apply]
      module
  have hMb := memLp_top_const (μ := stripMeasure)
    (firstOrderJetCoeff Jc (-θ • ContinuousLinearMap.id ℝ V))
  have h := congrArg (fun f ↦ f x) (sliceLpEquiv_comp_jetOperator_comp_subtypeL
    (M := fun _ ↦ firstOrderJetCoeff Jc (-θ • ContinuousLinearMap.id ℝ V)) (S := fun _ ↦ Sc)
    hMb hM ((memLp_top_const (μ := μ₀) A₀).coeFn_toLp))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Submodule.subtypeL_apply] at h
  rw [WeakDerivStep.familyDomainTrajectoryOperator_toLp_const] at h
  rw [← h]
  simpa using congrArg (sliceLpEquiv (E := V) (p := 2) ENNReal.ofNat_ne_top) hx

/-- The coefficient field of `∂s + J (∂t - S(s, t))`, with `J` read as a bounded operator. -/
private theorem ae_ae_apply_eq_toContinuousLinearMap {S : ℝ → Lp (V →L[ℝ] V) ∞ μ₁}
    {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v =
      v.2.1 + LinearMap.toContinuousLinearMap J.toLinearMap (v.2.2 - S s t v.1) := by
  simpa using hM

/-! ### Strips between nondegenerate chords -/

section Chords

variable {S : ℝ → Lp (V →L[ℝ] V) ∞ μ₁} {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- The `L∞` class of the operators `J (d/dt - S(s))` along a continuous coefficient path with
limits at `±∞`. -/
private theorem memLp_compLpL_comp_boundaryValueOperator (hS : Continuous S)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop)) :
    MemLp (fun s ↦ ((LinearMap.toContinuousLinearMap J.toLinearMap).compLpL 2 μ₁).comp
      (PathSobolev.boundaryValueOperator L₀ L₁ (S s))) ∞ μ₀ :=
  have hc := PathSobolev.lipschitzWith_compLpL_comp_boundaryValueOperator (F₀ := L₀) (F₁ := L₁)
    (LinearMap.toContinuousLinearMap J.toLinearMap)
  (hc.continuous.comp hS).memLp_top_of_tendsto ((hc.continuous.tendsto Sbot).comp hbot)
    ((hc.continuous.tendsto Stop).comp htop) μ₀

/-- At Lagrangian boundary conditions, the realization of `∂s + J (∂t - S(s, t))` on
`W^{1,2}_L(ℝ × [0, 1], V)` has the index of the trajectory operator of the operators
`J (d/dt - S(s))`, for a continuous coefficient path `S` with limits at `±∞`. -/
private theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hS : Continuous S) {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁}
    (hbot : Tendsto S atBot (𝓝 Sbot)) (htop : Tendsto S atTop (𝓝 Stop))
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (PathSobolev.valueL L₀ L₁)
        ((memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot
          htop).toLp _)).index :=
  index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (surjective_sliceH1L hg hL₀ hL₁) hMb (ae_ae_apply_eq_toContinuousLinearMap hM)
    (memLp_compLpL_comp_boundaryValueOperator hS hbot htop).coeFn_toLp

/-- **The strip operator between two nondegenerate chords is Fredholm** on `W^{1,2}`. Let `J` be
compatible with `ω` in the inner product, and let `L₀` and `L₁` be Lagrangian subspaces, not
necessarily transverse. Let `S(s)` be a continuous path of coefficients in
`L∞((0, 1], V →L[ℝ] V)` converging to `J`-symmetric coefficients `S₋` at `-∞` and `S₊` at `∞`
whose boundary value problems `w' - S± w = f`, `w 0 ∈ L₀`, `w 1 ∈ L₁` are uniquely solvable, and
let `M` be an essentially bounded coefficient field on jets which, on almost every slice, is the
coefficient field of `∂s + J (∂t - S(s, t))`. Then the realization of `∂s + J (∂t - S(s, t))` on
`W^{1,2}_L(ℝ × [0, 1], V)` is Fredholm. -/
theorem isFredholm_jetOperator_comp_subtypeL_of_tendsto (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hS : Continuous S)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop))
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).IsFredholm := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  refine (isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (surjective_sliceH1L hg hL₀ hL₁) hMb (ae_ae_apply_eq_toContinuousLinearMap hM)
    hm.coeFn_toLp).2 ?_
  exact PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hS hbot htop hSymmbot hSymmtop hBbot hBtop
    hm.coeFn_toLp

/-- **The index of a strip operator depends only on its end chords.** Under the hypotheses of
`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`, two continuous coefficient
paths `S` and `S'` with the same limits `S₋` at `-∞` and `S₊` at `∞` give realizations of
`∂s + J (∂t - S(s, t))` and `∂s + J (∂t - S'(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` of the same
Fredholm index. -/
theorem index_jetOperator_comp_subtypeL_eq_of_tendsto (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁}
    (hSymmbot : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Sbot t u, J v⟫ = ⟪J u, Sbot t v⟫)
    (hSymmtop : ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪Stop t u, J v⟫ = ⟪J u, Stop t v⟫)
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hS : Continuous S) (hbot : Tendsto S atBot (𝓝 Sbot)) (htop : Tendsto S atTop (𝓝 Stop))
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1))
    {S' : ℝ → Lp (V →L[ℝ] V) ∞ μ₁} {M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hS' : Continuous S') (hbot' : Tendsto S' atBot (𝓝 Sbot))
    (htop' : Tendsto S' atTop (𝓝 Stop)) (hMb' : MemLp M' ∞ stripMeasure)
    (hM' : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M' (s, t) v = v.2.1 + J (v.2.2 - S' s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index =
      ((jetOperator 2 stripMeasure M').comp (H1 L₀ L₁).subtypeL).index := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  have hm' :=
    memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS' hbot' htop'
  rw [index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hS hbot
      htop hMb hM,
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hS' hbot'
      htop' hMb' hM']
  exact PathSobolev.index_familyDomainTrajectoryOperator_valueL_eq
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hSymmbot hSymmtop hBbot hBtop hS hbot htop hS'
    hbot' htop' hm.coeFn_toLp hm'.coeFn_toLp

/-- **A strip along nondegenerate chords has index zero** on `W^{1,2}`. Under the hypotheses of
`TauCeti.StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_tendsto`, if moreover every
coefficient `S(s)` is `J`-symmetric with uniquely solvable boundary value problem, then the
realization of `∂s + J (∂t - S(s, t))` on `W^{1,2}_L(ℝ × [0, 1], V)` has index zero. -/
theorem index_jetOperator_comp_subtypeL_eq_zero_of_forall_isInvertible
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hS : Continuous S)
    (hSymm : ∀ s, ∀ᵐ t ∂μ₁, ∀ u v : V, ⟪S s t u, J v⟫ = ⟪J u, S s t v⟫)
    (hB : ∀ s, (PathSobolev.boundaryValueOperator L₀ L₁ (S s)).IsInvertible)
    {Sbot Stop : Lp (V →L[ℝ] V) ∞ μ₁} (hbot : Tendsto S atBot (𝓝 Sbot))
    (htop : Tendsto S atTop (𝓝 Stop))
    (hBbot : (PathSobolev.boundaryValueOperator L₀ L₁ Sbot).IsInvertible)
    (hBtop : (PathSobolev.boundaryValueOperator L₀ L₁ Stop).IsInvertible)
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ s, ∀ᵐ t ∂μ₁, ∀ v, M (s, t) v = v.2.1 + J (v.2.2 - S s t v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 L₀ L₁).subtypeL).index = 0 := by
  have hm := memLp_compLpL_comp_boundaryValueOperator (L₀ := L₀) (L₁ := L₁) (J := J) hS hbot htop
  rw [index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator_toLp hg hL₀ hL₁ hS hbot
    htop hMb hM]
  exact PathSobolev.index_familyDomainTrajectoryOperator_valueL_eq_zero_of_forall_isInvertible
    (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    J.isInvertible_toContinuousLinearMap
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hS hSymm hB hbot htop hBbot hBtop hm.coeFn_toLp

end Chords

end TauCeti.StripSobolev
