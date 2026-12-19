/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop

/-!
# Joining loops with the same return map

The normal operator of an orbit torus, in a unitary trivialization of its normal line identified
with `ℂ`, is written through a loop `S` of symmetric real-linear maps of `ℂ`, periodic with the
period `d` of the orbit: the propagator `Ψ = dysonSeriesLeft (i S)` of the loop equation
`w' = i S(t) w` has as value `Ψ(d)` the linearized return map of the orbit, and the twisted
determinant signs of the torus are constant along continuous families of such loops whose return
maps stay nondegenerate (`TauCeti.torusTwistSign_eq_of_isPreconnected_of_continuous`).

This file shows that two such loops `S₀` and `S₁` with the same return map `P` are joined by a
continuous family of loops of the same kind, all with return map `P`, as soon as their
propagators `Ψ₀` and `Ψ₁` are close on one period, in the sense that for `0 ≤ t ≤ d` every map of
the segment from `Ψ₀(t)` to `Ψ₁(t)` is invertible
(`TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`). Since the return map is `P` all
along the family, every iterate of it that is nondegenerate for `S₀` stays nondegenerate along
the family, which is what the constancy of the twisted signs needs. For instance, a smooth loop
whose propagator approximates a given path of symplectic matrices with the same endpoint can be
joined in this way to a loop whose propagator is that path.

Some closeness hypothesis is needed: the constant loops `0` and `(2π / d) id` both have return map
`1`, but their propagators, the constant path and a full turn of rotations, are not homotopic
with fixed endpoints among maps of determinant one, so no such family joins them.

**The construction.** Interpolate linearly, `M_τ(t) = Ψ₀(t) + τ (Ψ₁(t) - Ψ₀(t))`, and normalize
the determinant, `Ψ_τ(t) = (det M_τ(t))^(-1/2) M_τ(t)`. The propagators of symmetric loops have
determinant one (`TauCeti.det_dysonSeriesLeft_eq_one`) and satisfy `Ψᵢ(t + d) = Ψᵢ(t) P`, so
`M_τ(t + d) = M_τ(t) P`, the determinant of `M_τ(t)` is `d`-periodic in `t`, and it is positive:
on `[0, d]` it does not vanish along the segment and it is `1` at `τ = 0`. Hence
`Ψ_τ(t + d) = Ψ_τ(t) P`, `Ψ_τ(0) = 1` and `det Ψ_τ = 1`. The generator `G_τ = Ψ_τ' Ψ_τ⁻¹` is then
`d`-periodic and as smooth as the loops, and `S_τ = -i G_τ` is a loop of symmetric maps
(`TauCeti.inner_neg_I_smul_apply_eq_inner_apply_of_det_eq_one`) whose propagator is `Ψ_τ`, with
return map `Ψ_τ(d) = P`. At `τ = 0` and `τ = 1` the normalization does nothing, and `S_τ` is `S₀`
and `S₁`. The time derivative of `Ψ_τ` is the partial derivative of the jointly smooth map
`(τ, t) ↦ Ψ_τ(t)`, which makes `G_τ(t)` continuous in `(τ, t)`.

## Main results

* `TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`: two periodic loops of symmetric maps
  with the same return map and nearby propagators are joined by a continuous family of periodic
  loops of symmetric maps with that return map.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti


/-! ### Joining loops with the same return map -/

section Interpolation

/-- The propagator `Ψ = dysonSeriesLeft (i S)` of the loop equation `w' = i S(t) w`. -/
private abbrev loopPropagator (S : ℝ → ℂ →L[ℝ] ℂ) : ℝ → ℂ →L[ℝ] ℂ :=
  dysonSeriesLeft fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t

/-- The determinant of a real-linear map of `ℂ`. -/
private abbrev detC (A : ℂ →L[ℝ] ℂ) : ℝ := LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)

private theorem detC_mul (A B : ℂ →L[ℝ] ℂ) : detC (A * B) = detC A * detC B :=
  -- The linear map underlying a product of continuous linear maps is their composite.
  LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

private theorem detC_smul (c : ℝ) (A : ℂ →L[ℝ] ℂ) : detC (c • A) = c ^ 2 * detC A := by
  rw [detC, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, Complex.finrank_real_complex]

private theorem detC_one : detC 1 = 1 :=
  -- The linear map underlying the identity is the identity.
  map_one LinearMap.det

private theorem isUnit_of_detC_ne_zero {A : ℂ →L[ℝ] ℂ} (h : detC A ≠ 0) : IsUnit A :=
  ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.2
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))

private theorem detC_ne_zero_of_isUnit {A : ℂ →L[ℝ] ℂ} (h : IsUnit A) : detC A ≠ 0 :=
  (LinearMap.isUnit_det _ (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.1 h)).ne_zero

/-- The point `Ψ₀(t) + τ (Ψ₁(t) - Ψ₀(t))` of the segment between the propagators at `p = (τ, t)`. -/
private def segmentPropagator (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  loopPropagator S₀ p.2 + p.1 • (loopPropagator S₁ p.2 - loopPropagator S₀ p.2)

/-- The segment normalized to determinant one, `(det M)^(-1/2) M`. -/
private def normalizedSegment (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  detC (segmentPropagator S₀ S₁ p) ^ (-(1 / 2 : ℝ)) • segmentPropagator S₀ S₁ p

/-- The generator `Ψ_τ' Ψ_τ⁻¹` of the normalized segment `Ψ_τ`, at `p = (τ, t)`. -/
private def segmentGenerator (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (normalizedSegment S₀ S₁) p (0, 1) * Ring.inverse (normalizedSegment S₀ S₁ p)

variable {n : ℕ∞} {S S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ}

private theorem continuous_I_smul_comp (hS : Continuous S) :
    Continuous fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (I • ContinuousLinearMap.id ℝ ℂ)).continuous.comp hS

private theorem contDiff_loopPropagator (hS : ContDiff ℝ n S) :
    ContDiff ℝ (n + 1) (loopPropagator S) := by
  have hA : ContDiff ℝ n fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (I • ContinuousLinearMap.id ℝ ℂ)).contDiff.comp hS
  induction n with
  | top =>
    have h : ContDiff ℝ ∞ (loopPropagator S) := contDiff_infty.2 fun k ↦
      (contDiff_dysonSeriesLeft (hA.of_le (by exact_mod_cast le_top))).of_le
        (by exact_mod_cast Nat.le_succ k)
    simpa using h
  | coe k => exact_mod_cast contDiff_dysonSeriesLeft (n := k) (by exact_mod_cast hA)

private theorem detC_loopPropagator (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (t : ℝ) : detC (loopPropagator S t) = 1 :=
  det_dysonSeriesLeft_eq_one hS hsym t

private theorem loopPropagator_add_of_periodic (hS : Continuous S) (hper : Periodic S d) (t : ℝ) :
    loopPropagator S (t + d) = loopPropagator S t * loopPropagator S d :=
  dysonSeriesLeft_add_of_periodic (continuous_I_smul_comp hS) (fun t ↦ by simp only [hper t]) t

/-- The segment is carried along a period by the common return map. -/
private theorem segmentPropagator_add_of_periodic (hS₀ : Continuous S₀) (hS₁ : Continuous S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d) (τ t : ℝ) :
    segmentPropagator S₀ S₁ (τ, t + d) = segmentPropagator S₀ S₁ (τ, t) * loopPropagator S₀ d := by
  ext v
  simp [segmentPropagator, loopPropagator_add_of_periodic hS₀ hper₀,
    loopPropagator_add_of_periodic hS₁ hper₁, hret, mul_apply_eq_comp]

private theorem segmentPropagator_zero (t : ℝ) :
    segmentPropagator S₀ S₁ (0, t) = loopPropagator S₀ t := by
  ext v
  simp [segmentPropagator]

private theorem segmentPropagator_one (t : ℝ) :
    segmentPropagator S₀ S₁ (1, t) = loopPropagator S₁ t := by
  simp [segmentPropagator]

private theorem segmentPropagator_time_zero (τ : ℝ) : segmentPropagator S₀ S₁ (τ, 0) = 1 := by
  simp [segmentPropagator, loopPropagator, dysonSeriesLeft_zero]

private theorem continuous_segmentPropagator (hS₀ : Continuous S₀) (hS₁ : Continuous S₁) :
    Continuous (segmentPropagator S₀ S₁) := by
  have hsnd : Continuous fun p : ℝ × ℝ ↦ p.2 := continuous_snd
  have h₀ := (continuous_dysonSeriesLeft (continuous_I_smul_comp hS₀)).comp hsnd
  have h₁ := (continuous_dysonSeriesLeft (continuous_I_smul_comp hS₁)).comp hsnd
  exact h₀.add ((continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1).smul (h₁.sub h₀))

private theorem contDiff_segmentPropagator (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContDiff ℝ (n + 1) (segmentPropagator S₀ S₁) := by
  have hsnd : ContDiff ℝ (n + 1) fun p : ℝ × ℝ ↦ p.2 := contDiff_snd
  have h₀ := (contDiff_loopPropagator hS₀).comp hsnd
  have h₁ := (contDiff_loopPropagator hS₁).comp hsnd
  exact h₀.add ((contDiff_fst : ContDiff ℝ (n + 1) fun p : ℝ × ℝ ↦ p.1).smul (h₁.sub h₀))

private theorem continuous_detC_segmentPropagator (hS₀ : Continuous S₀) (hS₁ : Continuous S₁) :
    Continuous fun p ↦ detC (segmentPropagator S₀ S₁ p) :=
  (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
    (continuous_segmentPropagator hS₀ hS₁)

private theorem isOpen_setOf_detC_segmentPropagator_pos (hS₀ : Continuous S₀)
    (hS₁ : Continuous S₁) : IsOpen {p | 0 < detC (segmentPropagator S₀ S₁ p)} :=
  isOpen_lt continuous_const (continuous_detC_segmentPropagator hS₀ hS₁)

/-- **The segment stays in positive determinant.** If the segment between the propagators is
invertible over one period, its determinant is positive at all times: it is `d`-periodic in `t`,
and along `σ ∈ [0, τ]` it does not vanish and starts at `det Ψ₀ = 1`. -/
private theorem detC_segmentPropagator_pos (hd : 0 < d) (hS₀ : Continuous S₀)
    (hS₁ : Continuous S₁) (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, IsUnit (segmentPropagator S₀ S₁ (τ, t)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < detC (segmentPropagator S₀ S₁ (τ, t)) := by
  have hperdet : Periodic (fun t ↦ detC (segmentPropagator S₀ S₁ (τ, t))) d := fun t ↦ by
    simp only [segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret, detC_mul,
      detC_loopPropagator hS₀ hsym₀, mul_one]
  obtain ⟨t', ht', heq⟩ := hperdet.exists_mem_Ico₀ hd t
  rw [heq]
  have hcont : Continuous fun σ ↦ detC (segmentPropagator S₀ S₁ (σ, t')) :=
    (continuous_detC_segmentPropagator hS₀ hS₁).comp (continuous_id.prodMk continuous_const)
  by_contra hneg
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc' hτ.1 hcont.continuousOn
    ⟨not_lt.1 hneg, by
      simp only [segmentPropagator_zero, detC_loopPropagator hS₀ hsym₀, zero_le_one]⟩
  exact detC_ne_zero_of_isUnit (hseg σ ⟨hσ.1, hσ.2.trans hτ.2⟩ t' (Ico_subset_Icc_self ht')) hσ0

private theorem detC_normalizedSegment {p : ℝ × ℝ}
    (hp : 0 < detC (segmentPropagator S₀ S₁ p)) : detC (normalizedSegment S₀ S₁ p) = 1 := by
  rw [normalizedSegment, detC_smul, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']

private theorem isUnit_normalizedSegment {p : ℝ × ℝ}
    (hp : 0 < detC (segmentPropagator S₀ S₁ p)) : IsUnit (normalizedSegment S₀ S₁ p) :=
  isUnit_of_detC_ne_zero (by rw [detC_normalizedSegment hp]; exact one_ne_zero)

private theorem normalizedSegment_zero (hS₀ : Continuous S₀)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫) (t : ℝ) :
    normalizedSegment S₀ S₁ (0, t) = loopPropagator S₀ t := by
  rw [normalizedSegment, segmentPropagator_zero, detC_loopPropagator hS₀ hsym₀,
    Real.one_rpow, one_smul]

private theorem normalizedSegment_one (hS₁ : Continuous S₁)
    (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫) (t : ℝ) :
    normalizedSegment S₀ S₁ (1, t) = loopPropagator S₁ t := by
  rw [normalizedSegment, segmentPropagator_one, detC_loopPropagator hS₁ hsym₁,
    Real.one_rpow, one_smul]

private theorem normalizedSegment_time_zero (τ : ℝ) : normalizedSegment S₀ S₁ (τ, 0) = 1 := by
  rw [normalizedSegment, segmentPropagator_time_zero, detC_one, Real.one_rpow, one_smul]

private theorem normalizedSegment_add_of_periodic (hS₀ : Continuous S₀) (hS₁ : Continuous S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d) (τ t : ℝ) :
    normalizedSegment S₀ S₁ (τ, t + d) = normalizedSegment S₀ S₁ (τ, t) * loopPropagator S₀ d := by
  have hdet :
      detC (segmentPropagator S₀ S₁ (τ, t + d)) = detC (segmentPropagator S₀ S₁ (τ, t)) := by
    rw [segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret, detC_mul,
      detC_loopPropagator hS₀ hsym₀, mul_one]
  rw [normalizedSegment, normalizedSegment, hdet,
    segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret]
  ext v
  simp only [smul_apply, mul_apply_eq_comp]

private theorem contDiffOn_normalizedSegment (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContDiffOn ℝ (n + 1) (normalizedSegment S₀ S₁) {p | 0 < detC (segmentPropagator S₀ S₁ p)} :=
  fun _ hp ↦ (((ContinuousLinearMap.contDiff_det.comp
    (contDiff_segmentPropagator hS₀ hS₁)).contDiffAt.rpow_const_of_ne hp.ne').smul
      (contDiff_segmentPropagator hS₀ hS₁).contDiffAt).contDiffWithinAt

/-- Where the segment has positive determinant, the time derivative of the normalized segment is
its partial derivative in the direction `(0, 1)`. -/
private theorem hasDerivAt_normalizedSegment (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ t : ℝ} (hp : 0 < detC (segmentPropagator S₀ S₁ (τ, t))) :
    HasDerivAt (fun s ↦ normalizedSegment S₀ S₁ (τ, s))
      (fderiv ℝ (normalizedSegment S₀ S₁) (τ, t) (0, 1)) t := by
  have hdiff : DifferentiableAt ℝ (normalizedSegment S₀ S₁) (τ, t) :=
    ((contDiffOn_normalizedSegment hS₀ hS₁).contDiffAt
      ((isOpen_setOf_detC_segmentPropagator_pos hS₀.continuous hS₁.continuous).mem_nhds hp)
      ).differentiableAt (by simp)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t τ).prodMk (hasDerivAt_id t))

/-- The normalized segment solves the linear equation of its generator. -/
private theorem hasDerivAt_normalizedSegment_eq_segmentGenerator_mul (hS₀ : ContDiff ℝ n S₀)
    (hS₁ : ContDiff ℝ n S₁) {τ t : ℝ} (hp : 0 < detC (segmentPropagator S₀ S₁ (τ, t))) :
    HasDerivAt (fun s ↦ normalizedSegment S₀ S₁ (τ, s))
      (segmentGenerator S₀ S₁ (τ, t) * normalizedSegment S₀ S₁ (τ, t)) t := by
  rw [segmentGenerator, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_normalizedSegment hp),
    mul_one]
  exact hasDerivAt_normalizedSegment hS₀ hS₁ hp

private theorem continuousOn_segmentGenerator (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContinuousOn (segmentGenerator S₀ S₁) {p | 0 < detC (segmentPropagator S₀ S₁ p)} := by
  have hU := isOpen_setOf_detC_segmentPropagator_pos (S₀ := S₀) (S₁ := S₁) hS₀.continuous
    hS₁.continuous
  have h := contDiffOn_normalizedSegment hS₀ hS₁
  refine ((h.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mul ?_
  intro p hp
  have hu := NormedRing.inverse_continuousAt (isUnit_normalizedSegment hp).unit
  rw [IsUnit.unit_spec] at hu
  exact hu.comp_continuousWithinAt (h.continuousOn p hp)

/-- For a parameter at which the segment has positive determinant at all times, the generator of
the normalized segment is as smooth as the loops. -/
private theorem contDiff_segmentGenerator (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ : ℝ} (hpos : ∀ t, 0 < detC (segmentPropagator S₀ S₁ (τ, t))) :
    ContDiff ℝ n fun t ↦ segmentGenerator S₀ S₁ (τ, t) := by
  have hΨ : ContDiff ℝ (n + 1) fun t ↦ normalizedSegment S₀ S₁ (τ, t) :=
    (contDiffOn_normalizedSegment hS₀ hS₁).comp_contDiff (contDiff_const.prodMk contDiff_id) hpos
  have hinv : ContDiff ℝ n fun t ↦ Ring.inverse (normalizedSegment S₀ S₁ (τ, t)) :=
    contDiff_iff_contDiffAt.2 fun t ↦ by
      have hu := contDiffAt_ringInverse ℝ (n := n) (isUnit_normalizedSegment (hpos t)).unit
      rw [IsUnit.unit_spec] at hu
      exact hu.comp t (hΨ.of_le le_self_add).contDiffAt
  have hG : (fun t ↦ segmentGenerator S₀ S₁ (τ, t)) = fun t ↦
      deriv (fun s ↦ normalizedSegment S₀ S₁ (τ, s)) t *
        Ring.inverse (normalizedSegment S₀ S₁ (τ, t)) :=
    funext fun t ↦ by rw [segmentGenerator, (hasDerivAt_normalizedSegment hS₀ hS₁ (hpos t)).deriv]
  rw [hG]
  exact (contDiff_succ_iff_deriv.1 hΨ).2.2.mul hinv

/-- The generator of the normalized segment is `d`-periodic in time: the normalized segment is
carried along a period by right multiplication by the return map. -/
private theorem segmentGenerator_add_of_periodic (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d) {τ : ℝ}
    (hpos : ∀ t, 0 < detC (segmentPropagator S₀ S₁ (τ, t))) (t : ℝ) :
    segmentGenerator S₀ S₁ (τ, t + d) = segmentGenerator S₀ S₁ (τ, t) := by
  have hadd := normalizedSegment_add_of_periodic hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀
    hret τ
  -- The time derivatives at `t + d` and at `t` differ by right multiplication by `P`.
  have h₁ := (hasDerivAt_normalizedSegment hS₀ hS₁ (hpos (t + d))).comp_add_const t d
  have h₂ := (hasDerivAt_normalizedSegment hS₀ hS₁ (hpos t)).mul_const (loopPropagator S₀ d)
  simp only [hadd] at h₁
  rw [segmentGenerator, segmentGenerator, h₁.unique h₂, hadd]
  obtain ⟨u, hu⟩ := isUnit_normalizedSegment (hpos t)
  obtain ⟨v, hv⟩ := isUnit_of_detC_ne_zero
    ((detC_loopPropagator hS₀.continuous hsym₀ d).symm ▸ one_ne_zero)
  rw [← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]

private theorem dysonSeriesLeft_I_smul_comp_neg_I_smul (G : ℝ → ℂ →L[ℝ] ℂ) :
    dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L (-I • G t)) =
      dysonSeriesLeft G := by
  congr 1
  funext t
  ext v
  simp [smul_smul]

/-- The propagator of the generator of the normalized segment is the normalized segment. -/
private theorem dysonSeriesLeft_segmentGenerator (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ : ℝ} (hpos : ∀ t, 0 < detC (segmentPropagator S₀ S₁ (τ, t))) (t : ℝ) :
    dysonSeriesLeft (fun s ↦ segmentGenerator S₀ S₁ (τ, s)) t = normalizedSegment S₀ S₁ (τ, t) := by
  have h := eq_dysonSeriesLeft_mul (contDiff_segmentGenerator hS₀ hS₁ hpos).continuous
    (fun s ↦ hasDerivAt_normalizedSegment_eq_segmentGenerator_mul hS₀ hS₁ (hpos s)) t
  rw [h, normalizedSegment_time_zero, mul_one]

/-- Where the normalized segment is the propagator of a symmetric loop `S`, its generator is
`i S`. -/
private theorem segmentGenerator_eq_of_normalizedSegment_eq (hS₀ : ContDiff ℝ n S₀)
    (hS₁ : ContDiff ℝ n S₁) {τ : ℝ} (hpos : ∀ t, 0 < detC (segmentPropagator S₀ S₁ (τ, t)))
    (hS : Continuous S) (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (h : ∀ t, normalizedSegment S₀ S₁ (τ, t) = loopPropagator S t) (t : ℝ) :
    segmentGenerator S₀ S₁ (τ, t) = (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t := by
  have hfun : (fun s ↦ normalizedSegment S₀ S₁ (τ, s)) = loopPropagator S := funext h
  have hd := hasDerivAt_normalizedSegment hS₀ hS₁ (hpos t)
  rw [hfun] at hd
  rw [segmentGenerator, hd.unique (hasDerivAt_dysonSeriesLeft (continuous_I_smul_comp hS) t), h,
    mul_assoc, Ring.mul_inverse_cancel _ (isUnit_of_detC_ne_zero
      ((detC_loopPropagator hS hsym t).symm ▸ one_ne_zero)), mul_one]

/-- For the period `0` every family of loops is periodic and has return map `1`, so the linear
interpolation `S₀ + τ (S₁ - S₀)` joins `S₀` and `S₁`. -/
private theorem exists_loops_of_period_zero (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫) (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫) :
    ∃ S : unitInterval → ℝ → ℂ →L[ℝ] ℂ, Continuous (Function.uncurry S) ∧ S 0 = S₀ ∧
      S 1 = S₁ ∧ ∀ τ, ContDiff ℝ n (S τ) ∧ Periodic (S τ) 0 ∧
        (∀ t v w, ⟪S τ t v, w⟫ = ⟪v, S τ t w⟫) ∧
        dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S τ t) 0 =
          dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) 0 := by
  refine ⟨fun τ t ↦ S₀ t + (τ : ℝ) • (S₁ t - S₀ t), ?_, ?_, ?_, fun τ ↦ ⟨?_, fun t ↦ ?_,
    fun t v w ↦ ?_, by simp only [dysonSeriesLeft_zero]⟩⟩
  · have hsnd : Continuous fun q : unitInterval × ℝ ↦ q.2 := continuous_snd
    exact (hS₀.continuous.comp hsnd).add ((continuous_subtypeVal.comp continuous_fst).smul
      ((hS₁.continuous.comp hsnd).sub (hS₀.continuous.comp hsnd)))
  · funext t
    ext v
    simp
  · funext t
    ext v
    simp
  · exact hS₀.add ((hS₁.sub hS₀).const_smul (τ : ℝ))
  · simp only [add_zero]
  · simp only [add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hsym₀, hsym₁,
      conj_trivial]

/-- **Joining loops with the same return map.** Let `S₀` and `S₁` be `Cⁿ` loops of symmetric
real-linear maps of `ℂ`, periodic with period `d ≥ 0`, whose propagators
`Ψᵢ = dysonSeriesLeft (i Sᵢ)` have the same return map `Ψ₀(d) = Ψ₁(d)`, and suppose that for
`0 ≤ t ≤ d` the segment from `Ψ₀(t)` to `Ψ₁(t)` consists of invertible maps, as happens when
`Ψ₁` is close to `Ψ₀` on `[0, d]`. Then there is a family `S τ`, `τ ∈ [0, 1]`, continuous in
`(τ, t)`, from `S 0 = S₀` to `S 1 = S₁`, of `Cⁿ` loops of symmetric maps, periodic with period
`d`, all with the return map `Ψ₀(d)`. -/
theorem exists_loops_dysonSeriesLeft_eq_of_forall_isUnit {n : ℕ∞} {S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ}
    {d : ℝ} (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) (hd : 0 ≤ d)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫) (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫)
    (hret : dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ t) d =
      dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) d)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, IsUnit
      (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ s) t +
        τ • (dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₁ s) t -
          dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ s) t))) :
    ∃ S : unitInterval → ℝ → ℂ →L[ℝ] ℂ, Continuous (Function.uncurry S) ∧ S 0 = S₀ ∧
      S 1 = S₁ ∧ ∀ τ, ContDiff ℝ n (S τ) ∧ Periodic (S τ) d ∧
        (∀ t v w, ⟪S τ t v, w⟫ = ⟪v, S τ t w⟫) ∧
        dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S τ t) d =
          dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S₀ t) d := by
  rcases hd.eq_or_lt with rfl | hd
  · exact exists_loops_of_period_zero hS₀ hS₁ hsym₀ hsym₁
  have hpos (τ : unitInterval) (t : ℝ) : 0 < detC (segmentPropagator S₀ S₁ (τ, t)) :=
    detC_segmentPropagator_pos hd hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀ hret hseg
      τ.property t
  refine ⟨fun τ t ↦ -I • segmentGenerator S₀ S₁ (τ, t), ?_, ?_, ?_, fun τ ↦ ⟨?_, fun t ↦ ?_,
    fun t v w ↦ ?_, ?_⟩⟩
  · exact ((continuousOn_segmentGenerator hS₀ hS₁).comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ hpos q.1 q.2).const_smul (-I)
  · funext t
    dsimp only
    rw [Set.Icc.coe_zero, segmentGenerator_eq_of_normalizedSegment_eq hS₀ hS₁
      (fun t ↦ by simpa using hpos 0 t)
      hS₀.continuous hsym₀ (normalizedSegment_zero hS₀.continuous hsym₀)]
    ext v
    simp [smul_smul]
  · funext t
    dsimp only
    rw [Set.Icc.coe_one, segmentGenerator_eq_of_normalizedSegment_eq hS₀ hS₁
      (fun t ↦ by simpa using hpos 1 t)
      hS₁.continuous hsym₁ (normalizedSegment_one hS₁.continuous hsym₁)]
    ext v
    simp [smul_smul]
  · exact (contDiff_segmentGenerator hS₀ hS₁ (hpos τ)).const_smul (-I)
  · simp only [segmentGenerator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hsym₀ hret (hpos τ) t]
  · simpa only [segmentGenerator, smul_apply] using
      inner_neg_I_smul_apply_eq_inner_apply_of_det_eq_one
        (hasDerivAt_normalizedSegment hS₀ hS₁ (hpos τ t))
        (.of_forall fun s ↦ detC_normalizedSegment (hpos τ s))
        (isUnit_normalizedSegment (hpos τ t)) v w
  · have h := normalizedSegment_add_of_periodic hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀
      hret τ 0
    rw [zero_add, normalizedSegment_time_zero, one_mul] at h
    rw [dysonSeriesLeft_I_smul_comp_neg_I_smul, dysonSeriesLeft_segmentGenerator hS₀ hS₁ (hpos τ),
      h]

end Interpolation

end TauCeti
