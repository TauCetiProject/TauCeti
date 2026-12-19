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
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
import TauCeti.Analysis.ODE.DysonSeries.SymmetricLoop
import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.Determinant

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
`Ψ_τ(t + d) = Ψ_τ(t) P`, `Ψ_τ(0) = 1` and `det Ψ_τ = 1`. The inverse `Φ_τ = Ψ_τ⁻¹` is then a
frame compatible with the seam, `P Φ_τ(t + d) = Φ_τ(t)`, and `S_τ` is its connection
`S_τ = i Φ_τ⁻¹ Φ_τ'` (`TauCeti.frameConnection`). It is `d`-periodic
(`TauCeti.frameConnection_periodic`), as smooth as the loops (`TauCeti.contDiff_frameConnection`),
symmetric because `Φ_τ` has determinant one and so preserves the area form of `ℂ`
(`TauCeti.isSymmetric_frameConnection`), and its propagator is `Φ_τ⁻¹ Φ_τ(0) = Ψ_τ`
(`TauCeti.comp_dysonSeriesLeft_frameConnection`), with return map `Ψ_τ(d) = P`. At `τ = 0` and
`τ = 1` the normalization does nothing, so `S_τ` has the propagator of `S₀` and of `S₁`, and a loop
is determined by its propagator. The time derivative of `Φ_τ` is the partial derivative of the
jointly smooth map `(τ, t) ↦ Φ_τ(t)`, which makes `S_τ(t)` continuous in `(τ, t)`.

## Main results

* `TauCeti.exists_loops_dysonSeriesLeft_eq_of_forall_isUnit`: two periodic loops of symmetric maps
  with the same return map and nearby propagators are joined by a continuous family of periodic
  loops of symmetric maps with that return map.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

namespace TauCeti


/-! ### Joining loops with the same return map -/

section Interpolation

/-- The propagator `Ψ = dysonSeriesLeft (i S)` of the loop equation `w' = i S(t) w`. -/
private abbrev loopPropagator (S : ℝ → ℂ →L[ℝ] ℂ) : ℝ → ℂ →L[ℝ] ℂ :=
  dysonSeriesLeft fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t

/-- The point `Ψ₀(t) + τ (Ψ₁(t) - Ψ₀(t))` of the segment between the propagators at `p = (τ, t)`. -/
private def segmentPropagator (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  loopPropagator S₀ p.2 + p.1 • (loopPropagator S₁ p.2 - loopPropagator S₀ p.2)

/-- The segment normalized to determinant one, `(det M)^(-1/2) M`. -/
private def normalizedSegment (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  (segmentPropagator S₀ S₁ p).det ^ (-(1 / 2 : ℝ)) • segmentPropagator S₀ S₁ p

/-- The inverse `Φ_τ(t) = Ψ_τ(t)⁻¹` of the normalized segment at `p = (τ, t)`: a frame whose
connection is the interpolating loop. -/
private def segmentFrame (S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ) (p : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  (normalizedSegment S₀ S₁ p).inverse

variable {n : ℕ∞} {S S' S₀ S₁ : ℝ → ℂ →L[ℝ] ℂ} {d : ℝ}

private theorem continuous_I_smul_comp (hS : Continuous S) :
    Continuous fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (I • ContinuousLinearMap.id ℝ ℂ)).continuous.comp hS

/-- A real-linear map of `ℂ` of determinant one is invertible. -/
private theorem isInvertible_of_det_eq_one {A : ℂ →L[ℝ] ℂ} (h : A.det = 1) : A.IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_isUnit.2 (A.isUnit_iff_isUnit_det.2 (h ▸ isUnit_one))

private theorem isInvertible_loopPropagator (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (t : ℝ) : (loopPropagator S t).IsInvertible :=
  isInvertible_of_det_eq_one (det_dysonSeriesLeft_eq_one hS hsym t)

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
  have h₀ := (contDiff_dysonSeriesLeft
    ((contDiff_const (c := I • ContinuousLinearMap.id ℝ ℂ)).clm_comp hS₀)).comp hsnd
  have h₁ := (contDiff_dysonSeriesLeft
    ((contDiff_const (c := I • ContinuousLinearMap.id ℝ ℂ)).clm_comp hS₁)).comp hsnd
  exact h₀.add ((contDiff_fst : ContDiff ℝ (n + 1) fun p : ℝ × ℝ ↦ p.1).smul (h₁.sub h₀))

private theorem continuous_det_segmentPropagator (hS₀ : Continuous S₀) (hS₁ : Continuous S₁) :
    Continuous fun p ↦ (segmentPropagator S₀ S₁ p).det :=
  ContinuousLinearMap.continuous_det.comp (continuous_segmentPropagator hS₀ hS₁)

private theorem isOpen_setOf_det_segmentPropagator_pos (hS₀ : Continuous S₀)
    (hS₁ : Continuous S₁) : IsOpen {p | 0 < (segmentPropagator S₀ S₁ p).det} :=
  isOpen_lt continuous_const (continuous_det_segmentPropagator hS₀ hS₁)

/-- **The segment stays in positive determinant.** If the segment between the propagators is
invertible over one period, its determinant is positive at all times: it is `d`-periodic in `t`,
and along `σ ∈ [0, τ]` it does not vanish and starts at `det Ψ₀ = 1`. -/
private theorem det_segmentPropagator_pos (hd : 0 < d) (hS₀ : Continuous S₀)
    (hS₁ : Continuous S₁) (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, IsUnit (segmentPropagator S₀ S₁ (τ, t)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (segmentPropagator S₀ S₁ (τ, t)).det := by
  have hperdet : Periodic (fun t ↦ (segmentPropagator S₀ S₁ (τ, t)).det) d := fun t ↦ by
    simp only [segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret,
      ContinuousLinearMap.det_mul, det_dysonSeriesLeft_eq_one hS₀ hsym₀, mul_one]
  obtain ⟨t', ht', heq⟩ := hperdet.exists_mem_Ico₀ hd t
  rw [heq]
  have hcont : Continuous fun σ ↦ (segmentPropagator S₀ S₁ (σ, t')).det :=
    (continuous_det_segmentPropagator hS₀ hS₁).comp (continuous_id.prodMk continuous_const)
  by_contra hneg
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc' hτ.1 hcont.continuousOn
    ⟨not_lt.1 hneg, by
      simp only [segmentPropagator_zero, det_dysonSeriesLeft_eq_one hS₀ hsym₀, zero_le_one]⟩
  exact ((ContinuousLinearMap.isUnit_iff_isUnit_det _).1
    (hseg σ ⟨hσ.1, hσ.2.trans hτ.2⟩ t' (Ico_subset_Icc_self ht'))).ne_zero hσ0

private theorem det_normalizedSegment {p : ℝ × ℝ}
    (hp : 0 < (segmentPropagator S₀ S₁ p).det) : (normalizedSegment S₀ S₁ p).det = 1 := by
  rw [normalizedSegment, ContinuousLinearMap.det_smul, Complex.finrank_real_complex,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    inv_mul_cancel₀ hp.ne']

private theorem isInvertible_normalizedSegment {p : ℝ × ℝ}
    (hp : 0 < (segmentPropagator S₀ S₁ p).det) : (normalizedSegment S₀ S₁ p).IsInvertible :=
  isInvertible_of_det_eq_one (det_normalizedSegment hp)

private theorem normalizedSegment_zero (hS₀ : Continuous S₀)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫) (t : ℝ) :
    normalizedSegment S₀ S₁ (0, t) = loopPropagator S₀ t := by
  rw [normalizedSegment, segmentPropagator_zero, det_dysonSeriesLeft_eq_one hS₀ hsym₀,
    Real.one_rpow, one_smul]

private theorem normalizedSegment_one (hS₁ : Continuous S₁)
    (hsym₁ : ∀ t v w, ⟪S₁ t v, w⟫ = ⟪v, S₁ t w⟫) (t : ℝ) :
    normalizedSegment S₀ S₁ (1, t) = loopPropagator S₁ t := by
  rw [normalizedSegment, segmentPropagator_one, det_dysonSeriesLeft_eq_one hS₁ hsym₁,
    Real.one_rpow, one_smul]

private theorem normalizedSegment_time_zero (τ : ℝ) : normalizedSegment S₀ S₁ (τ, 0) = 1 := by
  rw [normalizedSegment, segmentPropagator_time_zero, ContinuousLinearMap.det_one, Real.one_rpow,
    one_smul]

private theorem normalizedSegment_add_of_periodic (hS₀ : Continuous S₀) (hS₁ : Continuous S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d) (τ t : ℝ) :
    normalizedSegment S₀ S₁ (τ, t + d) = normalizedSegment S₀ S₁ (τ, t) * loopPropagator S₀ d := by
  have hdet :
      (segmentPropagator S₀ S₁ (τ, t + d)).det = (segmentPropagator S₀ S₁ (τ, t)).det := by
    rw [segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret, ContinuousLinearMap.det_mul,
      det_dysonSeriesLeft_eq_one hS₀ hsym₀, mul_one]
  rw [normalizedSegment, normalizedSegment, hdet,
    segmentPropagator_add_of_periodic hS₀ hS₁ hper₀ hper₁ hret]
  ext v
  simp only [smul_apply, mul_apply_eq_comp]

private theorem contDiffOn_normalizedSegment (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContDiffOn ℝ (n + 1) (normalizedSegment S₀ S₁) {p | 0 < (segmentPropagator S₀ S₁ p).det} :=
  fun _ hp ↦ (((ContinuousLinearMap.contDiff_det.comp
    (contDiff_segmentPropagator hS₀ hS₁)).contDiffAt.rpow_const_of_ne hp.ne').smul
      (contDiff_segmentPropagator hS₀ hS₁).contDiffAt).contDiffWithinAt

private theorem isInvertible_segmentFrame {p : ℝ × ℝ}
    (hp : 0 < (segmentPropagator S₀ S₁ p).det) : (segmentFrame S₀ S₁ p).IsInvertible :=
  (isInvertible_normalizedSegment hp).inverse

private theorem inverse_segmentFrame {p : ℝ × ℝ} (hp : 0 < (segmentPropagator S₀ S₁ p).det) :
    (segmentFrame S₀ S₁ p).inverse = normalizedSegment S₀ S₁ p :=
  (isInvertible_normalizedSegment hp).inverse_inverse

private theorem det_segmentFrame {p : ℝ × ℝ} (hp : 0 < (segmentPropagator S₀ S₁ p).det) :
    (segmentFrame S₀ S₁ p).det = 1 := by
  have h := congrArg ContinuousLinearMap.det (isInvertible_normalizedSegment hp).self_comp_inverse
  rwa [ContinuousLinearMap.det_comp, ContinuousLinearMap.det_id, det_normalizedSegment hp,
    one_mul] at h

private theorem segmentFrame_time_zero (τ : ℝ) : segmentFrame S₀ S₁ (τ, 0) = 1 := by
  rw [segmentFrame, normalizedSegment_time_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.inverse_id]

/-- The frame is compatible with the seam of the orbit: `Ψ₀(d) Φ_τ(t + d) = Φ_τ(t)`. -/
private theorem comp_segmentFrame_add_of_periodic (hS₀ : Continuous S₀) (hS₁ : Continuous S₁)
    (hper₀ : Periodic S₀ d) (hper₁ : Periodic S₁ d)
    (hsym₀ : ∀ t v w, ⟪S₀ t v, w⟫ = ⟪v, S₀ t w⟫)
    (hret : loopPropagator S₁ d = loopPropagator S₀ d) {τ t : ℝ}
    (hp : 0 < (segmentPropagator S₀ S₁ (τ, t)).det) :
    loopPropagator S₀ d ∘L segmentFrame S₀ S₁ (τ, t + d) = segmentFrame S₀ S₁ (τ, t) := by
  rw [segmentFrame, segmentFrame, normalizedSegment_add_of_periodic hS₀ hS₁ hper₀ hper₁ hsym₀ hret,
    ContinuousLinearMap.mul_def, (isInvertible_normalizedSegment hp).inverse_comp_of_left,
    ← ContinuousLinearMap.comp_assoc, (isInvertible_loopPropagator hS₀ hsym₀ d).self_comp_inverse,
    ContinuousLinearMap.id_comp]

private theorem contDiffOn_segmentFrame (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContDiffOn ℝ (n + 1) (segmentFrame S₀ S₁) {p | 0 < (segmentPropagator S₀ S₁ p).det} :=
  fun p hp ↦ ((isInvertible_normalizedSegment hp).contDiffAt_map_inverse.comp p
    ((contDiffOn_normalizedSegment hS₀ hS₁).contDiffAt
      ((isOpen_setOf_det_segmentPropagator_pos hS₀.continuous hS₁.continuous).mem_nhds hp))
    ).contDiffWithinAt

/-- Where the segment has positive determinant, the time derivative of the frame is its partial
derivative in the direction `(0, 1)`. -/
private theorem hasDerivAt_segmentFrame (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ t : ℝ} (hp : 0 < (segmentPropagator S₀ S₁ (τ, t)).det) :
    HasDerivAt (fun s ↦ segmentFrame S₀ S₁ (τ, s))
      (fderiv ℝ (segmentFrame S₀ S₁) (τ, t) (0, 1)) t := by
  have hdiff : DifferentiableAt ℝ (segmentFrame S₀ S₁) (τ, t) :=
    ((contDiffOn_segmentFrame hS₀ hS₁).contDiffAt
      ((isOpen_setOf_det_segmentPropagator_pos hS₀.continuous hS₁.continuous).mem_nhds hp)
      ).differentiableAt (by simp)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t τ).prodMk (hasDerivAt_id t))

/-- Where the segment has positive determinant, the connection `i Φ_τ⁻¹ Φ_τ'` of the frame is
written through the partial derivative of the jointly smooth map `(τ, t) ↦ Φ_τ(t)`. -/
private theorem frameConnection_segmentFrame (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ t : ℝ} (hp : 0 < (segmentPropagator S₀ S₁ (τ, t)).det) :
    frameConnection (I • ContinuousLinearMap.id ℝ ℂ) (fun s ↦ segmentFrame S₀ S₁ (τ, s)) t =
      (I • ContinuousLinearMap.id ℝ ℂ) ∘L normalizedSegment S₀ S₁ (τ, t) ∘L
        fderiv ℝ (segmentFrame S₀ S₁) (τ, t) (0, 1) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [frameConnection_apply, (hasDerivAt_segmentFrame hS₀ hS₁ hp).deriv,
    inverse_segmentFrame hp, ContinuousLinearMap.coe_comp, Function.comp_apply]

private theorem continuousOn_segmentConnection (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁) :
    ContinuousOn (fun p ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L normalizedSegment S₀ S₁ p ∘L
      fderiv ℝ (segmentFrame S₀ S₁) p (0, 1)) {p | 0 < (segmentPropagator S₀ S₁ p).det} := by
  have hU := isOpen_setOf_det_segmentPropagator_pos (S₀ := S₀) (S₁ := S₁) hS₀.continuous
    hS₁.continuous
  exact continuousOn_const.clm_comp ((contDiffOn_normalizedSegment hS₀ hS₁).continuousOn.clm_comp
    (((contDiffOn_segmentFrame hS₀ hS₁).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const))

private theorem contDiff_segmentFrame_time (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ : ℝ} (hpos : ∀ t, 0 < (segmentPropagator S₀ S₁ (τ, t)).det) :
    ContDiff ℝ (n + 1) fun t ↦ segmentFrame S₀ S₁ (τ, t) :=
  (contDiffOn_segmentFrame hS₀ hS₁).comp_contDiff (contDiff_const.prodMk contDiff_id) hpos

/-- For a parameter at which the segment has positive determinant at all times, the connection of
the frame is as smooth as the loops. -/
private theorem contDiff_frameConnection_segmentFrame (hS₀ : ContDiff ℝ n S₀)
    (hS₁ : ContDiff ℝ n S₁) {τ : ℝ} (hpos : ∀ t, 0 < (segmentPropagator S₀ S₁ (τ, t)).det) :
    ContDiff ℝ n
      (frameConnection (I • ContinuousLinearMap.id ℝ ℂ) fun t ↦ segmentFrame S₀ S₁ (τ, t)) := by
  have hΦ := contDiff_segmentFrame_time hS₀ hS₁ hpos
  have hinv (t : ℝ) := isInvertible_segmentFrame (hpos t)
  induction n with
  | top =>
    exact contDiff_infty.2 fun k ↦
      contDiff_frameConnection (by exact_mod_cast contDiff_infty.1 (hΦ.of_le le_self_add) (k + 1))
        hinv
  | coe k => exact_mod_cast contDiff_frameConnection (m := k) (by exact_mod_cast hΦ) hinv

/-- The propagator of the connection of the frame `Φ_τ` is the normalized segment `Ψ_τ`. -/
private theorem dysonSeriesLeft_frameConnection_segmentFrame (hS₀ : ContDiff ℝ n S₀)
    (hS₁ : ContDiff ℝ n S₁) {τ : ℝ} (hpos : ∀ t, 0 < (segmentPropagator S₀ S₁ (τ, t)).det)
    (t : ℝ) :
    dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
      frameConnection (I • ContinuousLinearMap.id ℝ ℂ) (fun s ↦ segmentFrame S₀ S₁ (τ, s)) s) t =
        normalizedSegment S₀ S₁ (τ, t) := by
  set D := dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
    frameConnection (I • ContinuousLinearMap.id ℝ ℂ) (fun s ↦ segmentFrame S₀ S₁ (τ, s)) s)
  -- `Φ_τ(t) D(t) = Φ_τ(0) = 1`, and `Φ_τ(t)` is the inverse of `Ψ_τ(t)`.
  have h : segmentFrame S₀ S₁ (τ, t) ∘L D t = 1 := by
    simpa only [segmentFrame_time_zero] using comp_dysonSeriesLeft_frameConnection
      ((contDiff_segmentFrame_time hS₀ hS₁ hpos).differentiable (by simp))
      (fun t ↦ isInvertible_segmentFrame (hpos t)) (fun x ↦ by simp [← mul_assoc])
      (contDiff_frameConnection_segmentFrame hS₀ hS₁ hpos).continuous t
  calc D t = normalizedSegment S₀ S₁ (τ, t) ∘L (segmentFrame S₀ S₁ (τ, t) ∘L D t) := by
        rw [← ContinuousLinearMap.comp_assoc, segmentFrame,
          (isInvertible_normalizedSegment (hpos t)).self_comp_inverse, ContinuousLinearMap.id_comp]
    _ = normalizedSegment S₀ S₁ (τ, t) := by
        rw [h, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- The connection of the frame `Φ_τ` is symmetric: `Φ_τ` has determinant one, so it preserves
the area form of `ℂ`. -/
private theorem isSymmetric_frameConnection_segmentFrame (hS₀ : ContDiff ℝ n S₀)
    (hS₁ : ContDiff ℝ n S₁) {τ : ℝ} (hpos : ∀ t, 0 < (segmentPropagator S₀ S₁ (τ, t)).det)
    (t : ℝ) :
    (frameConnection (I • ContinuousLinearMap.id ℝ ℂ) (fun s ↦ segmentFrame S₀ S₁ (τ, s)) t :
      ℂ →ₗ[ℝ] ℂ).IsSymmetric := by
  -- Multiplication by `i` is the quarter turn `J` of `ℂ`, and `⟪J x, y⟫ = ω x y`.
  have hJ (x : ℂ) :
      (I • ContinuousLinearMap.id ℝ ℂ) x = Complex.orientation.rightAngleRotation x := by
    simp [Complex.rightAngleRotation]
  have hω (s : ℝ) (x y : ℂ) : Complex.orientation.areaForm' (segmentFrame S₀ S₁ (τ, s) x)
      (segmentFrame S₀ S₁ (τ, s) y) = ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫ := by
    have h := Complex.orientation.areaForm_apply_apply
      (segmentFrame S₀ S₁ (τ, s) : ℂ →ₗ[ℝ] ℂ) x y
    rw [show LinearMap.det (segmentFrame S₀ S₁ (τ, s) : ℂ →ₗ[ℝ] ℂ) = 1 from
      det_segmentFrame (hpos s), one_mul, ContinuousLinearMap.coe_coe] at h
    rw [Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap', h, hJ,
      Orientation.inner_rightAngleRotation_left]
  refine isSymmetric_frameConnection (fun x y ↦ ?_)
    ((contDiff_segmentFrame_time hS₀ hS₁ hpos).differentiable (by simp) t)
    (isInvertible_segmentFrame (hpos t)) hω
  rw [hJ, hJ, Orientation.inner_rightAngleRotation_left,
    Orientation.inner_rightAngleRotation_right, neg_neg]

/-- A loop whose propagator is that of a symmetric loop `S'` is `S'`: the propagator determines
its generator, since its values are invertible. -/
private theorem eq_of_dysonSeriesLeft_eq (hS : Continuous S) (hS' : Continuous S')
    (hsym' : ∀ t v w, ⟪S' t v, w⟫ = ⟪v, S' t w⟫)
    (h : dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) =
      dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' t)) :
    S = S' := by
  funext t
  have h₁ := hasDerivAt_dysonSeriesLeft (continuous_I_smul_comp hS) t
  have h₂ := hasDerivAt_dysonSeriesLeft (continuous_I_smul_comp hS') t
  rw [h] at h₁
  have hJ := (ContinuousLinearMap.isInvertible_iff_isUnit.1
    (isInvertible_loopPropagator hS' hsym' t)).mul_left_inj.1 (h₁.unique h₂)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa [I_ne_zero] using congr($hJ v)

/-- Where the normalized segment is the propagator of a symmetric loop `S`, the connection of the
frame is `S`. -/
private theorem frameConnection_segmentFrame_eq (hS₀ : ContDiff ℝ n S₀) (hS₁ : ContDiff ℝ n S₁)
    {τ : ℝ} (hpos : ∀ t, 0 < (segmentPropagator S₀ S₁ (τ, t)).det) (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (h : ∀ t, normalizedSegment S₀ S₁ (τ, t) = loopPropagator S t) :
    frameConnection (I • ContinuousLinearMap.id ℝ ℂ) (fun t ↦ segmentFrame S₀ S₁ (τ, t)) = S :=
  eq_of_dysonSeriesLeft_eq (contDiff_frameConnection_segmentFrame hS₀ hS₁ hpos).continuous hS hsym
    (funext fun t ↦ by rw [dysonSeriesLeft_frameConnection_segmentFrame hS₀ hS₁ hpos, h])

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
  have hpos (τ : unitInterval) (t : ℝ) : 0 < (segmentPropagator S₀ S₁ (τ, t)).det :=
    det_segmentPropagator_pos hd hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀ hret hseg
      τ.property t
  refine ⟨fun τ ↦
      frameConnection (I • ContinuousLinearMap.id ℝ ℂ) fun t ↦ segmentFrame S₀ S₁ (τ, t),
    ?_, ?_, ?_, fun τ ↦ ⟨contDiff_frameConnection_segmentFrame hS₀ hS₁ (hpos τ), ?_,
      fun t ↦ isSymmetric_frameConnection_segmentFrame hS₀ hS₁ (hpos τ) t, ?_⟩⟩
  · refine ((continuousOn_segmentConnection hS₀ hS₁).comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ hpos q.1 q.2).congr fun q ↦ ?_
    exact (frameConnection_segmentFrame hS₀ hS₁ (hpos q.1 q.2)).symm
  · exact frameConnection_segmentFrame_eq hS₀ hS₁ (hpos 0) hS₀.continuous hsym₀
      fun t ↦ by rw [Set.Icc.coe_zero, normalizedSegment_zero hS₀.continuous hsym₀]
  · exact frameConnection_segmentFrame_eq hS₀ hS₁ (hpos 1) hS₁.continuous hsym₁
      fun t ↦ by rw [Set.Icc.coe_one, normalizedSegment_one hS₁.continuous hsym₁]
  · exact frameConnection_periodic (P := loopPropagator S₀ d)
      ((contDiff_segmentFrame_time hS₀ hS₁ (hpos τ)).differentiable (by simp))
      (fun t ↦ isInvertible_segmentFrame (hpos τ t)) fun t ↦
        comp_segmentFrame_add_of_periodic hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀ hret
          (hpos τ t)
  · have h := normalizedSegment_add_of_periodic hS₀.continuous hS₁.continuous hper₀ hper₁ hsym₀
      hret τ 0
    rw [zero_add, normalizedSegment_time_zero, one_mul] at h
    dsimp only
    rw [dysonSeriesLeft_frameConnection_segmentFrame hS₀ hS₁ (hpos τ), h]

end Interpolation

end TauCeti
