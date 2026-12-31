/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Along
public import TauCeti.Geometry.Manifold.ExtChartAt.Image
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# The Jacobian of a map between oriented Riemannian manifolds

Let `M` and `N` be oriented manifolds of the same dimension `n` with Riemannian metrics, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as the differential
of a `C¹` map or a weak differential of a Sobolev map. The *Jacobian*
`TauCeti.orientedJacobianAlong oM oN f Df`, written `J_f` below, is at `x` the oriented Jacobian
`Orientation.orientedJacobian` of `Df x`, for the tangent orientations and inner products at `x`
and `f x`: the factor by which `Df x` multiplies the Riemannian volume forms
(`TauCeti.riemannianVolumeForm_comp_eq_orientedJacobianAlong_mul`), and the only such factor
(`TauCeti.eq_orientedJacobianAlong_of_riemannianVolumeForm_comp_eq`). It is signed.

As an identity of differential forms, the pullback of the volume form of `N` along `Df` is
`J_f vol_M` (`TauCeti.pullbackAlong_riemannianVolumeForm_apply`), and `J_f` is determined by it
(`TauCeti.pullbackAlong_riemannianVolumeForm_apply_eq_smul_iff`). For `Df = mfderiv f` this computes
`TauCeti.mpullback` of the volume form (`TauCeti.mpullback_riemannianVolumeForm_apply`).

## Main results

* `TauCeti.orientedJacobianAlong_neg_left`, `TauCeti.orientedJacobianAlong_neg_right`: reversing
  one orientation negates `J_f`.
* `TauCeti.orientedJacobianAlong_smul`: multiplying `Df` by a function `c` multiplies `J_f` by
  `cⁿ`, and `TauCeti.orientedJacobianAlong_eq_zero_of_eq_zero`: in positive dimension, `J_f x = 0`
  where `Df x = 0`.
* `TauCeti.orientedJacobianAlong_comp`: `J_{g ∘ f} = J_g(f) J_f`.
* `TauCeti.abs_orientedJacobianAlong`: `|J_f|` is the unsigned volume factor `LinearMap.normDet` of
  `Df`, and `TauCeti.orientedJacobianAlong_eq_zero_iff`: `J_f x = 0` exactly when `Df x` is not
  bijective.
* `TauCeti.orientedJacobianAlong_mfderiv_pos_iff`, `TauCeti.orientedJacobianAlong_mfderiv_neg_iff`:
  for the differential of `f`, `J_f x` is positive exactly when `f` preserves orientations at `x`,
  and negative exactly when `f` reverses them.
* `TauCeti.orientedJacobianAlong_model`: for a self-map of a Euclidean space, `J_f` is the
  determinant.
* `TauCeti.orientedJacobianAlong_eq_div_mul_of_riemannianVolumeForm_eq`: if at `x` the volume form
  of a new metric on `M` is `ρM` times the old one, and at `f x` that of a new metric on `N` is
  `ρN` times the old one, then `J_f x` is multiplied by `ρN / ρM`.
* `TauCeti.abs_orientedJacobianAlong_le`: Hadamard's inequality `|J_f| ≤ ‖Df‖ⁿ`.
* `TauCeti.orientedJacobianAlong_eq_det_chartTangentHom_mul`: **the chart formula.** In positively
  oriented charts `φ` and `ψ`, `J_f = det (dψ ∘ Df ∘ dφ⁻¹) * w_N(f) / w_M`, where `w_M` and `w_N`
  are the coordinate densities of the Riemannian volumes (`TauCeti.chartVolumeDensity`).
* `ContMDiffAt.continuousAt_orientedJacobianAlong`: `J_f`, for the differential of `f`, is
  continuous at each point where `f` is `C¹`; `ContMDiff.continuous_orientedJacobianAlong` is the
  global form.
* `TauCeti.exists_orientedJacobianAlong_extChartAt_symm_eq`: on the part of a chart that `f` maps
  into a chart, `J_f` is a continuous function times the determinant of the chart expression of
  `Df`, whatever the family `Df`.

## Implementation notes

Neither the frame of a chart nor the two charts need be positively oriented for continuity. In
charts, `J_f` is `det (C ∘ T) * (v_N(f) / v_M)`, where `T` is the chart expression of `Df`, `C`
identifies the two model spaces, and `v_M` and `v_N` are the volume forms evaluated on the
coordinate frames (`TauCeti.chartFrameVolume`). These are `±w_M` and `±w_N` with locally constant
signs, so they are continuous.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2012), Chapter 15 (the
  volume form in oriented charts).
-/

public section

open Bundle Module Riemannian.Tensor Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {f : M → N} {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

section Pointwise

variable [gM : RiemannianBundle fun x : M ↦ TangentSpace I x]
  [gN : RiemannianBundle fun y : N ↦ TangentSpace J y]

/-- The Jacobian of a family `Df x : T_xM →L[ℝ] T_{f x}N` along a map `f` between oriented
Riemannian manifolds of the same dimension `n`: at `x`, the oriented Jacobian of `Df x` for the
tangent orientations and the inner products at `x` and `f x`. -/
noncomputable def orientedJacobianAlong (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (f : M → N)
    (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) : ℝ :=
  letI := oM.fact_finrank_tangentSpace x
  letI := oN.fact_finrank_tangentSpace (f x)
  (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap

/-- Unfolding `TauCeti.orientedJacobianAlong` at a point. -/
theorem orientedJacobianAlong_apply (x : M) :
    orientedJacobianAlong oM oN f Df x =
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap := by rfl

/-- The Jacobian at `x` depends on the family `Df` only through its value at `x`. -/
theorem orientedJacobianAlong_congr {x : M} (h : Df x = Df' x) :
    orientedJacobianAlong oM oN f Df x = orientedJacobianAlong oM oN f Df' x := by
  rw [orientedJacobianAlong_apply, orientedJacobianAlong_apply, h]

/-- The Jacobian is the factor by which `Df` multiplies the Riemannian volume forms. -/
theorem riemannianVolumeForm_comp_eq_orientedJacobianAlong_mul (x : M)
    (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm oN (f x) (Df x ∘ v) =
      orientedJacobianAlong oM oN f Df x * riemannianVolumeForm oM x v := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply, orientedJacobianAlong_apply]
  exact (oM.orientationAt x).volumeForm_comp_eq (oN.orientationAt (f x)) (Df x).toLinearMap v

/-- Uniqueness of the Jacobian as the factor by which `Df` multiplies the Riemannian volume forms:
it suffices to test on one linearly independent `n`-tuple. -/
theorem eq_orientedJacobianAlong_of_riemannianVolumeForm_comp_eq {x : M} {c : ℝ}
    {v : Fin n → TangentSpace I x} (hv : LinearIndependent ℝ v)
    (hc : riemannianVolumeForm oN (f x) (Df x ∘ v) = c * riemannianVolumeForm oM x v) :
    c = orientedJacobianAlong oM oN f Df x := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply] at hc
  exact (oM.orientationAt x).eq_orientedJacobian_of_volumeForm_comp_eq (oN.orientationAt (f x))
    (Df x).toLinearMap hv hc

/-- **Pullback of the volume form.** For every family `Df` of linear maps along `f`, the pullback of
the Riemannian volume form of `N` along `Df` is the Jacobian times the volume form of `M`, at every
point. -/
theorem pullbackAlong_riemannianVolumeForm_apply (x : M) :
    RoughForm.pullbackAlong f Df (riemannianVolumeForm oN) x =
      orientedJacobianAlong oM oN f Df x • riemannianVolumeForm oM x := by
  ext v
  rw [RoughForm.pullbackAlong_apply, smul_apply, smul_eq_mul]
  exact riemannianVolumeForm_comp_eq_orientedJacobianAlong_mul x v

/-- The Jacobian at `x` is the only coefficient of the pullback of the volume form of `N` along `Df`
with respect to the volume form of `M`. -/
theorem pullbackAlong_riemannianVolumeForm_apply_eq_smul_iff {x : M} {c : ℝ} :
    RoughForm.pullbackAlong f Df (riemannianVolumeForm oN) x = c • riemannianVolumeForm oM x ↔
      orientedJacobianAlong oM oN f Df x = c := by
  rw [pullbackAlong_riemannianVolumeForm_apply (oM := oM),
    smul_left_inj (riemannianVolumeForm_apply_ne_zero oM x)]

/-- The pullback of the volume form of `N` along a map `f` is the Jacobian of `mfderiv f` times the
volume form of `M`. -/
theorem mpullback_riemannianVolumeForm_apply (x : M) :
    mpullback I J f (riemannianVolumeForm oN) x =
      orientedJacobianAlong oM oN f (fun x ↦ mfderiv I J f x) x • riemannianVolumeForm oM x := by
  rw [← RoughForm.pullbackAlong_mfderiv, pullbackAlong_riemannianVolumeForm_apply]

/-- Reversing the orientation of the source negates the Jacobian. -/
@[simp]
theorem orientedJacobianAlong_neg_left :
    orientedJacobianAlong (-oM) oN f Df = -orientedJacobianAlong oM oN f Df := by
  funext x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  simp only [orientedJacobianAlong_apply, Pi.neg_apply, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_left]

/-- Reversing the orientation of the target negates the Jacobian. -/
@[simp]
theorem orientedJacobianAlong_neg_right :
    orientedJacobianAlong oM (-oN) f Df = -orientedJacobianAlong oM oN f Df := by
  funext x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  simp only [orientedJacobianAlong_apply, Pi.neg_apply, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_right]

/-- **Homogeneity.** Multiplying the family `Df` by a function `c` multiplies the Jacobian by the
`n`-th power of `c`. -/
@[simp]
theorem orientedJacobianAlong_smul (c : M → ℝ) (x : M) :
    orientedJacobianAlong oM oN f (fun x ↦ c x • Df x) x =
      c x ^ n * orientedJacobianAlong oM oN f Df x := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply, orientedJacobianAlong_apply,
    ContinuousLinearMap.toLinearMap_smul]
  exact (oM.orientationAt x).orientedJacobian_smul (oN.orientationAt (f x)) (c x) (Df x).toLinearMap

/-- Negating the family `Df` multiplies the Jacobian by `(-1) ^ n`. -/
theorem orientedJacobianAlong_neg (x : M) :
    orientedJacobianAlong oM oN f (fun x ↦ -Df x) x =
      (-1) ^ n * orientedJacobianAlong oM oN f Df x := by
  simpa only [neg_one_smul] using orientedJacobianAlong_smul (oM := oM) (oN := oN) (Df := Df)
    (fun _ ↦ -1) x

/-- In positive dimension, the Jacobian vanishes at each point where `Df` does. -/
theorem orientedJacobianAlong_eq_zero_of_eq_zero (hn : 0 < n) {x : M} (h : Df x = 0) :
    orientedJacobianAlong oM oN f Df x = 0 := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply, h]
  exact (oM.orientationAt x).orientedJacobian_zero_of_pos (oN.orientationAt (f x)) hn

/-- The identity has Jacobian `1`, for one orientation on both sides. -/
@[simp]
theorem orientedJacobianAlong_id (x : M) :
    orientedJacobianAlong oM oM id (fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x)) x = 1 := by
  let := oM.fact_finrank_tangentSpace x
  rw [orientedJacobianAlong_apply, ContinuousLinearMap.coe_id]
  exact (oM.orientationAt x).orientedJacobian_id

/-- The absolute value of the Jacobian is the unsigned volume factor `LinearMap.normDet`. -/
theorem abs_orientedJacobianAlong (x : M) :
    |orientedJacobianAlong oM oN f Df x| = (Df x).toLinearMap.normDet := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply]
  exact (oM.orientationAt x).abs_orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap

/-- The Jacobian vanishes at `x` if and only if `Df x` is not bijective. -/
theorem orientedJacobianAlong_eq_zero_iff {x : M} :
    orientedJacobianAlong oM oN f Df x = 0 ↔ ¬Function.Bijective (Df x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply]
  exact (oM.orientationAt x).orientedJacobian_eq_zero_iff (oN.orientationAt (f x))

/-- The Jacobian does not vanish at `x` if and only if `Df x` is bijective. -/
theorem orientedJacobianAlong_ne_zero_iff {x : M} :
    orientedJacobianAlong oM oN f Df x ≠ 0 ↔ Function.Bijective (Df x) := by
  rw [ne_eq, orientedJacobianAlong_eq_zero_iff, not_not]

/-- The Jacobian of `mfderiv f` is positive at `x` if and only if `f` preserves orientations
at `x`. -/
theorem orientedJacobianAlong_mfderiv_pos_iff {x : M} :
    0 < orientedJacobianAlong oM oN f (fun x ↦ mfderiv I J f x) x ↔
      oM.IsOrientationPreservingAt oN f x := by
  rw [orientedJacobianAlong_apply,
    Manifold.Orientation.isOrientationPreservingAt_iff_orientedJacobian_pos]

/-- The Jacobian of `mfderiv f` is negative at `x` if and only if `f` reverses orientations
at `x`. -/
theorem orientedJacobianAlong_mfderiv_neg_iff {x : M} :
    orientedJacobianAlong oM oN f (fun x ↦ mfderiv I J f x) x < 0 ↔
      oM.IsOrientationReversingAt oN f x := by
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right,
    ← orientedJacobianAlong_mfderiv_pos_iff, orientedJacobianAlong_neg_right, Pi.neg_apply,
    neg_pos]

/-- **Hadamard's inequality**: the Jacobian is at most the `n`-th power of the operator norm. -/
theorem abs_orientedJacobianAlong_le (x : M) :
    |orientedJacobianAlong oM oN f Df x| ≤ ‖Df x‖ ^ n := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply]
  exact (oM.orientationAt x).abs_orientedJacobian_toLinearMap_le (oN.orientationAt (f x)) (Df x)

/-- **Multiplicativity.** The Jacobian of the composition `x ↦ Dg (f x) ∘ Df x` along `g ∘ f` is
the product of the Jacobians. -/
theorem orientedJacobianAlong_comp {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    [RiemannianBundle fun z : P ↦ TangentSpace K z] {oP : Manifold.Orientation K P (Fin n)}
    {g : N → P} (Dg : (y : N) → TangentSpace J y →L[ℝ] TangentSpace K (g y)) (x : M) :
    orientedJacobianAlong oM oP (g ∘ f) (fun x ↦ (Dg (f x)).comp (Df x)) x =
      orientedJacobianAlong oN oP g Dg (f x) * orientedJacobianAlong oM oN f Df x := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  let := oP.fact_finrank_tangentSpace (g (f x))
  rw [orientedJacobianAlong_apply, orientedJacobianAlong_apply, orientedJacobianAlong_apply,
    ContinuousLinearMap.toLinearMap_comp]
  exact (oM.orientationAt x).orientedJacobian_comp (oN.orientationAt (f x))
    (oP.orientationAt (g (f x))) (Df x).toLinearMap (Dg (f x)).toLinearMap

end Pointwise

/-- Along a self-map of an oriented Euclidean space `V` the Jacobian is the determinant. -/
@[simp low]
theorem orientedJacobianAlong_model {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (o : _root_.Orientation ℝ V (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ V) {f : V → V}
    (Df : (x : V) → TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) (f x)) (x : V) :
    orientedJacobianAlong (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn)
      (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f Df x =
        ContinuousLinearMap.det (M := V) (Df x) := by
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace x
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace (f x)
  rw [orientedJacobianAlong_apply, Manifold.Orientation.orientationAt_model,
    Manifold.Orientation.orientationAt_model]
  -- The tangent spaces of `V` at `x` and at `f x` are both `V`, with its inner product.
  exact Orientation.orientedJacobian_self (V := TangentSpace 𝓘(ℝ, V) x) o (Df x).toLinearMap

/-- **Change of metrics.** If at `x` the volume form of a second metric `gM'` on `M` is the scalar
`ρM` times that of `gM`, and at `f x` the volume form of a second metric `gN'` on `N` is the scalar
`ρN` times that of `gN`, then at `x` the Jacobian of `Df` for the new metrics is `ρN / ρM` times
the Jacobian for the old ones. -/
theorem orientedJacobianAlong_eq_div_mul_of_riemannianVolumeForm_eq
    (gM gM' : RiemannianBundle fun x : M ↦ TangentSpace I x)
    (gN gN' : RiemannianBundle fun y : N ↦ TangentSpace J y) {x : M} {ρM ρN : ℝ}
    (hM : (letI := gM'; riemannianVolumeForm oM x) = ρM • (letI := gM; riemannianVolumeForm oM x))
    (hN : (letI := gN'; riemannianVolumeForm oN (f x)) =
      ρN • (letI := gN; riemannianVolumeForm oN (f x))) :
    (letI := gM'; letI := gN'; orientedJacobianAlong oM oN f Df x) =
      ρN / ρM * (letI := gM; letI := gN; orientedJacobianAlong oM oN f Df x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  -- Restate `hM` and `hN` for the oriented volume forms of the tangent spaces.
  have hV : (letI := gM'; (oM.orientationAt x).volumeForm) =
      ρM • (letI := gM; (oM.orientationAt x).volumeForm).compLinearMap LinearMap.id := by
    rw [AlternatingMap.compLinearMap_id]
    ext v
    simpa only [smul_apply, riemannianVolumeForm_apply] using congrArg (· v) hM
  have hW : (letI := gN'; (oN.orientationAt (f x)).volumeForm).compLinearMap LinearMap.id =
      ρN • (letI := gN; (oN.orientationAt (f x)).volumeForm) := by
    rw [AlternatingMap.compLinearMap_id]
    ext v
    simpa only [smul_apply, riemannianVolumeForm_apply] using congrArg (· v) hN
  -- Each tangent space carries the inner products of two metrics, so they are passed explicitly;
  -- `id ∘ₗ Df x ∘ₗ id` is `Df x` by definition.
  exact @Orientation.orientedJacobian_comp_eq_div_mul_of_volumeForm_compLinearMap
    (TangentSpace I x) (TangentSpace I x) (TangentSpace J (f x)) (TangentSpace J (f x))
    (letI := gM; inferInstance) (letI := gM; inferInstance)
    (letI := gM'; inferInstance) (letI := gM'; inferInstance)
    (letI := gN; inferInstance) (letI := gN; inferInstance)
    (letI := gN'; inferInstance) (letI := gN'; inferInstance) n _ _ _ _
    (oM.orientationAt x) (oN.orientationAt (f x)) (oM.orientationAt x) (oN.orientationAt (f x))
    LinearMap.id LinearMap.id ρM ρN hV hW (Df x).toLinearMap

section Chart

variable [gM : RiemannianBundle fun x : M ↦ TangentSpace I x]
  [gN : RiemannianBundle fun y : N ↦ TangentSpace J y]

/-- The identification of two model spaces matching their reindexed standard bases. -/
private noncomputable def modelEquiv (σ : Fin (finrank ℝ E) ≃ Fin n)
    (σ' : Fin (finrank ℝ E') ≃ Fin n) : E' ≃L[ℝ] E :=
  (((finBasis ℝ E').reindex σ').equiv ((finBasis ℝ E).reindex σ)
    (Equiv.refl _)).toContinuousLinearEquiv

/-- `modelEquiv σ σ'` matches the reindexed standard bases, also after a linear equivalence `e`. -/
private theorem map_trans_modelEquiv_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] E') (σ : Fin (finrank ℝ E) ≃ Fin n) (σ' : Fin (finrank ℝ E') ≃ Fin n) :
    ((finBasis ℝ E).reindex σ).map (e.trans (modelEquiv σ σ').toLinearEquiv).symm =
      ((finBasis ℝ E').reindex σ').map e.symm := by
  have h : (modelEquiv σ σ').toLinearEquiv.symm = ((finBasis ℝ E).reindex σ).equiv
      ((finBasis ℝ E').reindex σ') (Equiv.refl _) := by
    rw [modelEquiv, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, Basis.equiv_symm,
      Equiv.refl_symm]
  ext i
  rw [Basis.map_apply, Basis.map_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply, h,
    Basis.equiv_apply, Equiv.refl_apply]

/-- **The Jacobian in trivializations**, for arbitrary charts and orientations. -/
private theorem orientedJacobianAlong_eq_det_inCoordinates_mul (σ : Fin (finrank ℝ E) ≃ Fin n)
    (σ' : Fin (finrank ℝ E') ≃ Fin n) {x₀ x : M} {y₀ : N} (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' y₀).source) :
    orientedJacobianAlong oM oN f Df x =
      ((modelEquiv σ σ').toContinuousLinearMap ∘L
        ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
          x₀ x y₀ (f x) (Df x)).det *
        (chartFrameVolume oN σ' y₀ (f x) / chartFrameVolume oM σ x₀ x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  rw [orientedJacobianAlong_apply,
    (oM.orientationAt x).orientedJacobian_eq_det_comp_mul_div_volumeForm (oN.orientationAt (f x))
      ((finBasis ℝ E).reindex σ)
      ((trivializationAt E (TangentSpace I) x₀).linearEquivAt (R := ℝ) x hx')
      (((trivializationAt E' (TangentSpace J) y₀).linearEquivAt (R := ℝ) (f x) hy').trans
        (modelEquiv σ σ').toLinearEquiv),
    volumeForm_map_linearEquivAt_symm_eq_chartFrameVolume, map_trans_modelEquiv_symm _ σ σ',
    volumeForm_map_linearEquivAt_symm_eq_chartFrameVolume]
  -- What remains is the coordinate expression, read through the two linear equivalences.
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.coe_inCoordinates_eq hx' hy', LinearEquiv.coe_trans,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearMap.comp_assoc]

/-- **The chart formula.** Let `M` and `N` be modelled on one space `E` with an orientation `oE`,
let `φ = extChartAt I x₀` and `ψ = extChartAt J y₀` be charts around `x` and `f x`, and let them be
positively oriented there. Then `J_f x` is the determinant of the chart expression
`dψ ∘ Df x ∘ dφ⁻¹` times the ratio of the densities of the Riemannian volumes in `ψ` at `f x` and in
`φ` at `x`. -/
theorem orientedJacobianAlong_eq_det_chartTangentHom_mul {G N : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ E G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [gN : RiemannianBundle fun y : N ↦ TangentSpace J y] {oN : Manifold.Orientation J N (Fin n)}
    {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
    {oE : _root_.Orientation ℝ E (Fin n)} {hn : Fintype.card (Fin n) = finrank ℝ E}
    {x₀ x : M} {y₀ : N} (hx : x ∈ (chartAt H x₀).source) (hy : f x ∈ (chartAt G y₀).source)
    (hφ : oM.IsOrientationPreservingAt (Manifold.Orientation.model (I := 𝓘(ℝ, E)) oE hn)
      (extChartAt I x₀) x)
    (hψ : oN.IsOrientationPreservingAt (Manifold.Orientation.model (I := 𝓘(ℝ, E)) oE hn)
      (extChartAt J y₀) (f x)) :
    orientedJacobianAlong oM oN f Df x =
      (chartTangentHom I J (chartAt H x₀) (chartAt G y₀) f Df (extChartAt I x₀ x)).det *
        (chartVolumeDensity (I := J) y₀ (f x) / chartVolumeDensity (I := I) x₀ x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E (TangentSpace J) y₀).baseSet := by simpa using hy
  let σ : Fin (finrank ℝ E) ≃ Fin n := (finCongr (by simpa using hn)).symm
  rw [orientedJacobianAlong_apply,
    (oM.orientationAt x).orientedJacobian_eq_det_comp_mul_div_abs_volumeForm_of_map_eq
      (oN.orientationAt (f x)) ((finBasis ℝ E).reindex σ) _ _
      ((hφ.map_linearEquivAt_trivializationAt_eq hx').trans
        (hψ.map_linearEquivAt_trivializationAt_eq hy').symm),
    volumeForm_map_linearEquivAt_symm_eq_chartFrameVolume,
    volumeForm_map_linearEquivAt_symm_eq_chartFrameVolume,
    abs_chartFrameVolume oM σ hx, abs_chartFrameVolume oN σ hy,
    chartTangentHom_chartAt_eq_inCoordinates Df hx hy, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_inCoordinates_eq hx' hy']

/-- **Continuity at a point.** For continuous metrics and a map `f` that is `C¹` at `x₀`, possibly
between manifolds with boundary, the Jacobian of `mfderiv f` is continuous at `x₀`. -/
theorem _root_.ContMDiffAt.continuousAt_orientedJacobianAlong
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y] {x₀ : M}
    (hf : ContMDiffAt I J 1 f x₀) :
    ContinuousAt (orientedJacobianAlong oM oN f fun x ↦ mfderiv I J f x) x₀ := by
  let σ : Fin (finrank ℝ E) ≃ Fin n := (finCongr (by simpa using oM.card_eq)).symm
  let σ' : Fin (finrank ℝ E') ≃ Fin n := (finCongr (by simpa using oN.card_eq)).symm
  have hx := mem_chart_source H x₀
  have hy := mem_chart_source H' (f x₀)
  have hT : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hM := (continuousOn_chartFrameVolume oM σ x₀).continuousAt
    ((chartAt H x₀).open_source.mem_nhds hx)
  have hN : ContinuousAt (chartFrameVolume oN σ' (f x₀) ∘ f) x₀ :=
    ContinuousAt.comp ((continuousOn_chartFrameVolume oN σ' (f x₀)).continuousAt
      ((chartAt H' (f x₀)).open_source.mem_nhds hy)) hf.continuousAt
  refine ((ContinuousLinearMap.continuous_det.continuousAt.comp
    ((continuousAt_const (y := (modelEquiv σ σ').toContinuousLinearMap)).clm_comp hT)).mul
      (hN.div hM (chartFrameVolume_ne_zero oM σ hx))).congr ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds hx,
    hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x₀)).open_source.mem_nhds hy)] with x hx hy
  exact (orientedJacobianAlong_eq_det_inCoordinates_mul σ σ' hx hy).symm

/-- **Continuity for `C¹` maps.** For continuous metrics and a `C¹` map `f`, possibly between
manifolds with boundary, the Jacobian of `mfderiv f` is continuous. -/
theorem _root_.ContMDiff.continuous_orientedJacobianAlong
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y] (hf : ContMDiff I J 1 f) :
    Continuous (orientedJacobianAlong oM oN f fun x ↦ mfderiv I J f x) :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt_orientedJacobianAlong

/-- On the part of a chart target at `x₀` that `f` maps into the chart source at `y₀`, the Jacobian
is a continuous function `r` times a determinant of the chart expression of `Df`, for every
family `Df` along `f`. -/
theorem exists_orientedJacobianAlong_extChartAt_symm_eq
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y]
    (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
    (hf : Continuous f) (x₀ : M) (y₀ : N) :
    ∃ (C : E' →L[ℝ] E) (r : E → ℝ), ContinuousOn r (chartPreimageDomain I J x₀ y₀ f) ∧
      ∀ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        EqOn (orientedJacobianAlong oM oN f Df ∘ (extChartAt I x₀).symm)
          (fun y ↦ r y * (C ∘L chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df y).det)
          (chartPreimageDomain I J x₀ y₀ f) := by
  let σ : Fin (finrank ℝ E) ≃ Fin n := (finCongr (by simpa using oM.card_eq)).symm
  let σ' : Fin (finrank ℝ E') ≃ Fin n := (finCongr (by simpa using oN.card_eq)).symm
  have hsrc : MapsTo (extChartAt I x₀).symm (chartPreimageDomain I J x₀ y₀ f)
      (chartAt H x₀).source := fun y hy ↦ by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target (mem_chartPreimageDomain.1 hy).1
  have htgt : MapsTo (f ∘ (extChartAt I x₀).symm) (chartPreimageDomain I J x₀ y₀ f)
      (chartAt H' y₀).source := fun y hy ↦ by
    rw [← extChartAt_source (I := J)]
    exact (mem_chartPreimageDomain.1 hy).2
  have hc : ContinuousOn (extChartAt I x₀).symm (chartPreimageDomain I J x₀ y₀ f) :=
    (continuousOn_extChartAt_symm x₀).mono fun y hy ↦ (mem_chartPreimageDomain.1 hy).1
  refine ⟨(modelEquiv σ σ').toContinuousLinearMap, fun y ↦
    chartFrameVolume oN σ' y₀ (f ((extChartAt I x₀).symm y)) /
      chartFrameVolume oM σ x₀ ((extChartAt I x₀).symm y),
    ((continuousOn_chartFrameVolume oN σ' y₀).comp (hf.comp_continuousOn hc) htgt).div
      ((continuousOn_chartFrameVolume oM σ x₀).comp hc hsrc)
      fun y hy ↦ chartFrameVolume_ne_zero oM σ (hsrc hy), fun Df y hy ↦ ?_⟩
  rw [Function.comp_apply, orientedJacobianAlong_eq_det_inCoordinates_mul σ σ' (hsrc hy) (htgt hy),
    ← chartTangentHom_chartAt_eq_inCoordinates Df (hsrc hy) (htgt hy),
    (extChartAt I x₀).right_inv (mem_chartPreimageDomain.1 hy).1, mul_comm]

end Chart

end TauCeti
