/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# The Jacobian of a Sobolev map between oriented Riemannian manifolds

Let `M` and `N` be oriented manifolds of one dimension `n` with Riemannian metrics, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as a weak
differential of a Sobolev map. The *Jacobian* `TauCeti.mfderivJacobian oM oN f Df`, written `J_f`
below, is at `x` the oriented Jacobian `Orientation.orientedJacobian` of `Df x`, for the tangent
orientations and inner products at `x` and `f x`: the factor by which `Df x` multiplies the
Riemannian volume forms (`TauCeti.riemannianVolumeForm_comp_eq_mfderivJacobian_mul`). It is signed.

## Main results

* `TauCeti.mfderivJacobian_neg_left`, `TauCeti.mfderivJacobian_neg_right`: reversing one
  orientation negates `J_f`.
* `TauCeti.mfderivJacobian_comp`: `J_{g ∘ f} = J_g(f) J_f`, and
  `TauCeti.HasWeakMFDerivMap.mfderivJacobian_comp_ae_eq` for a `C¹` map `g` and arbitrary weak
  differentials of `f` and `g ∘ f`.
* `TauCeti.mfderivJacobian_model`: for a self-map of a Euclidean space, `J_f` is the determinant.
* `TauCeti.mfderivJacobian_eq_div_mul_of_riemannianVolumeForm_eq`: if the volume forms of new
  metrics are `ρ_M` and `ρ_N` times the old ones, `J_f` is multiplied by `ρ_N(f) / ρ_M`.
* `TauCeti.HasWeakMFDerivMap.mfderivJacobian_ae_eq`: `J_f` does not depend on the choice of the
  weak differential, almost everywhere. `ContMDiff.continuous_mfderivJacobian`: it is continuous
  for the differential of a `C¹` map.
* `TauCeti.mfderivJacobian_eq_det_chartTangentHom_mul`: **the chart formula.** In positively
  oriented charts `φ` and `ψ`, `J_f = det (dψ ∘ Df ∘ dφ⁻¹) * w_N(f) / w_M`, where `w_M` and `w_N`
  are the coordinate densities of the Riemannian volumes (`TauCeti.chartVolumeDensity`).
* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivJacobian`: measurability, in
  particular for a weak differential.
* `TauCeti.abs_mfderivJacobian_le`: Hadamard's inequality `|J_f| ≤ ‖Df‖ⁿ`.
* `TauCeti.IsSobolevMap.memLpLocM_mfderivJacobian`: for `f` in `W^{1,p}_loc(M, N)`, `J_f` is locally
  `L^q` whenever `q n ≤ p`, and `TauCeti.IsSobolevMap.integrableOn_mfderivJacobian`: it is
  integrable on compact sets for the Riemannian volume if `n ≤ p`.

## Implementation notes

Neither the frame of a chart nor the two charts need be positively oriented for measurability and
continuity. In charts, `J_f` is `det (C ∘ T) * (v_N(f) / v_M)`, where `T` is the chart expression of
`Df`, `C` identifies the two model spaces, and `v_M` and `v_N` are the volume forms evaluated on the
coordinate frames. These are `±w_M` and `±w_N` with locally constant signs, so they are continuous.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2012), Chapter 15 (the
  volume form in oriented charts).
-/

public section

open Bundle Filter MeasureTheory Module Riemannian.Tensor Set TopologicalSpace
open scoped ENNReal Manifold Topology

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

variable [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [RiemannianBundle fun y : N ↦ TangentSpace J y]

/-- The Jacobian of a family `Df x : T_xM →L[ℝ] T_{f x}N` along a map `f` between oriented
Riemannian manifolds of one dimension: at `x`, the oriented Jacobian of `Df x` for the tangent
orientations and the inner products at `x` and `f x`. -/
noncomputable def mfderivJacobian (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (f : M → N)
    (Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)) (x : M) : ℝ :=
  letI := oM.fact_finrank_tangentSpace x
  letI := oN.fact_finrank_tangentSpace (f x)
  (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap

/-- Unfolding `TauCeti.mfderivJacobian` at a point. -/
theorem mfderivJacobian_apply (x : M) :
    mfderivJacobian oM oN f Df x =
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap := by rfl

/-- The Jacobian is the factor by which `Df` multiplies the Riemannian volume forms. -/
theorem riemannianVolumeForm_comp_eq_mfderivJacobian_mul (x : M) (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm oN (f x) (Df x ∘ v) =
      mfderivJacobian oM oN f Df x * riemannianVolumeForm oM x v := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply, mfderivJacobian_apply]
  exact (oM.orientationAt x).volumeForm_comp_eq (oN.orientationAt (f x)) (Df x).toLinearMap v

/-- Reversing the orientation of the source negates the Jacobian. -/
@[simp]
theorem mfderivJacobian_neg_left :
    mfderivJacobian (-oM) oN f Df = -mfderivJacobian oM oN f Df := by
  funext x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  simp only [mfderivJacobian_apply, Pi.neg_apply, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_left]

/-- Reversing the orientation of the target negates the Jacobian. -/
@[simp]
theorem mfderivJacobian_neg_right :
    mfderivJacobian oM (-oN) f Df = -mfderivJacobian oM oN f Df := by
  funext x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  simp only [mfderivJacobian_apply, Pi.neg_apply, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_right]

/-- The identity has Jacobian `1`, for one orientation on both sides. -/
@[simp]
theorem mfderivJacobian_id (x : M) :
    mfderivJacobian oM oM id (fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x)) x = 1 := by
  let := oM.fact_finrank_tangentSpace x
  exact (oM.orientationAt x).orientedJacobian_id

/-- **Hadamard's inequality**: the Jacobian is at most the `n`-th power of the operator norm. -/
theorem abs_mfderivJacobian_le (x : M) : |mfderivJacobian oM oN f Df x| ≤ ‖Df x‖ ^ n := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact (oM.orientationAt x).abs_orientedJacobian_toLinearMap_le (oN.orientationAt (f x)) (Df x)

/-- **Multiplicativity.** The Jacobian of the composition `x ↦ Dg (f x) ∘ Df x` along `g ∘ f` is
the product of the Jacobians. -/
theorem mfderivJacobian_comp {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    [RiemannianBundle fun z : P ↦ TangentSpace K z] {oP : Manifold.Orientation K P (Fin n)}
    {g : N → P} (Dg : (y : N) → TangentSpace J y →L[ℝ] TangentSpace K (g y)) (x : M) :
    mfderivJacobian oM oP (g ∘ f) (fun x ↦ (Dg (f x)).comp (Df x)) x =
      mfderivJacobian oN oP g Dg (f x) * mfderivJacobian oM oN f Df x := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  let := oP.fact_finrank_tangentSpace (g (f x))
  exact (oM.orientationAt x).orientedJacobian_comp (oN.orientationAt (f x))
    (oP.orientationAt (g (f x))) (Df x).toLinearMap (Dg (f x)).toLinearMap

end Pointwise

/-- Along a self-map of an oriented Euclidean space `V` the Jacobian is the determinant. -/
theorem mfderivJacobian_model {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (o : _root_.Orientation ℝ V (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ V) {f : V → V}
    (Df : (x : V) → TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) (f x)) (x : V) :
    mfderivJacobian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn)
      (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) f Df x =
        ContinuousLinearMap.det (M := V) (Df x) := by
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace x
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace (f x)
  rw [mfderivJacobian_apply, Manifold.Orientation.orientationAt_model,
    Manifold.Orientation.orientationAt_model]
  -- The tangent spaces of `V` at `x` and at `f x` are both `V`, with its inner product.
  exact Orientation.orientedJacobian_self (V := TangentSpace 𝓘(ℝ, V) x) o (Df x).toLinearMap

/-- **Change of metrics.** If the volume form of a second metric `gM'` on `M` is `ρM` times that of
`gM`, and likewise `ρN` for metrics `gN'` and `gN` on `N`, then the Jacobian of `Df` for the new
metrics is `ρN (f x) / ρM x` times the Jacobian for the old ones. -/
theorem mfderivJacobian_eq_div_mul_of_riemannianVolumeForm_eq
    (gM gM' : RiemannianBundle fun x : M ↦ TangentSpace I x)
    (gN gN' : RiemannianBundle fun y : N ↦ TangentSpace J y) {x : M} {ρM ρN : ℝ}
    (hM : (letI := gM'; riemannianVolumeForm oM x) = ρM • (letI := gM; riemannianVolumeForm oM x))
    (hN : (letI := gN'; riemannianVolumeForm oN (f x)) =
      ρN • (letI := gN; riemannianVolumeForm oN (f x))) :
    (letI := gM'; letI := gN'; mfderivJacobian oM oN f Df x) =
      ρN / ρM * (letI := gM; letI := gN; mfderivJacobian oM oN f Df x) := by
  -- Evaluate the volume forms on a family on which the new volume form of `M` does not vanish.
  obtain ⟨v, hv⟩ : ∃ v, (letI := gM'; riemannianVolumeForm oM x) v ≠ 0 := by
    by_contra! h
    exact (letI := gM'; riemannianVolumeForm_apply_ne_zero oM x)
      (ContinuousAlternatingMap.ext h)
  have h' := letI := gM'; letI := gN'
    riemannianVolumeForm_comp_eq_mfderivJacobian_mul (oM := oM) (oN := oN) (Df := Df) x v
  have h := letI := gM; letI := gN
    riemannianVolumeForm_comp_eq_mfderivJacobian_mul (oM := oM) (oN := oN) (Df := Df) x v
  rw [hM] at h' hv
  rw [hN, smul_apply, h, smul_apply, smul_eq_mul, smul_eq_mul] at h'
  rw [smul_apply, smul_eq_mul] at hv
  have hρ := left_ne_zero_of_mul hv
  have hvol := right_ne_zero_of_mul hv
  rw [div_mul_eq_mul_div, eq_div_iff hρ]
  refine mul_right_cancel₀ hvol ?_
  linear_combination -h'

section Chart

variable [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [RiemannianBundle fun y : N ↦ TangentSpace J y]

/-- The Riemannian volume form evaluated on the coordinate frame of the chart at `x₀`. -/
private noncomputable def frameVolume (o : Manifold.Orientation I M (Fin n))
    (σ : Fin (finrank ℝ E) ≃ Fin n) (x₀ x : M) : ℝ :=
  riemannianVolumeForm o x fun i ↦ chartLocalFrame (I := I) x₀ (σ.symm i) x

private theorem abs_frameVolume (σ : Fin (finrank ℝ E) ≃ Fin n) {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    |frameVolume oM σ x₀ x| = chartVolumeDensity (I := I) x₀ x :=
  abs_riemannianVolumeForm_chartLocalFrame oM σ hx

private theorem frameVolume_ne_zero (σ : Fin (finrank ℝ E) ≃ Fin n) {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) : frameVolume oM σ x₀ x ≠ 0 := by
  rw [← abs_pos, abs_frameVolume σ hx]
  exact chartVolumeDensity_pos x₀ (by simpa using hx)

/-- For a continuous metric the volume of the coordinate frame is continuous on the chart source:
it is the chart volume density up to a locally constant sign. -/
private theorem continuousOn_frameVolume
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    (σ : Fin (finrank ℝ E) ≃ Fin n) (x₀ : M) :
    ContinuousOn (frameVolume oM σ x₀) (chartAt H x₀).source := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hw : ContinuousOn (chartVolumeDensity (I := I) x₀) (chartAt H x₀).source := by
    simpa using (contMDiffOn_chartVolumeDensity (I := I) (n := 0) x₀).continuousOn
  obtain ⟨l, rfl⟩ := oM.exists_lift
  have hs : ContinuousOn (fun x ↦ ((l.signAt x₀ x : ℤ) : ℝ)) (chartAt H x₀).source :=
    (continuous_of_discreteTopology (f := fun u : ℤˣ ↦ ((u : ℤ) : ℝ))).comp_continuousOn
      (l.continuousOn_signAt x₀)
  set s : ℝ := (Orientation.signBasis l.modelOrientation ((finBasis ℝ E).reindex σ) : ℝ)
  refine ((continuousOn_const (c := s)).mul hs |>.mul hw).congr fun x hx ↦ ?_
  have h := signBasis_mul_signAt_mul_riemannianVolumeForm_chartLocalFrame l σ hx
  have hsq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h1 : s * s = 1 := hsq _
  have h2 := hsq (l.signAt x₀ x)
  simp only [Pi.mul_apply]
  rw [← h, frameVolume]
  linear_combination -(riemannianVolumeForm (Manifold.Orientation.mk l) x
    fun i ↦ chartLocalFrame (I := I) x₀ (σ.symm i) x) * (((l.signAt x₀ x : ℤ) : ℝ) *
      ((l.signAt x₀ x : ℤ) : ℝ) * h1 + h2)

/-- The identification of two model spaces matching their reindexed standard bases. -/
private noncomputable def modelEquiv (σ : Fin (finrank ℝ E) ≃ Fin n)
    (σ' : Fin (finrank ℝ E') ≃ Fin n) : E' ≃L[ℝ] E :=
  (((finBasis ℝ E').reindex σ').equiv ((finBasis ℝ E).reindex σ)
    (Equiv.refl _)).toContinuousLinearEquiv

/-- **The Jacobian in trivializations**, for arbitrary charts and orientations. -/
private theorem mfderivJacobian_eq_det_inCoordinates_mul (σ : Fin (finrank ℝ E) ≃ Fin n)
    (σ' : Fin (finrank ℝ E') ≃ Fin n) {x₀ x : M} {y₀ : N} (hx : x ∈ (chartAt H x₀).source)
    (hy : f x ∈ (chartAt H' y₀).source) :
    mfderivJacobian oM oN f Df x =
      ((modelEquiv σ σ').toContinuousLinearMap ∘L
        ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
          x₀ x y₀ (f x) (Df x)).det *
        (frameVolume oN σ' y₀ (f x) / frameVolume oM σ x₀ x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E' (TangentSpace J) y₀).baseSet := by simpa using hy
  set eV := (trivializationAt E (TangentSpace I) x₀).linearEquivAt (R := ℝ) x hx'
  set eW := (trivializationAt E' (TangentSpace J) y₀).linearEquivAt (R := ℝ) (f x) hy'
  set b := (finBasis ℝ E).reindex σ
  set b' := (finBasis ℝ E').reindex σ'
  have hV : ⇑(b.map eV.symm) = fun i ↦ chartLocalFrame (I := I) x₀ (σ.symm i) x :=
    coe_basisAt_reindex_eq_chartLocalFrame σ x₀ hx'
  have hW : ⇑(b.map (eW.trans (modelEquiv σ σ').toLinearEquiv).symm) =
      fun i ↦ chartLocalFrame (I := J) y₀ (σ'.symm i) (f x) := by
    rw [← coe_basisAt_reindex_eq_chartLocalFrame σ' y₀ hy']
    funext i
    have hC : (modelEquiv σ σ').toLinearEquiv (b' i) = b i :=
      b'.equiv_apply i b (Equiv.refl _)
    rw [Basis.map_apply, ← hC, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [mfderivJacobian_apply, (oM.orientationAt x).orientedJacobian_eq_det_comp_mul_div_volumeForm
    (oN.orientationAt (f x)) b eV (eW.trans (modelEquiv σ σ').toLinearEquiv), hV, hW,
    frameVolume, frameVolume, riemannianVolumeForm_apply, riemannianVolumeForm_apply,
    ContinuousLinearMap.det, ContinuousLinearMap.inCoordinates_eq hx' hy']
  rfl

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
/-- A positively oriented preferred chart carries the tangent orientation to that of the model, also
as the tangent trivialization. -/
private theorem map_linearEquivAt_orientationAt {oE : _root_.Orientation ℝ E (Fin n)}
    {hn : Fintype.card (Fin n) = finrank ℝ E} {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hφ : oM.IsOrientationPreservingAt (Manifold.Orientation.model (I := 𝓘(ℝ, E)) oE hn)
      (extChartAt I x₀) x) :
    _root_.Orientation.map (Fin n)
      ((trivializationAt E (TangentSpace I) x₀).linearEquivAt (R := ℝ) x hx')
      (oM.orientationAt x) = oE := by
  obtain ⟨e, he, hmap⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hφ
  rw [Manifold.Orientation.orientationAt_model] at hmap
  have heq : (trivializationAt E (TangentSpace I) x₀).linearEquivAt (R := ℝ) x hx' =
      e.toLinearEquiv := by
    ext v
    have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx
    rw [← he] at h
    have h' := DFunLike.congr_fun h v
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      ite_eq_left hx'] at h'
    exact h'
  rw [heq]
  exact hmap

/-- **The chart formula.** Let `M` and `N` be modelled on one space `E` with an orientation `oE`,
let `φ = extChartAt I x₀` and `ψ = extChartAt J y₀` be charts around `x` and `f x`, and let them be
positively oriented there. Then `J_f x` is the determinant of the chart expression
`dψ ∘ Df x ∘ dφ⁻¹` times the ratio of the densities of the Riemannian volumes in `ψ` at `f x` and in
`φ` at `x`. -/
theorem mfderivJacobian_eq_det_chartTangentHom_mul {G N : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ E G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle fun y : N ↦ TangentSpace J y] {oN : Manifold.Orientation J N (Fin n)}
    {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
    {oE : _root_.Orientation ℝ E (Fin n)} {hn : Fintype.card (Fin n) = finrank ℝ E}
    {x₀ x : M} {y₀ : N} (hx : x ∈ (chartAt H x₀).source) (hy : f x ∈ (chartAt G y₀).source)
    (hφ : oM.IsOrientationPreservingAt (Manifold.Orientation.model (I := 𝓘(ℝ, E)) oE hn)
      (extChartAt I x₀) x)
    (hψ : oN.IsOrientationPreservingAt (Manifold.Orientation.model (I := 𝓘(ℝ, E)) oE hn)
      (extChartAt J y₀) (f x)) :
    mfderivJacobian oM oN f Df x =
      (chartTangentHom I J (chartAt H x₀) (chartAt G y₀) f Df (extChartAt I x₀ x)).det *
        (chartVolumeDensity (I := J) y₀ (f x) / chartVolumeDensity (I := I) x₀ x) := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hy' : f x ∈ (trivializationAt E (TangentSpace J) y₀).baseSet := by simpa using hy
  let σ : Fin (finrank ℝ E) ≃ Fin n := (finCongr (by simpa using hn)).symm
  rw [← abs_frameVolume (oM := oM) σ hx, ← abs_frameVolume (oM := oN) σ hy,
    chartTangentHom_chartAt_eq_inCoordinates Df hx hy, mfderivJacobian_apply,
    (oM.orientationAt x).orientedJacobian_eq_det_comp_mul_div_abs_volumeForm_of_map_eq
      (oN.orientationAt (f x)) ((finBasis ℝ E).reindex σ)
      ((trivializationAt E (TangentSpace I) x₀).linearEquivAt (R := ℝ) x hx')
      ((trivializationAt E (TangentSpace J) y₀).linearEquivAt (R := ℝ) (f x) hy')
      ((map_linearEquivAt_orientationAt hx hx' hφ).trans
        (map_linearEquivAt_orientationAt hy hy' hψ).symm),
    frameVolume, frameVolume, riemannianVolumeForm_apply, riemannianVolumeForm_apply,
    ← coe_basisAt_reindex_eq_chartLocalFrame σ x₀ hx',
    ← coe_basisAt_reindex_eq_chartLocalFrame σ y₀ hy',
    ContinuousLinearMap.det, ContinuousLinearMap.inCoordinates_eq hx' hy']
  rfl

/-- **Continuity for `C¹` maps.** For continuous metrics and a `C¹` map `f`, possibly between
manifolds with boundary, the Jacobian of `mfderiv f` is continuous. -/
theorem _root_.ContMDiff.continuous_mfderivJacobian
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y] (hf : ContMDiff I J 1 f) :
    Continuous (mfderivJacobian oM oN f fun x ↦ mfderiv I J f x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  let σ : Fin (finrank ℝ E) ≃ Fin n := (finCongr (by simpa using oM.card_eq)).symm
  let σ' : Fin (finrank ℝ E') ≃ Fin n := (finCongr (by simpa using oN.card_eq)).symm
  have hx := mem_chart_source H x₀
  have hy := mem_chart_source H' (f x₀)
  have hT : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    ((hf x₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hM := (continuousOn_frameVolume (oM := oM) σ x₀).continuousAt
    ((chartAt H x₀).open_source.mem_nhds hx)
  have hN : ContinuousAt (frameVolume oN σ' (f x₀) ∘ f) x₀ :=
    ContinuousAt.comp ((continuousOn_frameVolume (oM := oN) σ' (f x₀)).continuousAt
      ((chartAt H' (f x₀)).open_source.mem_nhds hy)) hf.continuous.continuousAt
  refine ((ContinuousLinearMap.continuous_det.continuousAt.comp
    ((continuousAt_const (y := (modelEquiv σ σ').toContinuousLinearMap)).clm_comp hT)).mul
      (hN.div hM (frameVolume_ne_zero σ hx))).congr ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds hx,
    hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x₀)).open_source.mem_nhds hy)] with x hx hy
  exact (mfderivJacobian_eq_det_inCoordinates_mul σ σ' hx hy).symm

section Measure

variable [MeasureSpace E] [BorelSpace E]

section Chart

variable [I.Boundaryless] [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y]

omit [MeasureSpace E] [BorelSpace E] [I.Boundaryless] in
/-- On the part of a chart target at `x₀` that `f` maps into the chart source at `y₀`, the Jacobian
is a continuous function `r` times a determinant of the chart expression of `Df`. -/
private theorem exists_mfderivJacobian_extChartAt_symm_eq (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (hf : Continuous f) (x₀ : M) (y₀ : N) :
    ∃ (C : E' →L[ℝ] E) (r : E → ℝ), ContinuousOn r (chartPreimageDomain I J x₀ y₀ f) ∧
      ∀ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        EqOn (mfderivJacobian oM oN f Df ∘ (extChartAt I x₀).symm)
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
    frameVolume oN σ' y₀ (f ((extChartAt I x₀).symm y)) /
      frameVolume oM σ x₀ ((extChartAt I x₀).symm y),
    ((continuousOn_frameVolume σ' y₀).comp (hf.comp_continuousOn hc) htgt).div
      ((continuousOn_frameVolume σ x₀).comp hc hsrc)
      fun y hy ↦ frameVolume_ne_zero σ (hsrc hy), fun Df y hy ↦ ?_⟩
  rw [Function.comp_apply, mfderivJacobian_eq_det_inCoordinates_mul σ σ' (hsrc hy) (htgt hy),
    ← chartTangentHom_chartAt_eq_inCoordinates Df (hsrc hy) (htgt hy),
    (extChartAt I x₀).right_inv (mem_chartPreimageDomain.1 hy).1, mul_comm]

/-- **Measurability.** For continuous metrics, a continuous map `f` and a chart measurable family
`Df` along `f`, in particular a weak differential, the Jacobian is chart almost-everywhere
measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivJacobian
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) :
    IsChartAEMeasurableMap I (mfderivJacobian oM oN f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ ?_
  have hpart (y₀ : N) : AEMeasurable (mfderivJacobian oM oN f Df ∘ (extChartAt I x₀).symm)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ f)) := by
    have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
    obtain ⟨C, r, hr, h⟩ := exists_mfderivJacobian_extChartAt_symm_eq oM oN hf x₀ y₀
    have hT := isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀
    exact ((hr.aestronglyMeasurable hΩ).mul
      ((ContinuousLinearMap.continuous_det.comp
        (continuous_const.clm_comp continuous_id)).comp_aestronglyMeasurable hT)).aemeasurable.congr
        (ae_restrict_of_forall_mem hΩ fun y hy ↦ (h Df hy).symm)
  -- Countably many such parts cover the chart target.
  obtain ⟨t, -, ht, hcover⟩ := countable_cover_nhdsWithin
    (f := fun y ↦ chartPreimageDomain I J x₀ (f ((extChartAt I x₀).symm y)) f)
    (s := (extChartAt I x₀).target) fun y hy ↦ mem_nhdsWithin_of_mem_nhds <|
      (isOpen_chartPreimageDomain hf x₀ _).mem_nhds
        (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
  have := ht.to_subtype
  rw [biUnion_eq_iUnion] at hcover
  exact (AEMeasurable.iUnion fun y : t ↦ hpart _).mono_set hcover

end Chart

section Haar

variable [(volume : Measure E).IsAddHaarMeasure]

/-- The Jacobian of a weak differential does not depend, almost everywhere, on the choice of the
weak differential. -/
theorem HasWeakMFDerivMap.mfderivJacobian_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) :
    mfderivJacobian oM oN f Df =ᶠ[Manifold.ae I M] mfderivJacobian oM oN f Df' := by
  filter_upwards [h.ae_eq hf h'] with x hx
  rw [mfderivJacobian_apply, mfderivJacobian_apply, hx]

/-- For a `C¹` map, the Jacobian of every weak differential is that of `mfderiv f`, almost
everywhere. -/
theorem HasWeakMFDerivMap.mfderivJacobian_ae_eq_mfderiv (h : HasWeakMFDerivMap I J f Df)
    (hf : ContMDiff I J 1 f) :
    mfderivJacobian oM oN f Df =ᶠ[Manifold.ae I M]
      mfderivJacobian oM oN f fun x ↦ mfderiv I J f x :=
  have := FiniteDimensional.completeSpace ℝ E'
  h.mfderivJacobian_ae_eq hf.hasWeakMFDerivMap_mfderiv hf.continuous

variable [I.Boundaryless] [J.Boundaryless]

/-- **The chain rule for Jacobians.** If `g` is `C¹`, then for all weak differentials `Df` of `f`
and `D` of `g ∘ f`, the Jacobian of `D` is `J_g (f x) * J_f x` for almost every `x`. -/
theorem HasWeakMFDerivMap.mfderivJacobian_comp_ae_eq {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace P] [ChartedSpace H'' P]
    [IsManifold K 1 P] [RiemannianBundle fun z : P ↦ TangentSpace K z]
    {oP : Manifold.Orientation K P (Fin n)} {g : N → P}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (g (f x))}
    (h : HasWeakMFDerivMap I J f Df) (hD : HasWeakMFDerivMap I K (g ∘ f) D) (hf : Continuous f)
    (hg : ContMDiff J K 1 g) :
    mfderivJacobian oM oP (g ∘ f) D =ᶠ[Manifold.ae I M] fun x ↦
      mfderivJacobian oN oP g (fun y ↦ mfderiv J K g y) (f x) * mfderivJacobian oM oN f Df x := by
  have := FiniteDimensional.completeSpace ℝ E''
  exact (hD.mfderivJacobian_ae_eq (h.contMDiff_comp hf hg le_rfl) (hg.continuous.comp hf)).trans
    (Eventually.of_forall fun x ↦ mfderivJacobian_comp _ x)

variable [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y] {p q : ℝ≥0∞}

/-- **Local integrability of the Jacobian.** For `f` in `W^{1,p}_loc(M, N)`, the Jacobian of a weak
differential is locally `L^q` whenever `q * n ≤ p`. -/
theorem IsSobolevMap.memLpLocM_mfderivJacobian (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hq : q * n ≤ p) :
    MemLpLocM I q (mfderivJacobian oM oN f Df) := by
  have := FiniteDimensional.completeSpace ℝ E'
  have hmeas := (hDf.isChartMeasurableMFDeriv hf.continuous).isChartAEMeasurableMap_mfderivJacobian
    (oM := oM) (oN := oN) hf.continuous
  refine memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_
  set y₀ := f ((extChartAt I x₀).symm y)
  have hΩ := isOpen_chartPreimageDomain (I := I) (J := J) hf.continuous x₀ y₀
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds
    (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)), ?_⟩
  obtain ⟨C, r, hr, h⟩ := exists_mfderivJacobian_extChartAt_symm_eq oM oN hf.continuous x₀ y₀
  have hT : MemLpLoc (q * n) (chartPreimageDomain I J x₀ y₀ f)
      (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
    ((hf.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
      (IsManifold.chart_mem_maximalAtlas y₀)).mono_set (interior_maximal (fun z hz ↦ by
        have h := mem_chartPreimageDomain.1 hz
        rw [extChartAt_source] at h
        exact h) hΩ)).mono_exponent hq
  -- The `n`-th power of the norm of the chart expression is locally `L^q`.
  have hpow : MemLpLoc q (chartPreimageDomain I J x₀ y₀ f) fun z ↦
      ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ ^ n := by
    refine memLpLoc_iff.2 fun K hK hKc ↦ ?_
    by_cases hn : n = 0
    · have : IsFiniteMeasure ((volume : Measure E).restrict K) :=
        isFiniteMeasure_restrict.2 hKc.measure_ne_top
      simpa only [hn, pow_zero] using memLp_const (1 : ℝ)
    · have h := (memLpLoc_iff.1 hT K hK hKc).norm_rpow_div (q := n) (.inr (by exact_mod_cast hn))
        (ENNReal.natCast_ne_top n)
      rwa [ENNReal.mul_div_cancel_right (by exact_mod_cast hn) (ENNReal.natCast_ne_top n),
        ENNReal.toReal_natCast, funext fun z ↦ Real.rpow_natCast _ n] at h
  refine ((hpow.const_smul (‖C‖ ^ n)).continuousOn_smul hr).of_le
    ((isChartAEMeasurableMap_iff.1 hmeas x₀).aestronglyMeasurable.mono_set
      fun z hz ↦ (mem_chartPreimageDomain.1 hz).1)
    (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz ↦ ?_)
  have hdim : finrank ℝ E = n := by simpa using oM.card_eq.symm
  have hdet := (C ∘L chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df
    z).norm_det_le_opNorm_pow.trans
      (pow_le_pow_left₀ (norm_nonneg _) (C.opNorm_comp_le _) _)
  rw [hdim, mul_pow] at hdet
  rw [h Df hz]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_norm]
  gcongr

/-- **Integrability of the Jacobian on compact sets.** For `f` in `W^{1,p}_loc(M, N)` with `n ≤ p`,
the Jacobian of a weak differential is integrable on compact sets for the Riemannian volume. -/
theorem IsSobolevMap.integrableOn_mfderivJacobian [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hp : n ≤ p) {K : Set M} (hK : IsCompact K) :
    IntegrableOn (mfderivJacobian oM oN f Df) K (riemannianVolume I M) :=
  memLp_one_iff_integrable.1 <| memLpLoc_iff.1
    (isPositiveDensityMeasure_riemannianVolume.memLpLocM_iff.1
      (hf.memLpLocM_mfderivJacobian hDf (q := 1) (by rwa [one_mul]))) K (subset_univ K) hK

end Haar

end Measure

end Chart

end TauCeti
