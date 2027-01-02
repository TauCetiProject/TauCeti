/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Squares
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Length

/-!
# The Bonnet–Myers comparison theorem

On a complete Riemannian manifold of dimension `n ≥ 2`, the lower bound
`Ric ≥ (n - 1) κ g` with `κ > 0` implies that the distance between any two
points and the diameter of the manifold are at most `π / √κ`, and that the
manifold is compact. The proof uses sine test fields in the second variation of length.

## Main results

* `IsGeodesicCurve.le_finrank_sub_one_of_le_ricciTensor`: a uniform lower bound of
  Ricci curvature on the velocity of a positive-speed minimizing geodesic on
  `[0, π]` is at most `n - 1`.
* `div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor`: positivity of
  `λ / (n - 1)` and the Ricci bound with that normalized constant.
* `dist_le_pi_div_sqrt_of_le_ricciTensor`: the sharp pairwise distance bound.
* `dist_le_pi_mul_sqrt_of_pos_mul_norm_sq_le_ricciTensor`: the distance bound from `Ric ≥ λ g`.
* `diam_le_pi_div_sqrt_of_le_ricciTensor`: the sharp diameter bound.
* `compactSpace_of_le_ricciTensor`: compactness under the Bonnet–Myers hypotheses.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171, 2016, Theorem 6.3.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension at least two, a positive lower bound `Ric ≥ λ g` gives the
normalized bound `Ric ≥ (n - 1) κ g` with positive `κ = λ / (n - 1)`. -/
theorem div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor {ricciBound : ℝ}
    (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) :
    0 < ricciBound / ((Module.finrank ℝ E : ℝ) - 1) ∧
      ∀ p (v : TangentSpace I p), ((Module.finrank ℝ E : ℝ) - 1) *
        (ricciBound / ((Module.finrank ℝ E : ℝ) - 1)) * ‖v‖ ^ 2 ≤
          (leviCivitaConnection I M).ricciTensor p v v := by
  have hd : 0 < (Module.finrank ℝ E : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hdim)
  refine ⟨div_pos hbound hd, fun p v ↦ ?_⟩
  simpa only [mul_div_cancel₀ ricciBound hd.ne'] using hRic p v

variable {γ : ℝ → M}

private theorem alongCurve_sin_smul {P : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hP : MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (P r)) t)
    (hpar : alongCurve (leviCivitaConnection I M) γ P t = 0) :
    alongCurve (leviCivitaConnection I M) γ (fun r ↦ Real.sin r • P r) t =
      Real.cos t • P t := by
  rw [alongCurve_smul _ γ P Real.sin (Real.differentiable_sin t)
    (differentiableAt_sectionCoord γ P hP
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))),
    Real.deriv_sin, hpar, smul_zero, add_zero]

private theorem sum_sin_normal_indexFormIntegrand {ι : Type*} [Fintype ι]
    (hγ : IsGeodesicCurve I γ) {t : ℝ} (hu : curveVelocity I γ t ≠ 0)
    (P : ι → ∀ r, TangentSpace I (γ r))
    (e : OrthonormalBasis ι ℝ (TangentSpace I (γ t))) (he : ∀ i, e i = P i t)
    (hP : ∀ i, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (P i r)) t)
    (hpar : ∀ i, alongCurve (leviCivitaConnection I M) γ (P i) t = 0) :
    ∑ i, indexFormIntegrand I γ
        (fun r ↦ Real.sin r • P i r -
          (ℝ ∙ curveVelocity I γ r).starProjection (Real.sin r • P i r))
        (fun r ↦ Real.sin r • P i r -
          (ℝ ∙ curveVelocity I γ r).starProjection (Real.sin r • P i r)) t =
      ((Fintype.card ι : ℝ) - 1) * Real.cos t ^ 2 - Real.sin t ^ 2 *
        (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  classical
  let u := curveVelocity I γ t
  let W (i : ι) (r : ℝ) := Real.sin r • P i r
  have hW (i : ι) : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (W i r)) t :=
    ((Real.contDiff_sin.contMDiff.contMDiffAt).smul_totalSpace (hP i)).mdifferentiableAt (by simp)
  have hintegrand (i : ι) :
      indexFormIntegrand I γ
        (fun r ↦ W i r - (ℝ ∙ curveVelocity I γ r).starProjection (W i r))
        (fun r ↦ W i r - (ℝ ∙ curveVelocity I γ r).starProjection (W i r)) t =
      Real.cos t ^ 2 - Real.sin t ^ 2 *
        inner ℝ (e i) ((leviCivitaConnection I M).curvatureTensor (γ t) (e i) u u) -
        ‖(ℝ ∙ u).starProjection (Real.cos t • e i)‖ ^ 2 := by
    rw [(isGeodesicCurveOn_univ.mpr hγ).indexFormIntegrand_sub_starProjection_singleton
      isPreconnected_univ univ_mem (differentiableAt_sectionCoord γ (W i) (hW i)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))),
      indexFormIntegrand_def, alongCurve_sin_smul ((hP i).mdifferentiableAt (by simp)) (hpar i)]
    simp [W, u, ← he i, real_inner_smul_right, norm_smul,
      e.orthonormal.1 i, real_inner_comm (e i)]
    ring
  have hproj : ∑ i, ‖(ℝ ∙ u).starProjection (Real.cos t • e i)‖ ^ 2 = Real.cos t ^ 2 := by
    calc
      _ = Real.cos t ^ 2 * ∑ i, ‖(ℝ ∙ u).starProjection (e i)‖ ^ 2 := by
        simp [norm_smul, mul_pow, Finset.mul_sum]
      _ = _ := by
        rw [Submodule.sum_norm_sq_starProjection (ℝ ∙ u) e, finrank_span_singleton hu,
          Nat.cast_one, mul_one]
  calc
    _ = ∑ i, (Real.cos t ^ 2 - Real.sin t ^ 2 *
        inner ℝ (e i) ((leviCivitaConnection I M).curvatureTensor (γ t) (e i) u u) -
        ‖(ℝ ∙ u).starProjection (Real.cos t • e i)‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ hintegrand i
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [hproj]
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner _ e]
      dsimp only [u]
      ring

variable [I.Boundaryless] [IsRiemannianManifold I M]

/-- A geodesic of constant positive speed minimizing on `[0, π]` bounds the
Ricci curvature on its velocity by the number of normal directions, in the sense
that every uniform lower bound along the segment is at most this number. -/
theorem IsGeodesicCurve.le_finrank_sub_one_of_le_ricciTensor (hγ : IsGeodesicCurve I γ)
    {C k : ℝ} (hC : 0 < C) (hspeed : ∀ t, ‖curveVelocity I γ t‖ = C)
    (hmin : _root_.Manifold.pathELength I γ 0 Real.pi = edist (γ 0) (γ Real.pi))
    (hRic : ∀ t ∈ Ioo 0 Real.pi, k ≤ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) :
    k ≤ (Module.finrank ℝ E : ℝ) - 1 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I (γ 0))
  obtain ⟨P, _, hP, he⟩ := hγ.exists_parallel_orthonormalBasis 0 e
  let W (i : Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) (t : ℝ) := Real.sin t • P i t
  let N (i : Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) (t : ℝ) :=
    W i t - (ℝ ∙ curveVelocity I γ t).starProjection (W i t)
  let f (i : Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) :=
    indexFormIntegrand I γ (N i) (N i)
  have hW (i : Fin _) : ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) :=
    Real.contDiff_sin.contMDiff.smul_totalSpace fun t ↦ (hP i t).1
  have hf (i : Fin _) : IntervalIntegrable (f i) volume 0 Real.pi := by
    have hN := hγ.contMDiff_sub_starProjection_singleton (n := 1) ((hW i).of_le (by simp))
    exact intervalIntegrable_indexFormIntegrand hN.contMDiffOn hN.contMDiffOn
  have hindex (i : Fin _) : 0 ≤ indexForm I γ (N i) (N i) 0 Real.pi := by
    apply indexForm_sub_starProjection_nonneg_of_isLocalMin_pathELength_exponentialVariation
      Real.pi_pos.le ((hW i).of_le (by simp)).contMDiffOn
      ((isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Ioo _ _) (subset_univ _))
      hC (fun t _ ↦ hspeed t)
    apply isLocalMin_pathELength_exponentialVariation_of_eq_edist Real.pi_pos.le
      (fun _ _ ↦ ((hW i).of_le (by simp)).contMDiffAt) _ _ hmin
    · simp [W]
    · simp [W]
  have hsum (t : ℝ) : (∑ i, f i t) = ((Module.finrank ℝ E : ℝ) - 1) * Real.cos t ^ 2 -
      Real.sin t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t) := by
    obtain ⟨b, hb⟩ := he t
    have hu : curveVelocity I γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [hspeed]; exact hC.ne')
    simpa only [f, N, W, Fintype.card_fin, TauCeti.finrank_tangentSpace] using
      sum_sin_normal_indexFormIntegrand hγ hu P b hb (fun i ↦ (hP i t).1) (fun i ↦ (hP i t).2)
  refine TauCeti.le_of_integral_const_mul_cos_sq_sub_sin_sq_mul_nonneg ?_ hRic ?_
  · simp_rw [← hsum]
    convert (IntervalIntegrable.sum Finset.univ fun i _ ↦ hf i) using 1
    ext t
    simp
  · simp_rw [← hsum]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hf i]
    exact Finset.sum_nonneg fun i _ ↦ by simpa only [f, indexForm_def] using hindex i

variable [CompleteSpace M]

/-- The sharp Bonnet–Myers distance bound: on a complete Riemannian manifold of dimension `n ≥ 2`
with `Ric ≥ (n - 1) κ g` and `κ > 0`, any two points are at distance at most `π / √κ`. The Ricci
lower bound is normalized by the number `n - 1` of normal directions. -/
theorem dist_le_pi_div_sqrt_of_le_ricciTensor {κ : ℝ} (hκ : 0 < κ)
    (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) (p q : M) :
    dist p q ≤ Real.pi / Real.sqrt κ := by
  by_cases hpq : p = q
  · rw [hpq, dist_self]
    positivity
  let C := dist p q / Real.pi
  have hC : 0 < C := div_pos (dist_pos.mpr hpq) Real.pi_pos
  obtain ⟨δ, hδ, _, h0, hπ, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) Real.pi_pos p q
  have hspeed' (t : ℝ) : ‖curveVelocity I δ t‖ = C := by
    simpa only [C, sub_zero] using hspeed t
  have hmin : _root_.Manifold.pathELength I δ 0 Real.pi = edist (δ 0) (δ Real.pi) := by
    rw [pathELength_eq_of_norm_curveVelocity_eq (fun t _ ↦ hspeed' t), h0, hπ, sub_zero,
      ← ENNReal.ofReal_mul hC.le, edist_dist]
    congr 1
    exact div_mul_cancel₀ _ Real.pi_pos.ne'
  have hbound := hδ.le_finrank_sub_one_of_le_ricciTensor hC hspeed' hmin
    (k := ((Module.finrank ℝ E : ℝ) - 1) * κ * C ^ 2)
    (fun t _ ↦ by rw [← hspeed' t]; exact hRic _ _)
  have hd : 0 < (Module.finrank ℝ E : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hdim)
  have hsq : κ * C ^ 2 ≤ 1 := le_of_mul_le_mul_left
    (by nlinarith only [hbound]) hd
  have hroot := Real.sqrt_pos.2 hκ
  have hsq' : (C * Real.sqrt κ) ^ 2 ≤ 1 := by
    rwa [mul_pow, Real.sq_sqrt hκ.le, mul_comm]
  have hCsqrt : C * Real.sqrt κ ≤ 1 := by nlinarith
  apply (le_div_iff₀ hroot).2
  calc
    dist p q * Real.sqrt κ = (C * Real.sqrt κ) * Real.pi := by
      dsimp only [C]
      field_simp
    _ ≤ Real.pi := by linarith [mul_le_mul_of_nonneg_right hCsqrt Real.pi_pos.le]

/-- If `Ric ≥ λ g` for a positive `λ`, the distance between any two points of a
complete Riemannian manifold of dimension `n ≥ 2` is at most `π * √((n - 1) / λ)`. -/
theorem dist_le_pi_mul_sqrt_of_pos_mul_norm_sq_le_ricciTensor {ricciBound : ℝ}
    (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) (p q : M) :
    dist p q ≤ Real.pi * Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / ricciBound) := by
  obtain ⟨hκ, hRic'⟩ :=
    div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor hbound hdim hRic
  have h := dist_le_pi_div_sqrt_of_le_ricciTensor (I := I) hκ hdim hRic' p q
  have hd : 0 < (Module.finrank ℝ E : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hdim)
  have hscale : Real.pi / Real.sqrt (ricciBound / ((Module.finrank ℝ E : ℝ) - 1)) =
      Real.pi * Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / ricciBound) := by
    rw [Real.sqrt_div hbound.le, Real.sqrt_div hd.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hbound), ne_of_gt (Real.sqrt_pos.2 hd)]
  exact h.trans_eq hscale

/-- A complete Riemannian manifold with a uniform positive Ricci lower bound
and dimension at least two is compact. -/
theorem compactSpace_of_le_ricciTensor {κ : ℝ} (hκ : 0 < κ)
    (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) : CompactSpace M := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨by simp⟩
  obtain ⟨p⟩ := hM
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hball : Metric.closedBall p (Real.pi / Real.sqrt κ) = univ :=
    eq_univ_of_forall fun q ↦ Metric.mem_closedBall.2
      (dist_le_pi_div_sqrt_of_le_ricciTensor (I := I) hκ hdim hRic q p)
  exact ⟨hball ▸ isCompact_closedBall _ _⟩

/-- A complete Riemannian manifold of dimension at least two is compact when
its Ricci tensor is bounded below by a positive multiple of the metric. -/
theorem compactSpace_of_pos_mul_norm_sq_le_ricciTensor {ricciBound : ℝ}
    (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) : CompactSpace M := by
  obtain ⟨hκ, hRic'⟩ :=
    div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor hbound hdim hRic
  exact compactSpace_of_le_ricciTensor (I := I) hκ hdim hRic'

/-- A complete manifold of dimension `n ≥ 2` with `Ric ≥ (n - 1) κ g` and `κ > 0`
has diameter at most `π / √κ`. -/
theorem diam_le_pi_div_sqrt_of_le_ricciTensor {κ : ℝ} (hκ : 0 < κ)
    (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) :
    Metric.diam (univ : Set M) ≤ Real.pi / Real.sqrt κ :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun p _ q _ ↦
    dist_le_pi_div_sqrt_of_le_ricciTensor (I := I) hκ hdim hRic p q

/-- A complete Riemannian manifold of dimension `n ≥ 2` with `Ric ≥ λ g`
and `λ > 0` has diameter at most `π * √((n - 1) / λ)`. -/
theorem diam_le_pi_mul_sqrt_of_pos_mul_norm_sq_le_ricciTensor {ricciBound : ℝ}
    (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ p (v : TangentSpace I p), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor p v v) :
    Metric.diam (univ : Set M) ≤
      Real.pi * Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) / ricciBound) :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun p _ q _ ↦
    dist_le_pi_mul_sqrt_of_pos_mul_norm_sq_le_ricciTensor (I := I) hbound hdim hRic p q

end TauCeti.Manifold
