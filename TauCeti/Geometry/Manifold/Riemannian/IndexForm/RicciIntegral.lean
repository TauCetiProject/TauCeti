/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.IntervalCutoff
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.ParallelTrace
public import TauCeti.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Basic

/-!
# Ricci integrals on minimizing geodesics

A parallel orthonormal frame tests every tangent direction in the second variation. For a
minimizing geodesic, summing these tests bounds the cutoff-weighted Ricci integral by the
scalar Dirichlet energy times the dimension. An exponential cutoff yields a bound on the
unweighted integral from a quadratic Ricci upper bound along the segment.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.47.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Ricci along a geodesic is continuous on any closed parameter segment inside its domain. -/
private theorem continuousOn_ricci_of_geodesic_segment
    (hγ : IsGeodesicCurveOn I γ s) (hsub : Icc a b ⊆ interior s) :
    ContinuousOn (fun t ↦ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) (Icc a b) :=
  ((leviCivitaConnection I M).continuousOn_ricciTensor_curveVelocity
    ((hγ.mono isOpen_interior.uniqueDiffOn interior_subset).contMDiffOn.of_le one_le_two)
    isOpen_interior).mono hsub

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem integral_mul_ricci_le_of_indexForm_nonneg
    {ι : Type*} [Fintype ι] {P : ι → ∀ t, TangentSpace I (γ t)}
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hIcc : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hab : a ≤ b)
    (hP : ∀ i, ∀ t ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (P i t)) t)
    (hpar : ∀ i, ∀ t ∈ Icc a b, alongCurve (leviCivitaConnection I M) γ (P i) t = 0)
    (hb : ∀ t ∈ Icc a b, ∃ e : OrthonormalBasis ι ℝ (TangentSpace I (γ t)),
      ∀ i, e i = P i t)
    (hR : ContinuousOn (fun t ↦ (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) (Icc a b))
    (hidx : ∀ i, 0 ≤ indexForm I γ (fun t ↦ f t • P i t) (fun t ↦ f t • P i t) a b) :
    (∫ t in a..b, f t ^ 2 * (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) ≤
      (Fintype.card ι : ℝ) * ∫ t in a..b, deriv f t ^ 2 := by
  let V (i : ι) (t : ℝ) := f t • P i t
  have hfAt (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 f t :=
    hf.contDiffAt (hU.mem_nhds (hIcc ht))
  have hV (i : ι) : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (V i t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦
      ((hfAt t ht).contMDiffAt.smul_totalSpace (hP i t ht)).contMDiffWithinAt
  have hdf : ContinuousOn (deriv f) (Icc a b) :=
    (hf.continuousOn_deriv_of_isOpen hU le_rfl).mono hIcc
  let A (t : ℝ) := (Fintype.card ι : ℝ) * deriv f t ^ 2
  let B (t : ℝ) := f t ^ 2 * (leviCivitaConnection I M).ricciTensor
    (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  have hA : IntervalIntegrable A volume a b := ((hdf.pow 2).const_mul (Fintype.card ι : ℝ))
    |>.intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable B volume a b :=
    (((hf.continuousOn.pow 2).mono hIcc).mul hR).intervalIntegrable_of_Icc hab
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hidx i)
  have hsum' : 0 ≤ ∑ i, indexForm I γ (V i) (V i) a b := hsum
  simp only [indexForm_def] at hsum'
  rw [← intervalIntegral.integral_finsetSum
    (fun i _ ↦ intervalIntegrable_indexFormIntegrand (hV i) (hV i))] at hsum'
  have heq : (∫ t in a..b, ∑ i, indexFormIntegrand I γ (V i) (V i) t) =
      ∫ t in a..b, A t - B t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    obtain ⟨e, he⟩ := hb t ht
    exact sum_indexFormIntegrand_smul_of_parallel e he
      (fun i ↦ (hP i t ht).mdifferentiableAt (by norm_num)) (fun i ↦ hpar i t ht)
      (((hfAt t ht).differentiableAt (by norm_num)).hasDerivAt)
  rw [heq, intervalIntegral.integral_sub hA hB] at hsum'
  dsimp only [A, B] at hsum'
  rw [intervalIntegral.integral_const_mul] at hsum'
  exact sub_nonneg.mp hsum'

/-- Along a minimizing geodesic, the Ricci integral weighted by a squared endpoint-zero test
function is bounded by the Dirichlet energy of that function times the dimension. The test
function is C³ on an open neighborhood of the closed segment. -/
theorem IsGeodesicCurveOn.integral_sq_mul_ricciTensor_le
    (hγ : IsGeodesicCurveOn I γ s) (hab : a ≤ b) (hsub : Icc a b ⊆ interior s)
    (hmin : Manifold.pathELength I γ a b = edist (γ a) (γ b))
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hIcc : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ 3 f U) (ha : f a = 0) (hb : f b = 0) :
    (∫ t in a..b, f t ^ 2 * (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) ≤
      (Module.finrank ℝ E : ℝ) * ∫ t in a..b, deriv f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let e := stdOrthonormalBasis ℝ (TangentSpace I (γ a))
  obtain ⟨P, _, hP, hframe⟩ := hγ.exists_parallel_orthonormalBasis hsub
    (left_mem_Icc.mpr hab.le) e
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (γ a)))) =
      Module.finrank ℝ E := (Fintype.card_fin _).trans (TauCeti.finrank_tangentSpace (I := I) _)
  rw [← hcard]
  have hγI := hγ.mono (uniqueDiffOn_Icc hab) (hsub.trans interior_subset)
  refine integral_mul_ricci_le_of_indexForm_nonneg hU hIcc (hf.of_le (by norm_num)) hab.le
    (fun i t ht ↦ (hP i t ht).1.of_le (by simp))
    (fun i t ht ↦ (hP i t ht).2) hframe
    (continuousOn_ricci_of_geodesic_segment hγ hsub)
    (fun i ↦ ?_)
  refine hγI.indexForm_nonneg_of_pathELength_eq_edist hab.le hmin (fun t ht ↦ ?_)
    (by simp [ha]) (by simp [hb])
  rw [uIcc_of_le hab.le] at ht
  exact (hf.contDiffAt (hU.mem_nhds (hIcc ht))).contMDiffAt.smul_totalSpace
    ((hP i t ht).1.of_le (by simp))

/-- An upper bound on the Ricci integrand along a minimizing geodesic gives an integral bound
independent of the duration of the segment. -/
theorem IsGeodesicCurveOn.integral_ricciTensor_le
    (hγ : IsGeodesicCurveOn I γ s) (hab : a ≤ b) (hsub : Icc a b ⊆ interior s)
    (hmin : Manifold.pathELength I γ a b = edist (γ a) (γ b))
    {K scale : ℝ} (hK : 0 ≤ K) (hscale : 0 < scale)
    (hRic : ∀ t ∈ Icc a b, (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤ K) :
    (∫ t in a..b, (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) ≤
      2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale := by
  let f (t : ℝ) := exponentialIntervalCutoff (b - a) scale (t - a)
  let R (t : ℝ) := (leviCivitaConnection I M).ricciTensor
    (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  let w (t : ℝ) := 1 - f t ^ 2
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_exponentialIntervalCutoff (b - a) scale).comp (contDiff_id.sub contDiff_const)
  have hR : ContinuousOn R (Icc a b) := continuousOn_ricci_of_geodesic_segment hγ hsub
  have hw : Continuous w := continuous_const.sub (hf.continuous.pow 2)
  have hA : IntervalIntegrable (fun t ↦ f t ^ 2 * R t) volume a b :=
    ((hf.continuous.pow 2).continuousOn.mul hR).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable (fun t ↦ w t * R t) volume a b :=
    (hw.continuousOn.mul hR).intervalIntegrable_of_Icc hab
  have hsplit : (∫ t in a..b, R t) =
      (∫ t in a..b, f t ^ 2 * R t) + ∫ t in a..b, w t * R t := by
    rw [← intervalIntegral.integral_add hA hB]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [w]
      ring
  have hfirst := hγ.integral_sq_mul_ricciTensor_le hab hsub hmin isOpen_univ (subset_univ _)
    ((hf.of_le (by simp)).contDiffOn)
    (by simp [f]) (by simp [f])
  have hdefect : (∫ t in a..b, w t * R t) ≤ ∫ t in a..b, w t * K := by
    apply intervalIntegral.integral_mono_on hab hB
      ((hw.mul continuous_const).intervalIntegrable a b)
    intro t ht
    have ht' : t - a ∈ Icc 0 (b - a) :=
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    have hb := exponentialIntervalCutoff_mem_Icc hscale.le ht'
    exact mul_le_mul_of_nonneg_left (hRic t ht) (by dsimp only [w, f]; nlinarith [hb.1, hb.2])
  rw [intervalIntegral.integral_mul_const] at hdefect
  have henergy : (∫ t in a..b, deriv f t ^ 2) ≤ 2 * scale := by
    simp only [f, deriv_comp_sub_const]
    rw [intervalIntegral.integral_comp_sub_right (fun t ↦
      deriv (exponentialIntervalCutoff (b - a) scale) t ^ 2) a, sub_self]
    exact integral_deriv_exponentialIntervalCutoff_sq_le hscale.le
  have hweight : (∫ t in a..b, w t) ≤ 4 / scale := by
    unfold w f
    rw [intervalIntegral.integral_comp_sub_right (fun t ↦
      1 - exponentialIntervalCutoff (b - a) scale t ^ 2) a, sub_self]
    exact integral_one_sub_exponentialIntervalCutoff_sq_le (sub_nonneg.mpr hab) hscale
  calc
    _ = _ := hsplit
    _ ≤ (Module.finrank ℝ E : ℝ) * (2 * scale) + (4 / scale) * K :=
      add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left
        henergy (Nat.cast_nonneg _)))
        (hdefect.trans (mul_le_mul_of_nonneg_right
          hweight hK))
    _ = _ := by ring

/-- On a minimizing segment contained in the interior of the geodesic's parameter domain,
an upper bound `K * c ^ 2` for `c ≥ 0` controls the Ricci integral after division by `c`.
A constant-speed geodesic can take `c` to be its speed. -/
theorem IsGeodesicCurveOn.integral_ricciTensor_div_le
    (hγ : IsGeodesicCurveOn I γ s) (hab : a ≤ b) (hsub : Icc a b ⊆ interior s)
    (hmin : Manifold.pathELength I γ a b = edist (γ a) (γ b))
    {K scale c : ℝ} (hK : 0 ≤ K) (hscale : 0 < scale) (hc : 0 ≤ c)
    (hRic : ∀ t ∈ Icc a b, (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤ K * c ^ 2) :
    (∫ t in a..b, (leviCivitaConnection I M).ricciTensor
      (γ t) (curveVelocity I γ t) (curveVelocity I γ t) / c) ≤
      2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [div_zero, intervalIntegral.integral_zero]
    positivity
  rw [intervalIntegral.integral_div]
  apply (div_le_iff₀ hc).mpr
  apply (hγ.integral_ricciTensor_le hab hsub hmin
    (mul_nonneg hK (sq_nonneg c)) (mul_pos hscale hc) hRic).trans_eq
  field_simp

section Metric

variable {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (TangentSpace I : N → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : N → Type _)]
  [IsRiemannianManifold I N] {η : ℝ → N} {x y : N} {r K scale : ℝ}

/-- A Ricci bound on the initial-point ball controls the normalized Ricci integral over
`[0, 1]` in the interior of the geodesic's parameter domain. The speed on that segment
equals the endpoint distance, which is less than the ball radius. -/
theorem IsGeodesicCurveOn.integral_ricciTensor_div_le_of_ball
    (hη : IsGeodesicCurveOn I η s) (hsub : Icc 0 1 ⊆ interior s)
    (h₀ : η 0 = x) (h₁ : η 1 = y)
    (hspeed : ∀ u ∈ Icc 0 1, ‖curveVelocity I η u‖ = dist x y) (hl : dist x y < r)
    (hK : 0 ≤ K) (hscale : 0 < scale)
    (hRic : ∀ z ∈ Metric.ball x r, ∀ v : TangentSpace I z,
      (leviCivitaConnection I N).ricciTensor z v v ≤ K * ‖v‖ ^ 2) :
    (∫ u in (0 : ℝ)..1, (leviCivitaConnection I N).ricciTensor (η u)
      (curveVelocity I η u) (curveVelocity I η u) / dist x y) ≤
      2 * (Module.finrank ℝ E : ℝ) * scale + 4 * K / scale := by
  have hlen : Manifold.pathELength I η 0 1 = edist x y := by
    rw [pathELength_eq_of_norm_curveVelocity_eq (fun u hu ↦ hspeed u (Ioo_subset_Icc_self hu))]
    simp [edist_dist]
  have hlen' : Manifold.pathELength I η 0 1 < ENNReal.ofReal r := by
    rwa [hlen, edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hl)]
  have hreg : ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 1) :=
    (hη.contMDiffOn.of_le one_le_two).mono (hsub.trans interior_subset)
  refine hη.integral_ricciTensor_div_le zero_le_one hsub
    (by simpa only [h₀, h₁] using hlen) hK hscale dist_nonneg fun u hu ↦ ?_
  have hball := mem_ball_of_pathELength_lt hreg h₀ hlen' hu
  simpa only [hspeed u hu] using hRic (η u) hball (curveVelocity I η u)

end Metric

end TauCeti.Manifold
