/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.MeasureTheory.Integral.LayerCake.MetricGaussian
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Family
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.RicciFlow.Equation
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Short-time reduced volume

The reduced-distance comparisons bound the reduced volume by integrals of Gaussians for
the terminal metric. Their common limit follows from the small-ball volume ratio.
-/

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

private theorem lintegral_gaussianLevel_unitBallVolume (n : ℕ) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
      (unitBallVolume n * ENNReal.ofReal (Real.sqrt s) ^ n)) =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let f : V → ℝ := fun x ↦ Real.exp (-(‖x‖ ^ 2))
  have hdim : finrank ℝ V = n := finrank_euclideanSpace_fin
  have hGaussian : (∫ x : V, f x) = Real.pi ^ ((n : ℝ) / 2) := by
    simpa only [f, neg_one_mul, div_one, hdim] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (b := 1) one_pos
  have hf : Integrable f := by
    by_contra h
    rw [integral_undef h] at hGaussian
    exact (Real.rpow_pos_of_pos Real.pi_pos _).ne' hGaussian.symm
  have h := Measure.lintegral_gaussian_dist_eq_setLIntegral_ball
    (volume : Measure V) (0 : V) (r := 1) one_pos
  simp only [dist_zero_right, div_one, one_mul] at h
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
        volume (ball (0 : V) (Real.sqrt s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [volume_ball_eq_unitBallVolume_mul (0 : V) (Real.sqrt_pos.2 hs),
        finrank_euclideanSpace_fin]
    _ = ∫⁻ x : V, ENNReal.ofReal (f x) := h.symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
        hGaussian]

/-- A finite measure with the Euclidean small-ball volume ratio has the same small-scale Gaussian
mass as Euclidean space after dividing by the radius to the dimension. -/
private theorem tendsto_lintegral_gaussian_dist_div_pow_of_unitBallVolume
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X) (n : ℕ)
    (hball : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0)
      (𝓝 (unitBallVolume n))) :
    Tendsto (fun r : ℝ ↦ (∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / r) ^ 2))) ∂μ) /
      ENNReal.ofReal r ^ n) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)))) := by
  obtain ⟨C, hC, hbound⟩ := μ.exists_ball_le_mul_pow_of_tendsto p n
    (unitBallVolume_ne_top n) hball
  simpa only [lintegral_gaussianLevel_unitBallVolume] using
    μ.tendsto_lintegral_gaussian_dist_div_pow p n hC hbound hball

private theorem tendsto_normalized_gaussian {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [OpensMeasurableSpace X] [IsFiniteMeasure μ] (p : X) (n : ℕ)
    (hball : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0)
      (𝓝 (unitBallVolume n)))
    {b : ℝ → ℝ} {b₀ : ℝ} (hb₀ : 0 < b₀) (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀)) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-((dist x p / (Real.sqrt (4 * τ) * b τ)) ^ 2))) ∂μ)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal b₀ ^ n)) := by
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (4 * τ) * b τ
  have hτ : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hbpos : ∀ᶠ τ in 𝓝[>] 0, 0 < b τ := hb.eventually (eventually_gt_nhds hb₀)
  have hrpos : ∀ᶠ τ in 𝓝[>] 0, 0 < r τ := by
    filter_upwards [hbpos, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hbτ hτ'
    exact mul_pos (Real.sqrt_pos.2 (mul_pos (by norm_num) hτ')) hbτ
  have hr : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hrpos⟩
    simpa only [r, Function.comp_apply, mul_zero, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := (4 : ℝ))).mul hτ)).mul hb
  have hG := (tendsto_lintegral_gaussian_dist_div_pow_of_unitBallVolume μ p n hball).comp hr
  let P : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2))
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos Real.pi_pos _)).ne'
  have hPt : P ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfac : Tendsto (fun τ ↦ ENNReal.ofReal (b τ) ^ n / P) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b₀ ^ n / P)) := by
    have h := (ENNReal.continuous_pow n |>.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto b₀).comp hb)
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      ENNReal.Tendsto.mul h (Or.inr (ENNReal.inv_ne_top.mpr hP)) tendsto_const_nhds
        (Or.inr (by finiteness))
  have hlim := ENNReal.Tendsto.mul hfac (Or.inr hPt) hG (Or.inl hP)
  -- Name the Euclidean constant on both sides of the quotient so it cancels.
  change Tendsto _ _ (𝓝 ((ENNReal.ofReal b₀ ^ n / P) * P)) at hlim
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hP hPt, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbpos, hrpos, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hbτ hrτ hτ'
  have h4τ : 0 < 4 * τ := mul_pos (by norm_num) hτ'
  have h4πτ : 0 ≤ 4 * Real.pi * τ := mul_nonneg (by positivity) hτ'.le
  have hz : 4 * Real.pi * τ = Real.pi * (4 * τ) := by ring
  have hprod : ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) * ENNReal.ofReal (r τ) ^ n =
      ENNReal.ofReal (b τ) ^ n / P := by
    have hs : Real.sqrt (4 * τ) ^ n = (4 * τ) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4τ.le]
      congr 1
      ring
    rw [← ENNReal.ofReal_pow hrτ.le, ← ENNReal.ofReal_pow hbτ.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h4πτ _)]
    dsimp only [P]
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos Real.pi_pos _)]
    congr 1
    rw [hz, neg_div, Real.rpow_neg (by positivity), Real.mul_rpow Real.pi_pos.le h4τ.le,
      show r τ = Real.sqrt (4 * τ) * b τ from rfl, mul_pow, hs]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)),
      ne_of_gt (Real.rpow_pos_of_pos h4τ ((n : ℝ) / 2))]
  simp only [Function.comp_apply]
  rw [← hprod, mul_assoc, ENNReal.mul_div_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.2 hrτ).ne')
    (by finiteness)]

private theorem ereal_exp_neg_coe_add (a b : ℝ) :
    EReal.exp (-((a + b : ℝ) : EReal)) =
      ENNReal.ofReal (Real.exp (-b)) * ENNReal.ofReal (Real.exp (-a)) := by
  rw [← EReal.coe_neg, EReal.exp_coe, neg_add, add_comm, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T : ℝ} {p : M}

open WithMetric Bundle.ContMDiffRiemannianMetric

private theorem exp_reducedDistance_comparison {τ c B : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - τ) T)) (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ x : M, |(g t).scalarCurvature x| ≤ B)
    (hmetric : ∀ t ∈ Icc (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v ∧
        (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v) :
    ∀ x : WithMetric (g T),
      let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
      ENNReal.ofReal (Real.exp (-(B * τ / 3))) *
        ENNReal.ofReal (Real.exp (-((dist x (toWithMetric (g T) p) /
          (Real.sqrt (4 * τ) * c⁻¹)) ^ 2))) ≤
        EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ) ∧
      EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ) ≤
        ENNReal.ofReal (Real.exp (B * τ / 3)) *
          ENNReal.ofReal (Real.exp (-((dist x (toWithMetric (g T) p) /
            (Real.sqrt (4 * τ) * c)) ^ 2))) := by
  intro x
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let e := toWithMetric (g T)
  let f := diffeomorph (g T) ((∞ : ℕ∞ω) + 1)
  have hf (y : WithMetric (g T)) : Function.Injective (mfderiv I I f y) :=
    (f.isInvertible_mfderiv (x := y) (by simp)).injective
  let g' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : WithMetric (g T) → Type _) :=
    fun t ↦ (g t).pullback f f.contMDiff hf
  have hgg : IsSmoothMetricFamilyOn g' (Icc (T - τ) T) := hg.pullback f.contMDiff hf
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) : T - s ^ 2 ∈ Icc (T - τ) T :=
    ⟨sub_le_sub_left ((pow_le_pow_left₀ hs.1.le hs.2.le 2).trans_eq (Real.sq_sqrt hτ.le)) _,
      sub_le_self _ (sq_nonneg _)⟩
  have hcurv (t : ℝ) (y : WithMetric (g T)) :
      (g' t).scalarCurvature y = (g t).scalarCurvature y.ofWithMetric := by
    simpa only [g', f, coe_diffeomorph] using
      (g t).scalarCurvature_pullback_of_isInvertible f.contMDiff
        (fun z ↦ f.isInvertible_mfderiv (x := z) (by simp)) y
  have hinner (t : ℝ) (y : WithMetric (g T)) (v : TangentSpace I y) :
      (g' t).inner y v v = (g t).inner y.ofWithMetric v v := by
    have h := (g t).pullback_inner f f.contMDiff hf y v v
    have hh : mfderiv I I f y v = v :=
      (coe_diffeomorph (g := g T) ((∞ : ℕ∞ω) + 1)).symm ▸ mfderiv_ofWithMetric_apply y v
    calc
      _ = _ := h
      _ = (g t).inner (f y) v v := congrArg₂ (fun u w ↦ (g t).inner (f y) u w) hh hh
      _ = _ := congrArg (fun z : M ↦ (g t).inner z v v) (congrFun (coe_diffeomorph _) y)
  have hnorm (y : WithMetric (g T)) (v : TangentSpace I y) :
      ‖v‖ ^ 2 = (g T).inner y.ofWithMetric v v := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_toWithMetric (g T) y.ofWithMetric v v
  have hD := reducedDistance_le_of_kinetic_comparison (g := g') (A := c ^ 2)
    (p := e p) (q := x) hτ
    (edist_lt_top _ _) hgg Subset.rfl
    (fun s hs y ↦ (hcurv _ _).le.trans ((abs_le.mp (hR _ (hmem s hs) _)).2))
    (fun s hs y v ↦ by rw [hinner, hnorm]; exact (hmetric _ (hmem s hs) _ v).1)
  have hU := le_reducedDistance_of_kinetic_comparison (g := g') (p := e p) (q := x) hτ
    (sq_pos_of_pos hc) hslab
    (fun s hs y ↦ (abs_le.mp (hR _ (hmem s hs) _)).1.trans (hcurv _ _).ge)
    (fun s hs y v ↦ by rw [hinner, hnorm]; exact (hmetric _ (hmem s hs) _ v).2)
  have hEq : reducedDistance I g' S T (e p) x τ = reducedDistance I g S T p x.ofWithMetric τ := by
    simpa only [g', f, e, coe_diffeomorph, ofWithMetric_toWithMetric] using
      f.reducedDistance_pullback (g := g) (p := e p) (q := x) (S := S) (T := T) (τ := τ)
  have hdomain : reducedDistance I g' (Icc (T - τ) T) T (e p) x τ =
      reducedDistance I g' S T (e p) x τ := by
    rw [reducedDistance_eq_iInf_of_pos_of_subset hτ Subset.rfl,
      reducedDistance_eq_iInf_of_pos_of_subset hτ hslab]
  rw [hdomain] at hD
  rw [hEq, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm (e p) x] at hD hU
  have hsq : Real.sqrt (4 * τ) ^ 2 = 4 * τ := Real.sq_sqrt (by positivity)
  constructor
  · rw [← ereal_exp_neg_coe_add]
    apply EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hD.trans_eq ?_))
    congr 1
    -- Use the same notation for the terminal base point before comparing the radii.
    change c ^ 2 * dist x (e p) ^ 2 / (4 * τ) + B * τ / 3 =
      (dist x (e p) / (Real.sqrt (4 * τ) * c⁻¹)) ^ 2 + B * τ / 3
    rw [div_pow, mul_pow, hsq, inv_pow]
    field_simp
  · rw [show Real.exp (B * τ / 3) = Real.exp (-(-(B * τ / 3))) by rw [neg_neg],
      ← ereal_exp_neg_coe_add]
    apply EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (le_trans ?_ hU))
    apply le_of_eq
    congr 1
    rw [div_pow, mul_pow, hsq, sub_eq_add_neg]

private noncomputable def terminalGaussian (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M]
    (G : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (p : M) (τ b : ℝ) : ℝ≥0∞ :=
  let : MetricSpace (WithMetric G) := TauCeti.MetricSpace.ofRiemannianMetric I _
  ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(finrank ℝ E : ℝ) / 2)) *
    ∫⁻ x : WithMetric G, ENNReal.ofReal (Real.exp (-((dist x (toWithMetric G p) /
      (Real.sqrt (4 * τ) * b)) ^ 2))) ∂riemannianVolume I (WithMetric G)

private theorem reducedVolume_gaussian_comparison {τ c B : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - τ) T)) (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ x : M, |(g t).scalarCurvature x| ≤ B)
    (hmetric : ∀ t ∈ Icc (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v ∧
        (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v) :
    ENNReal.ofReal (c⁻¹ ^ finrank ℝ E * Real.exp (-(B * τ / 3))) *
        terminalGaussian I (g T) p τ c⁻¹ ≤ reducedVolume I g S T p τ ∧
      reducedVolume I g S T p τ ≤ ENNReal.ofReal (c ^ finrank ℝ E * Real.exp (B * τ / 3)) *
        terminalGaussian I (g T) p τ c := by
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolume I (WithMetric (g T))
  let n := finrank ℝ E
  let F (b : ℝ) (x : WithMetric (g T)) := ENNReal.ofReal (Real.exp (-((dist x
    (toWithMetric (g T) p) / (Real.sqrt (4 * τ) * b)) ^ 2)))
  have hnorm : ∀ b a : ℝ, ENNReal.ofReal a * terminalGaussian I (g T) p τ b =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) *
        ∫⁻ x, ENNReal.ofReal a * F b x ∂μ := by
    intro b a
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, terminalGaussian, mul_left_comm]
  have hD := exp_reducedDistance_comparison (p := p) hτ hc hg hslab hR hmetric
  have hstart : T - τ ∈ Icc (T - τ) T := ⟨le_rfl, sub_le_self _ hτ.le⟩
  have hVol (x : M) := relativeVolumeDensity_le_pow_of_inner_le (g T) (g (T - τ)) hc.le
    (fun v ↦ (hmetric _ hstart x v).1)
  have hVol' (x : M) := relativeVolumeDensity_le_pow_of_inner_le (g (T - τ)) (g T) hc.le
    (fun v ↦ (hmetric _ hstart x v).2)
  have hVolLow (x : M) : c⁻¹ ^ n ≤ relativeVolumeDensity (g T) (g (T - τ)) x := by
    rw [inv_pow, ← inv_relativeVolumeDensity (g (T - τ)) (g T) x]
    exact inv_le_inv₀ (pow_pos hc _) (relativeVolumeDensity_pos _ _ _) |>.mpr (hVol' x)
  rw [reducedVolume_def, lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul
    (g T) (g (T - τ)) (fun x ↦ EReal.exp (-reducedDistance I g S T p x τ))]
  rw [hnorm, hnorm]
  constructor
  · refine mul_le_mul_right ?_ _
    apply lintegral_mono
    intro x
    dsimp only
    rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hc.le) _), mul_assoc]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hVolLow _)) (hD x).1 zero_le zero_le
  · refine mul_le_mul_right ?_ _
    apply lintegral_mono
    intro x
    dsimp only
    rw [ENNReal.ofReal_mul (pow_nonneg hc.le _), mul_assoc]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hVol _)) (hD x).2 zero_le zero_le

end Comparison

section CompactSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {a T : ℝ}

private theorem exists_slab_inner_comparison (ha : a < T)
    (hg : IsSmoothMetricFamilyOn g (Icc a T)) {c : ℝ} (hc : 1 < c) :
    ∃ δ > 0, ∀ t ∈ Icc a T, T - t < δ → ∀ x (v : TangentSpace I x),
      (g t).inner x v v ≤ c ^ 2 * (g T).inner x v v ∧
      (g T).inner x v v ≤ c ^ 2 * (g t).inner x v v := by
  let V : M → Type _ := TangentSpace I
  let : RiemannianBundle V := ⟨(g T).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E V := Bundle.instIsContMDiffRiemannianBundle (g T)
  let : IsContinuousRiemannianBundle E V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let K : Set (TotalSpace E V) := {v | ‖v.snd‖ = 1}
  have hK : IsCompact K :=
    TauCeti.isCompact_setOf_norm_eq_bundle (r := fun _ ↦ 1) continuous_const
  let e : Icc a T := ⟨T, ⟨ha.le, le_rfl⟩⟩
  let q (z : Icc a T × TotalSpace E V) := (g z.1).inner z.2.proj z.2.snd z.2.snd
  have hq : Continuous q := by
    apply continuousOn_univ.mp
    exact hg.isContinuousMetricFamilyOn.continuousOn_inner_comp
      (continuous_subtypeVal.comp continuous_fst).continuousOn (fun z _ ↦ z.1.property)
      continuous_snd.continuousOn continuous_snd.continuousOn
  have hnorm (x : M) (v : V x) : (g T).inner x v v = ‖v‖ ^ 2 :=
    ((g T).inner_riemannianBundle x v v).symm.trans (real_inner_self_eq_norm_sq v)
  have hcsq : 1 < c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hinv : c⁻¹ ^ 2 < 1 := by rw [inv_pow, inv_lt_one₀ (sq_pos_of_pos hcpos)]; exact hcsq
  have hnear : ∀ᶠ t in 𝓝 e, ∀ v ∈ K, q (t, v) ∈ Ioo (c⁻¹ ^ 2) (c ^ 2) := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have h1 : q (e, v) = 1 := by
      -- The endpoint of the time subtype is the reference slice.
      change (g T).inner v.proj v.snd v.snd = 1
      rw [hnorm, show ‖v.snd‖ = 1 from hv, one_pow]
    exact (hq.tendsto (e, v)).eventually (Ioo_mem_nhds (by rwa [h1]) (by rwa [h1]))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ, hδ, fun t ht hclose x v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : V x := ‖v‖⁻¹ • v
  let z := TotalSpace.mk' E x u
  -- Unfold the sphere, time ball, and interval to use their scalar inequalities.
  have hz : z ∈ K := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
  have hdist : (⟨t, ht⟩ : Icc a T) ∈ ball e δ := by
    change |t - T| < δ
    simpa only [abs_sub_comm t T, abs_of_nonneg (sub_nonneg.mpr ht.2)] using hclose
  have hform := hδ' _ hdist z hz
  change c⁻¹ ^ 2 < (g t).inner x u u ∧ (g t).inner x u u < c ^ 2 at hform
  have hscale : (g t).inner x v v = ‖v‖ ^ 2 * (g t).inner x u u := by
    have huv : ‖v‖ • u = v := by simp [u, smul_smul, hv0.ne']
    conv_lhs => rw [← huv]
    simp [map_smul, smul_eq_mul]
    ring
  rw [hnorm, hscale]
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left hform.2.le (sq_nonneg ‖v‖)], ?_⟩
  have hlow := mul_le_mul_of_nonneg_left hform.1.le (sq_nonneg c)
  rw [← mul_pow, mul_inv_cancel₀ hcpos.ne', one_pow] at hlow
  simpa only [mul_one, mul_left_comm] using mul_le_mul_of_nonneg_left hlow (sq_nonneg ‖v‖)

variable [I.Boundaryless] [T2Space M] [PreconnectedSpace M] {S : Set ℝ}

open WithMetric Bundle.ContMDiffRiemannianMetric

private theorem tendsto_weighted_terminalGaussian (p : M) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (b ^ finrank ℝ E * Real.exp (B * τ / 3)) *
      terminalGaussian I (g T) p τ b) (𝓝[>] 0) (𝓝 ((ENNReal.ofReal b ^ finrank ℝ E) ^ 2)) := by
  let : MetricSpace (WithMetric (g T)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let μ := riemannianVolume I (WithMetric (g T))
  have hG : Tendsto (fun τ : ℝ ↦ terminalGaussian I (g T) p τ b) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal b ^ finrank ℝ E)) :=
    tendsto_normalized_gaussian μ (toWithMetric (g T) p) _
      (tendsto_riemannianVolume_ball_div_pow_nhdsGT_zero (I := I) _) hb tendsto_const_nhds
  have hc : Continuous (fun τ : ℝ ↦
      ENNReal.ofReal (b ^ finrank ℝ E * Real.exp (B * τ / 3))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, ENNReal.ofReal_pow hb.le] at h
  simpa only [pow_two] using ENNReal.Tendsto.mul h (Or.inr (by finiteness)) hG
    (Or.inr (by finiteness))

/-- On a compact preconnected boundaryless manifold, the reduced volume tends to one at the
terminal time of any nontrivial backward slab on which the metric family is smooth. -/
public theorem tendsto_reducedVolume_nhdsGT_zero (p : M) (ha : a < T) (hS : Icc a T ⊆ S)
    (hg : IsSmoothMetricFamilyOn g (Icc a T)) :
    Tendsto (reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (continuousOn_scalarCurvature_Icc g hg)
  have hB' (t : ℝ) (ht : t ∈ Icc a T) (x : M) : |(g t).scalarCurvature x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB (t, x) ⟨ht, mem_univ x⟩
  have hcmp (c : ℝ) (hc : 1 < c) : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (c⁻¹ ^ finrank ℝ E * Real.exp (-(B * τ / 3))) *
          terminalGaussian I (g T) p τ c⁻¹ ≤ reducedVolume I g S T p τ ∧
        reducedVolume I g S T p τ ≤ ENNReal.ofReal (c ^ finrank ℝ E * Real.exp (B * τ / 3)) *
          terminalGaussian I (g T) p τ c := by
    obtain ⟨δ, hδ, hmet⟩ := exists_slab_inner_comparison ha hg hc
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (lt_sub_iff_add_lt.mpr (by simpa only [zero_add] using ha))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with τ hτ hτa hτδ
    have hsub : Icc (T - τ) T ⊆ Icc a T := Icc_subset_Icc_left (by linarith)
    exact reducedVolume_gaussian_comparison hτ (zero_lt_one.trans hc) (hg.mono hsub)
      (hsub.trans hS) (fun t ht ↦ hB' t (hsub ht))
      (fun t ht ↦ hmet t (hsub ht) (by linarith [ht.1]))
  have hpow : Continuous (fun c : ℝ ↦ (ENNReal.ofReal c ^ finrank ℝ E) ^ 2) :=
    (ENNReal.continuous_pow 2).comp ((ENNReal.continuous_pow _).comp ENNReal.continuous_ofReal)
  have hf : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro l hl
    have h := hpow.continuousAt.comp (continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num))
    have hm : ∀ᶠ c : ℝ in 𝓝[>] 1, l < (ENNReal.ofReal c⁻¹ ^ finrank ℝ E) ^ 2 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply h.eventually
      simpa only [Function.comp_apply, inv_one, ENNReal.ofReal_one, one_pow] using
        (eventually_gt_nhds hl)
    obtain ⟨c, hc, hlc⟩ := (hf.and hm).exists
    have h := tendsto_weighted_terminalGaussian (g := g) (T := T) p
      (inv_pos.mpr (zero_lt_one.trans hc)) (-B)
    filter_upwards [h.eventually (eventually_gt_nhds hlc), hcmp c hc] with τ hτ hineq
    exact hτ.trans_le (by simpa only [neg_mul, neg_div] using hineq.1)
  · intro u hu
    have hm : ∀ᶠ c : ℝ in 𝓝[>] 1, (ENNReal.ofReal c ^ finrank ℝ E) ^ 2 < u := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have h := hpow.tendsto 1
      simp only [ENNReal.ofReal_one, one_pow] at h
      exact h.eventually (eventually_lt_nhds hu)
    obtain ⟨c, hc, hcu⟩ := (hf.and hm).exists
    have h := tendsto_weighted_terminalGaussian (g := g) (T := T) p (zero_lt_one.trans hc) B
    filter_upwards [h.eventually (eventually_lt_nhds hcu), hcmp c hc] with τ hτ hineq
    exact hineq.2.trans_lt hτ

end CompactSlab

end TauCeti.Manifold

/-- The reduced volume of a smooth Ricci flow on a compact preconnected boundaryless manifold
tends to one through positive backward times on an admissible terminal slab. -/
public theorem TauCeti.IsRicciFlowOn.tendsto_reducedVolume_nhdsGT_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {S : Set ℝ} {a T : ℝ} (hflow : TauCeti.IsRicciFlowOn g (Icc a T))
    (p : M) (ha : a < T) (hS : Icc a T ⊆ S) :
    Tendsto (TauCeti.Manifold.reducedVolume I g S T p) (𝓝[>] 0) (𝓝 1) :=
  TauCeti.Manifold.tendsto_reducedVolume_nhdsGT_zero p ha hS hflow.isSmoothMetricFamilyOn
