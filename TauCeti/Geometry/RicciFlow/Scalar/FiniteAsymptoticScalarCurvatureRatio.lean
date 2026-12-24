/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.RicciFlow.Scalar.QuadraticScalarCurvatureDecay
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Topology.MetricSpace.ProperSpace

/-!
# Normalization at finite positive asymptotic scalar curvature ratio

Normalize scalar curvature at centers escaping to infinity along a sequence realizing
the finite positive limit superior of scalar curvature times squared distance. The old
basepoint stays at a rescaled distance converging to the square root of that limit.
If terminal scalar curvature dominates the full curvature norm throughout the past,
the quadratic bound at infinity gives backward curvature control on small balls about
sufficiently late centers. All-scale κ-noncollapse gives the terminal volume lower bound.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 1.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {t₀ : ℝ} {p : M}

local notation "d" => (fun x y : M ↦
  ENNReal.toReal (riemannianEDist I (toWithMetric (g t₀) x) (toWithMetric (g t₀) y)))

section

variable [T2Space M]

/-- If scalar curvature times squared distance has a finite limit along an escaping family,
the scalar curvature values at those points tend to zero. -/
theorem tendsto_scalarCurvature_zero_of_tendsto_mul_dist_sq {L : Filter ι} {q : ι → M}
    {A : ℝ} (hescape : Tendsto (fun i ↦ d p (q i)) L atTop)
    (hratio : Tendsto (fun i ↦ (g t₀).scalarCurvature (q i) * d p (q i) ^ 2) L (𝓝 A)) :
    Tendsto (fun i ↦ (g t₀).scalarCurvature (q i)) L (𝓝 0) := by
  have h := hratio.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hescape)
  apply h.congr'
  filter_upwards [hescape.eventually_gt_atTop 0] with i hi
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hi.ne')

/-- After scalar normalization, the `.toReal` of the Riemannian extended distance to the
original basepoint converges to the square root of the limiting scalar curvature times
squared distance. -/
theorem tendsto_riemannianEDist_toReal_parabolicRescale_of_tendsto_mul_dist_sq
    {L : Filter ι} {q : ι → M} {A : ℝ} (hQ : ∀ i, 0 < (g t₀).scalarCurvature (q i))
    (hratio : Tendsto (fun i ↦ (g t₀).scalarCurvature (q i) * d p (q i) ^ 2) L (𝓝 A)) :
    Tendsto (fun i ↦
      (riemannianEDist I (toWithMetric (parabolicRescale g t₀ (hQ i) 0) p)
        (toWithMetric (parabolicRescale g t₀ (hQ i) 0) (q i))).toReal) L (𝓝 (Real.sqrt A)) := by
  convert hratio.sqrt using 1
  funext i
  rw [riemannianEDist_parabolicRescale_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_mul (hQ i).le,
    Real.sqrt_sq ENNReal.toReal_nonneg]

end

variable [T3Space M] [I.Boundaryless] [PreconnectedSpace M] [NoncompactSpace M]

/-- A finite positive limit superior of scalar curvature times squared distance is realized
along an escaping sequence of positive-curvature centers. Every larger constant bounds
scalar curvature times squared distance outside a ball. -/
theorem exists_scalarCurvature_mul_dist_sq_tendsto_limsup
    (hcomplete : letI : MetricSpace (WithMetric (g t₀)) :=
      TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g t₀)))
    (hc : (cocompact M).IsCoboundedUnder (· ≤ ·)
      (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2))
    (habove : (cocompact M).IsBoundedUnder (· ≤ ·)
      (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2))
    (hA : 0 < limsup (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2) (cocompact M)) :
    let A := limsup (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2) (cocompact M)
    ∃ q : ℕ → M, (∀ i, 0 < (g t₀).scalarCurvature (q i)) ∧
      Tendsto (fun i ↦ d p (q i)) atTop atTop ∧
      Tendsto (fun i ↦ (g t₀).scalarCurvature (q i) * d p (q i) ^ 2) atTop (𝓝 A) ∧
      ∀ C > A, ∃ R > 0, ∀ x, R ≤ d p x → (g t₀).scalarCurvature x * d p x ^ 2 ≤ C := by
  let g₀ := g t₀
  let : MetricSpace (WithMetric g₀) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : CompleteSpace (WithMetric g₀) := hcomplete
  let : ProperSpace (WithMetric g₀) := properSpace_of_completeSpace I
  let e := homeomorph g₀
  let F (x : M) := g₀.scalarCurvature x * d p x ^ 2
  let f (x : WithMetric g₀) := F (ofWithMetric x)
  have he : map (ofWithMetric : WithMetric g₀ → M) (cocompact (WithMetric g₀)) = cocompact M := by
    simpa only [e, coe_homeomorph] using e.map_cocompact
  let : NoncompactSpace (WithMetric g₀) := e.symm.isClosedEmbedding.noncompactSpace
  rw [← he] at hc habove
  have hc' : (cocompact (WithMetric g₀)).IsCoboundedUnder (· ≤ ·) f := by
    simpa only [Filter.IsCoboundedUnder, Filter.map_map, f, Function.comp_def] using hc
  have habove' : (cocompact (WithMetric g₀)).IsBoundedUnder (· ≤ ·) f :=
    Filter.isBoundedUnder_map_iff.mp habove
  have hlim : limsup f (cocompact (WithMetric g₀)) = limsup F (cocompact M) := by
    -- Expose composition so `limsup_comp` can match before transporting the filter.
    change limsup (F ∘ (ofWithMetric : WithMetric g₀ → M)) _ = _
    rw [limsup_comp, he]
  obtain ⟨q, hescape, hq⟩ := exists_seq_tendsto_limsup_cocompact (toWithMetric g₀ p)
    (f := f) hc' habove'
  rw [hlim] at hq
  have hposA : 0 < limsup F (cocompact M) := hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually_const_lt hposA)
  have hshift : Tendsto (fun i : ℕ ↦ i + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun i ↦ ofWithMetric (q (i + N)), fun i ↦ ?_, ?_, hq.comp hshift, ?_⟩
  · have hpos := hN (i + N) (Nat.le_add_left N i)
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  · simpa only [Function.comp_def, toWithMetric_ofWithMetric,
      IsRiemannianManifold.dist_eq_toReal_riemannianEDist I] using hescape.comp hshift
  · intro C hC
    have hFC : limsup F (cocompact M) < C := hC
    have hevent := eventually_lt_of_limsup_lt (f := cocompact (WithMetric g₀))
      (u := f) (hlim.trans_lt hFC) habove'
    rw [← comap_dist_left_atTop_eq_cocompact (toWithMetric g₀ p)] at hevent
    obtain ⟨R, hR, htail⟩ :=
      ((atTop_basis' (1 : ℝ)).comap (dist (toWithMetric g₀ p))).eventually_iff.mp hevent
    exact ⟨R, zero_lt_one.trans_le hR, fun x hx ↦ (htail (x := toWithMetric g₀ x) hx).le⟩

private theorem exists_annular_radius {A : ℝ} (hA : 0 < A) :
    ∃ b ρ : ℝ, 0 < b ∧ 0 < ρ ∧ b + ρ < Real.sqrt A ∧
      2 * A / b ^ 2 ≤ (ρ⁻¹) ^ 2 := by
  let b := Real.sqrt A / 4
  let ρ := min b (1 / 8)
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr hA) (by norm_num)
  have hρ : 0 < ρ := lt_min hb (by norm_num)
  have hmargin : b + ρ < Real.sqrt A := by
    have hρb : ρ ≤ b := min_le_left _ _
    dsimp [b] at hb hρb ⊢
    linarith
  refine ⟨b, ρ, hb, hρ, hmargin, ?_⟩
  have ht : 2 * A / b ^ 2 = 32 := by
    apply (div_eq_iff (pow_ne_zero 2 hb.ne')).2
    simp only [b, div_pow, Real.sq_sqrt hA.le]
    ring
  have h8 : (8 : ℝ) ≤ ρ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 8) hρ]
    simpa only [ρ, one_div] using (min_le_right b (1 / 8))
  rw [ht]
  exact (by norm_num : (32 : ℝ) ≤ 8 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h8 2)

variable [LindelofSpace M]

/-- At a finite positive asymptotic scalar curvature ratio, there is a fixed positive radius
at sufficiently late normalized centers. Domination by terminal scalar curvature gives
curvature control throughout the past, and all-scale κ-noncollapse gives a terminal ball
volume bound. The `.toReal` of the rescaled extended distance to the original basepoint
tends to the square root of the ratio. -/
theorem exists_parabolicRescale_curvature_and_volume_bounds_of_pos_limsup_mul_dist_sq
    (hcomplete : letI : MetricSpace (WithMetric (g t₀)) :=
      TauCeti.MetricSpace.ofRiemannianMetric I _
      CompleteSpace (WithMetric (g t₀)))
    (habove : (cocompact M).IsBoundedUnder (· ≤ ·)
      (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2))
    (hA : 0 < limsup (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2) (cocompact M))
    (hbound : ∀ t ≤ t₀, ∀ x, (g t).riemannCurvatureNorm x ≤ (g t₀).scalarCurvature x)
    {κ : ℝ≥0∞} (hκ : IsKappaNoncollapsedOn g (Iic t₀) κ ⊤) :
    let A := limsup (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2) (cocompact M)
    ∃ (q : ℕ → M) (hQ : ∀ i, 0 < (g t₀).scalarCurvature (q i)) (ρ : ℝ), 0 < ρ ∧
      let G i := parabolicRescale g t₀ (hQ i)
      Tendsto (fun i ↦ d p (q i)) atTop atTop ∧
      Tendsto (fun i ↦ (g t₀).scalarCurvature (q i)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ (riemannianEDist I (toWithMetric (G i 0) p)
        (toWithMetric (G i 0) (q i))).toReal) atTop (𝓝 (Real.sqrt A)) ∧
      (∀ i, (G i 0).scalarCurvature (q i) = 1) ∧
      ∀ᶠ i in atTop,
        letI : EMetricSpace (WithMetric (G i 0)) := .ofRiemannianMetric I _
        (∀ s ≤ 0, ∀ y : M,
          riemannianEDist I (toWithMetric (G i 0) (q i)) (toWithMetric (G i 0) y) <
            ENNReal.ofReal ρ → (G i s).riemannCurvatureNorm y ≤ ρ⁻¹ ^ 2) ∧
        κ * ENNReal.ofReal ρ ^ Module.finrank ℝ E ≤ riemannianVolume I _
          (Metric.eball (toWithMetric (G i 0) (q i)) (ENNReal.ofReal ρ)) := by
  have hbelow : (cocompact M).IsBoundedUnder (· ≥ ·)
      (fun x ↦ (g t₀).scalarCurvature x * d p x ^ 2) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x ↦
      mul_nonneg (((g t₀).riemannCurvatureNorm_nonneg x).trans (hbound t₀ le_rfl x))
        (sq_nonneg _))
  obtain ⟨q, hQ, hescape, hratio, htail⟩ :=
    exists_scalarCurvature_mul_dist_sq_tendsto_limsup hcomplete hbelow.isCobounded_le habove hA
  obtain ⟨b, ρ, hb, hρ, hmargin, htest⟩ := exists_annular_radius hA
  obtain ⟨R, _, hdecay⟩ := htail _ (lt_two_mul_self hA)
  have hzero := tendsto_scalarCurvature_zero_of_tendsto_mul_dist_sq hescape hratio
  have hdist := tendsto_riemannianEDist_toReal_parabolicRescale_of_tendsto_mul_dist_sq hQ hratio
  refine ⟨q, hQ, ρ, hρ, hescape, hzero, hdist, fun i ↦ ?_, ?_⟩
  · rw [scalarCurvature_parabolicRescale, zero_div, add_zero, inv_mul_cancel₀ (hQ i).ne']
  · filter_upwards [eventually_exterior_curvature_and_volume_bounds_of_quadratic_decay
      hQ hzero hdecay hbound hκ hb hρ, hdist.eventually_const_lt hmargin] with i hi hdi
    obtain ⟨hc, hv⟩ := hi (q i) hdi.le
    exact ⟨fun s hs y hy ↦ (hc s hs y hy).trans htest, hv ρ hρ le_rfl htest⟩

end TauCeti.Manifold
