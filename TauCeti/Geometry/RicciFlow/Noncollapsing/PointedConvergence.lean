/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.PointedConvergence
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance.LocalCoverage
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ProperSpace

/-!
# Preservation of noncollapse in pointed limits

At a fixed terminal time, local embeddings with small tangent norm distortion cover the
actual balls of the approximating metrics. Curvature comparison and source time-domain coverage
on each smaller backward slab transfer the curvature test to that radius. Ball-volume
convergence and a limit of increasing radii then preserve the original noncollapse constant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.64.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [PreconnectedSpace M] [SecondCountableTopology M]
  {A : Type*} {N : A → Type*} [∀ a, TopologicalSpace (N a)]
  [∀ a, ChartedSpace H (N a)] [∀ a, IsManifold I ∞ (N a)]
  [∀ a, T3Space (N a)] [∀ a, LindelofSpace (N a)]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {g' : ∀ a, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N a → Type _)}
  {t : ℝ} {p : M} {r : ℝ} {l : Filter A}

/-- The intrinsic distance of the limit terminal metric, as an ordinary metric. -/
local instance terminalMetric : MetricSpace (WithMetric (g t)) :=
  TauCeti.MetricSpace.ofRiemannianMetric I _

/-- The intrinsic extended distance of each approximating terminal metric. -/
local instance sourceTerminalMetric (a : A) : EMetricSpace (WithMetric (g' a t)) :=
  .ofRiemannianMetric I _

omit [SecondCountableTopology M] [∀ a, LindelofSpace (N a)] in
private theorem eventually_sourceBall_subset_image_ball
    (hcomplete : CompleteSpace (WithMetric (g t)))
    (f : ∀ a, WithMetric (g t) → WithMetric (g' a t))
    {ρ b : ℝ} (hρ : 0 < ρ) (hρb : ρ < b)
    (hmaps : ∀ c : ℝ, 1 < c → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) b) ∧
      InjOn (f a) (closedBall (toWithMetric (g t) p) b) ∧
      ∀ x ∈ ball (toWithMetric (g t) p) b, ∀ v : TangentSpace I x,
        ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖) :
    ∀ᶠ a in l, eball (f a (toWithMetric (g t) p)) (ENNReal.ofReal ρ) ⊆
      f a '' ball (toWithMetric (g t) p) b := by
  let : CompleteSpace (WithMetric (g t)) := hcomplete
  let : ProperSpace (WithMetric (g t)) := properSpace_of_completeSpace I
  let C : ℝ≥0 := ⟨b / ρ, (div_pos (hρ.trans hρb) hρ).le⟩
  have hC : 1 < (C : ℝ) := (one_lt_div hρ).2 hρb
  have hC₀ : C ≠ 0 := NNReal.coe_ne_zero.1 (zero_lt_one.trans hC).ne'
  have hmul : (C : ℝ) * ρ = b := div_mul_cancel₀ _ hρ.ne'
  have hscale : (C : ℝ≥0∞) * ENNReal.ofReal ρ = ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, hmul]
  filter_upwards [hmaps C hC] with a ⟨hf, hinj, hbound⟩
  have hcover := IsLocalDiffeomorphOn.eball_subset_image_eball_of_norm_le_mul_norm_mfderiv
    (f := f a) (p := toWithMetric (g t) p)
    (R := ENNReal.ofReal b) (r := ENNReal.ofReal ρ) (C := C)
    (by simpa only [closedEBall_ofReal (hρ.trans hρb).le] using hf)
    (by simpa only [closedEBall_ofReal (hρ.trans hρb).le] using hinj) hC₀
    (by rw [closedEBall_ofReal (hρ.trans hρb).le]; exact isCompact_closedBall _ _)
    hscale.le (by simpa only [eball_ofReal] using hbound)
  simpa only [eball_ofReal] using hcover

omit [∀ a, LindelofSpace (N a)] in
/-- Uniform curvature comparison on a terminal ball over a smaller backward time slab
transfers the parabolic curvature test to the approximating metrics at the smaller radius. -/
theorem eventually_parabolicCurvatureBound_of_pointedComparison
    (hcomplete : CompleteSpace (WithMetric (g t)))
    (f : ∀ a, WithMetric (g t) → WithMetric (g' a t))
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hmaps : ∀ c : ℝ, 1 < c → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
      InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
      ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
        ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖)
    (hcurv : ∀ ε > 0, ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ball (toWithMetric (g t) p) r,
        |(g' a s).riemannCurvatureNorm (f a x).ofWithMetric -
          (g s).riemannCurvatureNorm x.ofWithMetric| ≤ ε)
    (h : ParabolicCurvatureBound g t p r) :
    ∀ᶠ a in l, ParabolicCurvatureBound (g' a) t (f a (toWithMetric (g t) p)).ofWithMetric ρ := by
  have hr := hρ.trans hρr
  have htime : Ioc (t - ρ ^ 2) t ⊆ Ioc (t - r ^ 2) t :=
    Ioc_subset_Ioc_left (sub_le_sub_left (pow_le_pow_left₀ hρ.le hρr.le 2) _)
  have hmargin : 0 < ρ⁻¹ ^ 2 - r⁻¹ ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ ((inv_lt_inv₀ hr hρ).2 hρr) (inv_nonneg.2 hr.le) (by decide))
  filter_upwards [eventually_sourceBall_subset_image_ball hcomplete f hρ hρr hmaps,
    hcurv _ hmargin] with a hcover herror
  apply (parabolicCurvatureBound_iff _ _ _).2
  intro s hs y hy
  have hy' : toWithMetric (g' a t) y ∈
      eball (f a (toWithMetric (g t) p)) (ENNReal.ofReal ρ) := by
    simpa only [mem_eball, IsRiemannianManifold.out (I := I),
      toWithMetric_ofWithMetric] using hy
  obtain ⟨x, hx, hxy⟩ := hcover hy'
  have hx' : riemannianEDist I (toWithMetric (g t) x.ofWithMetric) (toWithMetric (g t) p) <
      ENNReal.ofReal r := by
    rw [← eball_ofReal] at hx
    simpa only [mem_eball, IsRiemannianManifold.out (I := I),
      toWithMetric_ofWithMetric] using hx
  have hs' := htime hs
  have hlim := (parabolicCurvatureBound_iff t p r).1 h s hs' x.ofWithMetric hx'
  have hdiff := (le_abs_self _).trans (herror s hs x hx)
  rw [hxy, ofWithMetric_toWithMetric] at hdiff
  linarith only [hdiff, hlim]

variable [NeBot l]

/-- At a fixed point and terminal time, noncollapse passes to the limit with the
same constant whenever the source test is available on every smaller backward cylinder. -/
theorem le_ballVolume_of_eventually_isKappaNoncollapsedOn
    (hcomplete : CompleteSpace (WithMetric (g t)))
    (f : ∀ a, WithMetric (g t) → WithMetric (g' a t))
    (hr : 0 < r) {κ R : ℝ≥0∞} (hR : ENNReal.ofReal r ≤ R)
    (hmaps : ∀ c : ℝ, 1 < c → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
      InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
      ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
        ‖mfderiv I I (f a) x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖)
    (hcurv : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ ε > 0, ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ball (toWithMetric (g t) p) r,
        |(g' a s).riemannCurvatureNorm (f a x).ofWithMetric -
          (g s).riemannCurvatureNorm x.ofWithMetric| ≤ ε)
    {J : A → Set ℝ}
    (hsource : ∀ᶠ a in l, IsKappaNoncollapsedOn (g' a) (J a) κ R)
    (hslab : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ a in l, Ioc (t - ρ ^ 2) t ⊆ J a)
    (h : ParabolicCurvatureBound g t p r) :
    κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolume I (WithMetric (g t)) (eball (toWithMetric (g t) p) (ENNReal.ofReal r)) := by
  let : CompleteSpace (WithMetric (g t)) := hcomplete
  have hsmall {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
      κ * ENNReal.ofReal ρ ^ Module.finrank ℝ E ≤
        riemannianVolume I (WithMetric (g t))
          (eball (toWithMetric (g t) p) (ENNReal.ofReal r)) := by
    have htest := eventually_parabolicCurvatureBound_of_pointedComparison hcomplete f hρ hρr
      (fun c hc ↦ (hmaps c hc).mono fun _ ⟨hlocal, hinj, hdist⟩ ↦
        ⟨hlocal, hinj, fun x hx v ↦ (hdist x hx v).2⟩) (hcurv ρ hρ hρr) h
    have hvol : ∀ᶠ a in l, κ * ENNReal.ofReal ρ ^ Module.finrank ℝ E ≤
        riemannianVolume I (WithMetric (g' a t)) (eball (f a (toWithMetric (g t) p))
          (ENNReal.ofReal ρ)) := by
      filter_upwards [htest, hsource, hslab ρ hρ hρr] with a ha hnoncollapse htime
      have hρR := (ENNReal.ofReal_le_ofReal hρr.le).trans hR
      simpa only [toWithMetric_ofWithMetric] using
        ((isKappaNoncollapsedOn_iff (J a) κ R).1 hnoncollapse t
          (f a (toWithMetric (g t) p)).ofWithMetric ρ hρ hρR htime ha)
    have hlim := tendsto_riemannianVolume_eball_of_eventually_norm_mfderiv
      f (toWithMetric (g t) p) hρ hρr hmaps
    exact (ge_of_tendsto hlim hvol).trans
      (MeasureTheory.measure_mono (eball_subset_eball (ENNReal.ofReal_le_ofReal hρr.le)))
  have hleft : Tendsto (fun ρ : ℝ ↦ κ * ENNReal.ofReal ρ ^ Module.finrank ℝ E)
      (𝓝[<] r) (𝓝 (κ * ENNReal.ofReal r ^ Module.finrank ℝ E)) := by
    have hp : ENNReal.ofReal r ^ Module.finrank ℝ E ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne'
    have hpowers : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ρ ^ Module.finrank ℝ E)
        (𝓝[<] r) (𝓝 (ENNReal.ofReal r ^ Module.finrank ℝ E)) :=
      ((ENNReal.continuous_pow (Module.finrank ℝ E)).comp ENNReal.continuous_ofReal
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.const_mul hpowers (Or.inl hp)
  apply le_of_tendsto hleft
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr hρ
  exact hsmall hρ hρr

/-- A metric family is noncollapsed with the original constant and scale if each tested
backward cylinder admits terminal comparison maps and eventual curvature comparison and source
coverage on each smaller-radius time slab. The maps may be chosen separately for each cylinder. -/
theorem isKappaNoncollapsedOn_of_pointedComparison
    {J : Set ℝ} {J' : A → Set ℝ} {κ R : ℝ≥0∞}
    (hsource : ∀ᶠ a in l, IsKappaNoncollapsedOn (g' a) (J' a) κ R)
    (hslabs : ∀ t r : ℝ, 0 < r → Ioc (t - r ^ 2) t ⊆ J →
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ a in l, Ioc (t - ρ ^ 2) t ⊆ J' a)
    (hcomplete : ∀ t ∈ J, CompleteSpace (WithMetric (g t)))
    (hcomparison : ∀ (t : ℝ) (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ R →
      Ioc (t - r ^ 2) t ⊆ J → ParabolicCurvatureBound g t p r →
      ∃ f : ∀ a, WithMetric (g t) → WithMetric (g' a t),
        (∀ c : ℝ, 1 < c → ∀ᶠ a in l,
          IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
          InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
          ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
            ‖mfderiv I I (f a) x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ ε > 0, ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
          ∀ x ∈ ball (toWithMetric (g t) p) r,
            |(g' a s).riemannCurvatureNorm (f a x).ofWithMetric -
              (g s).riemannCurvatureNorm x.ofWithMetric| ≤ ε)) :
    IsKappaNoncollapsedOn g J κ R := by
  apply (isKappaNoncollapsedOn_iff J κ R).2
  intro t p r hr hR hJ hcurv
  have ht : t ∈ J := hJ ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl⟩
  obtain ⟨f, hmaps, hnorm⟩ := hcomparison t p r hr hR hJ hcurv
  exact le_ballVolume_of_eventually_isKappaNoncollapsedOn (hcomplete t ht) f hr hR hmaps hnorm
    hsource (hslabs t r hr hJ) hcurv

end TauCeti.Manifold
