/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.PointedConvergence
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance.LocalCoverage

/-!
# Preservation of noncollapse in pointed limits

Suppose the approximating metrics are eventually `κ`-noncollapsed at scale `R`. At each
tested point and terminal time, for `0 < r` with `ENNReal.ofReal r ≤ R`, the limit satisfies
the ball-volume lower bound `κ * ENNReal.ofReal r ^ n`, where `n = Module.finrank ℝ E`
is the dimension of the model space. The result assumes a complete terminal limit slice,
comparison maps from the limit slice to the approximating slices with vanishing two-sided
tangent norm distortion, and upper curvature comparison on each smaller backward time slab.
The approximating time domains must eventually contain those smaller slabs. When these
conditions hold for every tested cylinder in the limit time domain, the limit family is
`κ`-noncollapsed on that domain at the same scale `R`.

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
  [PreconnectedSpace M]
  {A : Type*} {N : A → Type*} [∀ a, TopologicalSpace (N a)]
  [∀ a, ChartedSpace H (N a)] [∀ a, IsManifold I ∞ (N a)]
  [∀ a, T3Space (N a)]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {g' : ∀ a, ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N a → Type _)}
  {t : ℝ} {p : M} {r : ℝ} {l : Filter A}

/-- On a complete terminal limit slice, the parabolic curvature bound at radius `r` transfers
eventually to the approximants at radius `ρ` with `0 < ρ < r`. The maps from the limit to the
approximating terminal slices are eventually injective local diffeomorphisms on the closed
`r`-ball, with inverse tangent distortion at most
`r / ρ` on its interior. On the smaller backward slab, the approximant curvature norm is
eventually bounded above by the corresponding limit norm plus `ρ⁻¹ ^ 2 - r⁻¹ ^ 2`. -/
theorem eventually_parabolicCurvatureBound_of_eventually_isLocalDiffeomorphOn
    (hcomplete : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      CompleteSpace (WithMetric (g t)))
    (f : ∀ a, WithMetric (g t) → WithMetric (g' a t))
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hmaps : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      letI := fun a : A ↦ EMetricSpace.ofRiemannianMetric I (WithMetric (g' a t))
      ∀ᶠ a in l,
      IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
      InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
      ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
        ‖v‖ ≤ (r / ρ) * ‖mfderiv I I (f a) x v‖)
    (hcurv : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ball (toWithMetric (g t) p) r,
        (g' a s).riemannCurvatureNorm (f a x).ofWithMetric ≤
          (g s).riemannCurvatureNorm x.ofWithMetric + (ρ⁻¹ ^ 2 - r⁻¹ ^ 2))
    (h : ParabolicCurvatureBound g t p r) :
    ∀ᶠ a in l, ParabolicCurvatureBound (g' a) t (f a (toWithMetric (g t) p)).ofWithMetric ρ := by
  let : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : ∀ a, EMetricSpace (WithMetric (g' a t)) := fun a ↦ .ofRiemannianMetric I _
  let : CompleteSpace (WithMetric (g t)) := hcomplete
  let : ProperSpace (WithMetric (g t)) := Manifold.properSpace_of_completeSpace I
  have hr := hρ.trans hρr
  have htime : Ioc (t - ρ ^ 2) t ⊆ Ioc (t - r ^ 2) t :=
    Ioc_subset_Ioc_left (sub_le_sub_left (pow_le_pow_left₀ hρ.le hρr.le 2) _)
  filter_upwards [eventually_eball_subset_image_ball_of_norm_le_mul_norm_mfderiv
    f (toWithMetric (g t) p) hρ hr (isCompact_closedBall _ _) hmaps,
    hcurv] with a hcover herror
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
  have hbound := herror s hs x hx
  rw [hxy, ofWithMetric_toWithMetric] at hbound
  linarith only [hbound, hlim]

variable [SecondCountableTopology M] [∀ a, LindelofSpace (N a)] [NeBot l]

/-- Suppose the approximating families are eventually `κ`-noncollapsed at scale `R`, and
`0 < r` satisfies `ENNReal.ofReal r ≤ R`. On a complete terminal limit slice satisfying
the parabolic curvature test at radius `r`, the terminal ball volume is at least
`κ * ENNReal.ofReal r ^ n`, where `n = Module.finrank ℝ E`. For every distortion factor
`c > 1`, the maps from the limit to the approximating terminal slices are eventually
injective local diffeomorphisms on the closed `r`-ball with two-sided tangent norm
distortion bounded by `c` on its interior. On each smaller backward slab, the approximant
curvature norm is eventually at most the limit curvature norm plus any positive error
at corresponding points, and the approximating time domains eventually contain the slab. -/
theorem mul_pow_le_riemannianVolume_eball_of_eventually_isKappaNoncollapsedOn
    (hcomplete : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      CompleteSpace (WithMetric (g t)))
    (f : ∀ a, WithMetric (g t) → WithMetric (g' a t))
    (hr : 0 < r) {κ R : ℝ≥0∞} (hR : ENNReal.ofReal r ≤ R)
    (hmaps : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      letI := fun a : A ↦ EMetricSpace.ofRiemannianMetric I (WithMetric (g' a t))
      ∀ c : ℝ, 1 < c → ∀ᶠ a in l,
      IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
      InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
      ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
        ‖mfderiv I I (f a) x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖)
    (hcurv : letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ ε > 0, ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ball (toWithMetric (g t) p) r,
        (g' a s).riemannCurvatureNorm (f a x).ofWithMetric ≤
          (g s).riemannCurvatureNorm x.ofWithMetric + ε)
    {J : A → Set ℝ}
    (hsource : ∀ᶠ a in l, IsKappaNoncollapsedOn (g' a) (J a) κ R)
    (hslab : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ a in l, Ioc (t - ρ ^ 2) t ⊆ J a)
    (h : ParabolicCurvatureBound g t p r) :
    letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
    κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolume I (WithMetric (g t)) (eball (toWithMetric (g t) p) (ENNReal.ofReal r)) := by
  let : MetricSpace (WithMetric (g t)) := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : ∀ a, EMetricSpace (WithMetric (g' a t)) := fun a ↦ .ofRiemannianMetric I _
  let : CompleteSpace (WithMetric (g t)) := hcomplete
  have hsmall {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
      κ * ENNReal.ofReal ρ ^ Module.finrank ℝ E ≤
        riemannianVolume I (WithMetric (g t))
          (eball (toWithMetric (g t) p) (ENNReal.ofReal r)) := by
    have hmargin : 0 < ρ⁻¹ ^ 2 - r⁻¹ ^ 2 :=
      sub_pos.2 (pow_lt_pow_left₀ ((inv_lt_inv₀ hr hρ).2 hρr) (inv_nonneg.2 hr.le) (by decide))
    have htest := eventually_parabolicCurvatureBound_of_eventually_isLocalDiffeomorphOn hcomplete
      f hρ hρr
      ((hmaps (r / ρ) ((one_lt_div hρ).2 hρr)).mono fun _ ⟨hlocal, hinj, hdist⟩ ↦
        ⟨hlocal, hinj, fun x hx v ↦ (hdist x hx v).2⟩) (hcurv ρ hρ hρr _ hmargin) h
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

/-- Suppose the approximating families are eventually `κ`-noncollapsed at scale `R` on
time domains that eventually contain each smaller backward slab. If the terminal slice
of each tested cylinder in `J` is complete and the cylinder admits comparison maps from
the limit to the approximating terminal slices with vanishing two-sided tangent norm
distortion and upper curvature comparison on each smaller backward slab, then the limit
family is `κ`-noncollapsed on `J` at scale `R`. The maps may be chosen separately for
each cylinder. -/
theorem IsKappaNoncollapsedOn.of_eventually_isLocalDiffeomorphOn
    {J : Set ℝ} {J' : A → Set ℝ} {κ R : ℝ≥0∞}
    (hsource : ∀ᶠ a in l, IsKappaNoncollapsedOn (g' a) (J' a) κ R)
    (hslabs : ∀ t r : ℝ, 0 < r → Ioc (t - r ^ 2) t ⊆ J →
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ a in l, Ioc (t - ρ ^ 2) t ⊆ J' a)
    (hcomparison : ∀ (t : ℝ) (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ R →
      Ioc (t - r ^ 2) t ⊆ J → ParabolicCurvatureBound g t p r →
      letI := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric (g t))
      letI := fun a : A ↦ EMetricSpace.ofRiemannianMetric I (WithMetric (g' a t))
      CompleteSpace (WithMetric (g t)) ∧
      ∃ f : ∀ a, WithMetric (g t) → WithMetric (g' a t),
        (∀ c : ℝ, 1 < c → ∀ᶠ a in l,
          IsLocalDiffeomorphOn I I 1 (f a) (closedBall (toWithMetric (g t) p) r) ∧
          InjOn (f a) (closedBall (toWithMetric (g t) p) r) ∧
          ∀ x ∈ ball (toWithMetric (g t) p) r, ∀ v : TangentSpace I x,
            ‖mfderiv I I (f a) x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖mfderiv I I (f a) x v‖) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ ε > 0, ∀ᶠ a in l, ∀ s ∈ Ioc (t - ρ ^ 2) t,
          ∀ x ∈ ball (toWithMetric (g t) p) r,
            (g' a s).riemannCurvatureNorm (f a x).ofWithMetric ≤
              (g s).riemannCurvatureNorm x.ofWithMetric + ε)) :
    IsKappaNoncollapsedOn g J κ R := by
  apply (isKappaNoncollapsedOn_iff J κ R).2
  intro t p r hr hR hJ hcurv
  obtain ⟨hcomplete, f, hmaps, hnorm⟩ := hcomparison t p r hr hR hJ hcurv
  exact mul_pow_le_riemannianVolume_eball_of_eventually_isKappaNoncollapsedOn
    hcomplete f hr hR hmaps hnorm hsource (hslabs t r hr hJ) hcurv

end TauCeti.Manifold
