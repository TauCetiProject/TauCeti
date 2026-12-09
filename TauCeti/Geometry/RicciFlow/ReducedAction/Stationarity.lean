/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
import TauCeti.Analysis.Calculus.BumpFunction.IntervalIntegral
import TauCeti.Geometry.Manifold.MFDeriv.Chart.SmoothVariation

/-!
# Stationary reduced actions and the intrinsic Euler equation

A `Cⁿ` curve is stationary for the regularized reduced action when the action has derivative zero
along every actual `Cⁿ` variation with fixed endpoints. When `n ≥ 2`, joint `C¹` regularity of
the metric and scalar curvature and the contracted Ricci identity along each variation yield the
weak Euler characterization, including on manifolds with boundary. On a boundaryless manifold
the all-direction Ricci identity gives the pointwise characterization
`g(V, D_s α') + 4s Ric(V, α') - 2s² dScal(V) = 0` at every interior time
`s ∈ uIoo a b` and for every tangent vector `V` at `γ s`.
The Ricci identity specifies the time derivative of the metric paired with the test direction
and the curve velocity.

The converse variational argument constructs chart bump variations. Continuity of the pairing
is obtained from the moving-metric integration-by-parts calculation, so no regularity of an
unspecified Euler source is assumed. Square-root transport of stationarity to the backward
action holds for `n ≥ 1` and nonnegative ordered square times, including zero. For `n ≥ 2`,
joint `C¹` regularity of the metric and scalar curvature gives stationarity of `Cⁿ` minimizers
among `Cⁿ` curves, including on manifolds with boundary. The intrinsic equation then follows
on a boundaryless manifold with the all-direction contracted Ricci identity.

The localization by chart bump variations adapts
`TauCeti.Manifold.IsEnergyCritical.isGeodesicCurveOn`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 6.4 and equation 6.5.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

open Bundle CovariantDerivative Filter Metric MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {a b T : ℝ} {n : ℕ∞}

variable (I) in
/-- A `C^n` curve is stationary for the regularized reduced action when every actual `C^n`
variation with fixed endpoints has action derivative zero. Regularity of the central curve is
included, since a nonsmooth curve may admit no such variations. -/
structure IsRegularizedReducedActionStationary (n : ℕ∞)
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- The central curve is `C^n` along the compact parameter interval. -/
  contMDiffAt : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s
  /-- The derivative of the actual action vanishes along every fixed-endpoint variation. -/
  hasDerivAt : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b) 0 0

/-- Regularized stationarity consists of central-curve regularity and zero action derivative
along every fixed-endpoint variation. -/
theorem isRegularizedReducedActionStationary_def :
    IsRegularizedReducedActionStationary I n g T γ a b ↔
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s) ∧
      (∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
        HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b) 0 0) :=
  ⟨fun h ↦ ⟨h.contMDiffAt, h.hasDerivAt⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable
  (hg : ∀ s ∈ uIcc a b,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (T - s ^ 2, γ s))
  (hR : ∀ s ∈ uIcc a b,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, γ s))
  (hflow : ∀ s ∈ uIcc a b, ∀ V : TangentSpace I (γ s),
    HasDerivAt (fun r ↦ (g r).inner (γ s) V (curveVelocity I γ s))
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor (γ s) V (curveVelocity I γ s))) (T - s ^ 2))

include hg hR in
/-- Along any actual fixed-endpoint variation of a stationary curve, the intrinsic Euler pairing
has zero integral and is continuous. Both conclusions follow from the first variation. -/
private theorem integral_regularizedReducedEulerCovector_eq_zero_and_continuousOn
    (h : IsRegularizedReducedActionStationary I n g T γ a b) (hn : 2 ≤ n)
    {F : ℝ → ℝ → M} (hF0 : F 0 = γ) (hF : IsFixedEndpointVariation I n F a b)
    (hflowF : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    (∫ s in a..b, regularizedReducedEulerCovector I g T γ s (variationField I F s)) = 0 ∧
      ContinuousOn (fun s ↦ regularizedReducedEulerCovector I g T γ s
        (variationField I F s)) (uIcc a b) := by
  subst hF0
  have hF₂ := hF.of_le (WithTop.coe_le_coe.mpr hn)
  constructor
  · have hd := hF₂.hasDerivAt_regularizedReducedAction hg hR hflowF
    have hz := hd.unique (h.hasDerivAt rfl hF)
    simpa only [neg_eq_zero] using hz
  · exact continuousOn_regularizedReducedEulerCovector_variationField hF₂.contMDiffAt hg hR hflowF

include hg hR in
/-- Under joint `C¹` regularity of the metric and scalar curvature and the contracted Ricci
identity in the supplied variation direction, stationarity implies that its weak Euler pairing
integrates to zero. This applies on manifolds with boundary. -/
theorem IsRegularizedReducedActionStationary.integral_regularizedReducedEulerCovector_eq_zero
    (h : IsRegularizedReducedActionStationary I n g T γ a b) (hn : 2 ≤ n)
    {F : ℝ → ℝ → M} (hF0 : F 0 = γ) (hF : IsFixedEndpointVariation I n F a b)
    (hflowF : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    (∫ s in a..b, regularizedReducedEulerCovector I g T γ s (variationField I F s)) = 0 :=
  (integral_regularizedReducedEulerCovector_eq_zero_and_continuousOn hg hR h hn hF0 hF hflowF).1

include hg hR in
/-- With joint `C¹` regularity and the contracted Ricci identity along each supplied variation,
a `Cⁿ` curve (`n ≥ 2`) is stationary exactly when all its actual fixed-endpoint variations
have zero weak Euler pairing integral. This applies on manifolds with boundary. -/
theorem isRegularizedReducedActionStationary_iff_integral_regularizedReducedEulerCovector_eq_zero
    (hn : 2 ≤ n) (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hflowV : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
      ∀ s ∈ uIcc a b,
        HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
          (curveVelocity I (F 0) s))
          (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
            ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
            (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
              (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    IsRegularizedReducedActionStationary I n g T γ a b ↔
      ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
        (∫ s in a..b, regularizedReducedEulerCovector I g T γ s (variationField I F s)) = 0 := by
  constructor
  · intro h F hF0 hF
    exact h.integral_regularizedReducedEulerCovector_eq_zero hg hR hn hF0 hF (hflowV hF0 hF)
  · intro h
    refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
    obtain rfl := hF0
    have hd := (hF.of_le (WithTop.coe_le_coe.mpr hn)).hasDerivAt_regularizedReducedAction
      hg hR (hflowV rfl hF)
    simpa only [h rfl hF, neg_zero] using hd

variable {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

/-- A chart bump variation tests the intrinsic Euler covector on the corresponding coordinate
vector field, multiplied by its scalar profile. -/
private theorem regularizedReducedEulerCovector_variationField_chartVariation [I.Boundaryless]
    (hJ : ∀ s ∈ J, γ s ∈ (extChartAt I x₀).source)
    (hφJ : Function.support φ ⊆ J) (s : ℝ) :
    regularizedReducedEulerCovector I g T γ s
        (variationField I (chartVariation I γ x₀ J φ e) s) =
      φ s * regularizedReducedEulerCovector I g T γ s
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ s) e) := by
  rw [variationField_chartVariation_of_support_subset hJ hφJ, map_smul, smul_eq_mul]

include hg hR hflow in
/-- The actual chart variations of a stationary reduced action give all localized scalar tests
of its native Euler covector, together with continuity of those tests. -/
private theorem integral_mul_regularizedReducedEulerCovector_eq_zero
    [I.Boundaryless] (h : IsRegularizedReducedActionStationary I n g T γ a b) (hn : 2 ≤ n)
    (hJo : IsOpen J) (hJab : J ⊆ uIoo a b)
    (hJ : ∀ s ∈ J, γ s ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ)
    (hφJ : tsupport φ ⊆ J) (e : E) :
    (∫ s in a..b, φ s * regularizedReducedEulerCovector I g T γ s
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ s) e)) = 0 ∧
      ContinuousOn (fun s ↦ φ s * regularizedReducedEulerCovector I g T γ s
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ s) e)) (uIcc a b) := by
  have hF : IsFixedEndpointVariation I n (chartVariation I γ x₀ J φ e) a b :=
    isFixedEndpointVariation_chartVariation hJo hJab hJ hφ hφJ h.contMDiffAt
  have hpt := regularizedReducedEulerCovector_variationField_chartVariation (g := g) (T := T)
    (e := e) hJ ((subset_tsupport φ).trans hφJ)
  have hF0 := chartVariation_zero (φ := φ) (e := e) hJ
  have hflowF (F : ℝ → ℝ → M) (hF0 : F 0 = γ) : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2) := by
    subst hF0
    exact fun s hs ↦ hflow s hs (variationField I F s)
  simpa only [hpt] using
    integral_regularizedReducedEulerCovector_eq_zero_and_continuousOn hg hR h hn hF0 hF
      (hflowF _ hF0)

include hg hR hflow in
/-- Under joint `C¹` regularity and the all-direction contracted Ricci identity, stationarity
under `Cⁿ` fixed-endpoint variations (`n ≥ 2`) forces the pointwise intrinsic reduced Euler
equation throughout the interval interior on a boundaryless manifold. -/
theorem IsRegularizedReducedActionStationary.regularizedReducedEulerCovector_eq_zero
    [I.Boundaryless]
    (h : IsRegularizedReducedActionStationary I n g T γ a b) (hn : 2 ≤ n) :
    ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0 := by
  intro s₀ hs₀
  ext W
  rw [LinearMap.zero_apply]
  refine eq_zero_of_intervalIntegral_chartBump_mul_eq_zero (I := I)
    (fun s v ↦ regularizedReducedEulerCovector I g T γ s v) hs₀
    (h.contMDiffAt s₀ (uIoo_subset_uIcc_self hs₀)).continuousAt ?_ W
  intro δ hJab hJ c φ hφ e
  exact integral_mul_regularizedReducedEulerCovector_eq_zero hg hR hflow h hn isOpen_ball hJab hJ
    φ.contDiff hφ e

include hg hR in
/-- Under joint `C¹` regularity and the Ricci identity in each variation direction, a `Cⁿ` curve
(`n ≥ 2`) satisfying the intrinsic Euler equation is stationary for the regularized reduced
action. This implication permits manifolds with boundary. -/
theorem isRegularizedReducedActionStationary_of_regularizedReducedEulerCovector_eq_zero
    (hflowV : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
      ∀ s ∈ uIcc a b,
        HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
          (curveVelocity I (F 0) s))
          (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
            ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
            (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
              (curveVelocity I (F 0) s))) (T - s ^ 2))
    (hn : 2 ≤ n) (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hEL : ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0) :
    IsRegularizedReducedActionStationary I n g T γ a b := by
  refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
  subst hF0
  have hpair := hflowV rfl hF
  refine ((hF.of_le (WithTop.coe_le_coe.mpr hn)).hasDerivAt_regularizedReducedAction
    hg hR hpair).congr_deriv ?_
  have hz : (∫ s in a..b, regularizedReducedEulerCovector I g T (F 0) s
      (variationField I F s)) = 0 := by
    refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [hEL s hs, LinearMap.zero_apply]
  simpa only [neg_eq_zero] using hz

include hg hR hflow in
/-- Under joint `C¹` regularity and the all-direction contracted Ricci identity on a boundaryless
manifold, a `Cⁿ` curve (`n ≥ 2`) is stationary for the regularized reduced action exactly when
the intrinsic Euler covector vanishes throughout the interval interior. -/
theorem isRegularizedReducedActionStationary_iff_regularizedReducedEulerCovector_eq_zero
    [I.Boundaryless]
    (hn : 2 ≤ n) (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s) :
    IsRegularizedReducedActionStationary I n g T γ a b ↔
      ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0 :=
  ⟨fun h ↦ h.regularizedReducedEulerCovector_eq_zero hg hR hflow hn,
    isRegularizedReducedActionStationary_of_regularizedReducedEulerCovector_eq_zero hg hR
      (fun {F} hF0 _ s hs ↦ by
        subst γ
        exact hflow s hs (variationField I F s)) hn hγ⟩

/-- For nonnegative ordered square times, stationarity of the regularized action is equivalent
to stationarity of the actual backward action along the square-root-reparametrized variations.
The endpoint at square time zero is allowed. -/
theorem isRegularizedReducedActionStationary_iff_backwardReducedAction_comp_sqrt_stationary
    (ha : 0 ≤ a) (hab : a ≤ b) (hn : 1 ≤ n)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s) :
    IsRegularizedReducedActionStationary I n g T γ a b ↔
      ∀ (F : ℝ → ℝ → M), F 0 = γ → IsFixedEndpointVariation I n F a b →
        HasDerivAt (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt)
          (a ^ 2) (b ^ 2)) 0 0 := by
  have heq (F : ℝ → ℝ → M) (hF : IsFixedEndpointVariation I n F a b) :
      (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt) (a ^ 2) (b ^ 2)) =ᶠ[𝓝 0]
        fun u ↦ regularizedReducedAction I g T (F u) a b := by
    exact eventuallyEq_backwardReducedAction_comp_sqrt ha hab
      (fun s hs ↦ (hF.contMDiffAt s hs).of_le (WithTop.coe_le_coe.mpr hn))
  constructor
  · intro h F hF0 hF
    exact (h.hasDerivAt hF0 hF).congr_of_eventuallyEq (heq F hF)
  · intro h
    exact ⟨hγ, fun {F} hF0 hF ↦
      (h F hF0 hF).congr_of_eventuallyEq (heq F hF).symm⟩

include hg hR hflow in
/-- Under joint `C¹` regularity and the all-direction contracted Ricci identity, the backward
action is stationary under `Cⁿ` fixed-endpoint variations of the square-time curve (`n ≥ 2`)
exactly when the intrinsic Euler covector vanishes in the interval interior. The manifold is
boundaryless and the square times are nonnegative and ordered, with zero allowed. -/
theorem backwardReducedAction_comp_sqrt_stationary_iff_regularizedReducedEulerCovector_eq_zero
    [I.Boundaryless]
    (ha : 0 ≤ a) (hab : a ≤ b) (hn : 2 ≤ n)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s) :
    (∀ (F : ℝ → ℝ → M), F 0 = γ → IsFixedEndpointVariation I n F a b →
      HasDerivAt (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt)
        (a ^ 2) (b ^ 2)) 0 0) ↔
      ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0 := by
  rw [← isRegularizedReducedActionStationary_iff_backwardReducedAction_comp_sqrt_stationary ha hab
    (one_le_two.trans hn) hγ]
  exact isRegularizedReducedActionStationary_iff_regularizedReducedEulerCovector_eq_zero
    hg hR hflow hn hγ

include hg hR in
/-- At a smooth minimizer, each smooth localization of a variation field has zero Euler
pairing integral. The localized representative has smooth nearby slices. -/
private theorem integral_mul_eulerPairing_eq_zero_of_smooth_minimizing
    {F : ℝ → ℝ → M} (hF0 : F 0 = γ) (hF : IsFixedEndpointVariation I ∞ F a b)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α s) → α a = γ a → α b = γ b →
      regularizedReducedAction I g T γ a b ≤ regularizedReducedAction I g T α a b)
    {K : Set ℝ} (hJo : IsOpen J) (hK : IsCompact K) (hJK : J ⊆ K) (hKab : K ⊆ uIoo a b)
    (hchart : ∀ s ∈ K, γ s ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ ∞ φ)
    (hφJ : tsupport φ ⊆ J) :
    (∫ s in a..b, φ s * regularizedReducedMetricEulerPairing I g T γ s (variationField I F s)) =
      0 := by
  subst hF0
  obtain ⟨G, hG0, hG, hsmooth, hV⟩ :=
    hF.exists_localized_smooth_slices hJo hK hJK hKab hchart hφ hφJ
  have hlocal : IsLocalMin (fun u ↦ regularizedReducedAction I g T (G u) a b) 0 := by
    filter_upwards [hsmooth, hG.eventually_apply_left, hG.eventually_apply_right]
      with u hu ha hb
    simpa only [hG0] using hmin (G u) hu (ha.trans (congrFun hG0 a)) (hb.trans (congrFun hG0 b))
  have hd := (hG.of_le (m := 2) (by simp)).hasDerivAt_regularizedReducedAction_metricPairing
    (g := g) (T := T) (by simpa only [hG0] using hg) (by simpa only [hG0] using hR)
  have hzero := neg_eq_zero.mp (hlocal.hasDerivAt_eq_zero hd)
  refine (intervalIntegral.integral_congr_uIoo ?_).trans hzero
  intro s hs
  simp only [hV s (uIoo_subset_uIcc_self hs)]
  have hcentral := congrArg
    (fun β ↦ regularizedReducedMetricEulerPairing I g T β s (φ s • variationField I F s)) hG0
  rw [hcentral, regularizedReducedMetricEulerPairing_smul]

include hg hR in
/-- The interior pairing of a smooth minimizing curve with any smooth variation field
vanishes by testing against bumps in a chart about each interior point. -/
private theorem eulerPairing_eq_zero_of_smooth_minimizing
    {F : ℝ → ℝ → M} (hF0 : F 0 = γ) (hF : IsFixedEndpointVariation I ∞ F a b)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α s) → α a = γ a → α b = γ b →
      regularizedReducedAction I g T γ a b ≤ regularizedReducedAction I g T α a b)
    {s₀ : ℝ} (hs₀ : s₀ ∈ uIoo a b) :
    regularizedReducedMetricEulerPairing I g T γ s₀ (variationField I F s₀) = 0 := by
  subst hF0
  let f := fun s ↦ regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s)
  have hc : ContinuousOn f (uIcc a b) :=
    continuousOn_regularizedReducedMetricEulerPairing_variationField
      (hF.of_le (m := 2) (by simp)).contMDiffAt hg hR
  have hγ := (hF.contMDiffAt_apply_zero (uIoo_subset_uIcc_self hs₀)).continuousAt
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source (I := I) hs₀ hγ
      (mem_extChartAt_source _)
  refine TauCeti.eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero
    (nonempty_uIoo.mp ⟨s₀, hs₀⟩) (uIoo_subset_uIcc_self hs₀)
    hδ (fun φ _ ↦ φ.continuous.continuousOn.mul hc)
    fun φ hφ ↦ ?_
  exact integral_mul_eulerPairing_eq_zero_of_smooth_minimizing hg hR rfl hF hmin
    isOpen_ball (isCompact_closedBall s₀ δ) ball_subset_closedBall
    (fun _ hs ↦ (hsub hs).1) (fun _ hs ↦ (hsub hs).2)
    φ.contDiff (hφ.trans inter_subset_left)

include hg hR in
/-- A finite-order minimizing curve is stationary because sufficiently small variations
have all nearby slices in the competitor class. -/
private theorem isRegularizedReducedActionStationary_of_minimizing_fin
    {k : ℕ} (hk : 2 ≤ k)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I k γ s)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I k α s) → α a = γ a → α b = γ b →
      regularizedReducedAction I g T γ a b ≤ regularizedReducedAction I g T α a b) :
    IsRegularizedReducedActionStationary I (k : ℕ∞) g T γ a b := by
  refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
  subst hF0
  have hlocal : IsLocalMin (fun u ↦ regularizedReducedAction I g T (F u) a b) 0 := by
    filter_upwards [TauCeti.eventually_contMDiffAt_slice (n := (k : ℕ∞ω))
      isCompact_uIcc (by simp) hF.contMDiffAt, hF.eventually_apply_left,
      hF.eventually_apply_right] with u hu hleft hright
    exact hmin (F u) hu hleft hright
  have hF₂ := hF.of_le (m := 2) (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hk))
  have hderiv := hF₂.hasDerivAt_regularizedReducedAction_metricPairing (T := T) hg hR
  exact hderiv.congr_deriv (hlocal.hasDerivAt_eq_zero hderiv)

include hg hR in
/-- Under joint `C¹` regularity of the metric and scalar curvature, a `Cⁿ` minimizer (`n ≥ 2`)
of the regularized reduced action among `Cⁿ` curves with its endpoints is stationary. This
applies on manifolds with boundary and for `n = ∞`. -/
theorem isRegularizedReducedActionStationary_of_minimizing
    (hn : 2 ≤ n) (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n α s) → α a = γ a → α b = γ b →
      regularizedReducedAction I g T γ a b ≤ regularizedReducedAction I g T α a b) :
    IsRegularizedReducedActionStationary I n g T γ a b := by
  induction n using ENat.recTopCoe with
  | top =>
    refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
    subst hF0
    have hF₂ := hF.of_le (m := 2) (by simp)
    have hd := hF₂.hasDerivAt_regularizedReducedAction_metricPairing (T := T) hg hR
    have hzero : (∫ s in a..b, regularizedReducedMetricEulerPairing I g T (F 0) s
        (variationField I F s)) = 0 :=
      (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
        eulerPairing_eq_zero_of_smooth_minimizing hg hR rfl hF hmin hs).trans
        intervalIntegral.integral_zero
    simpa only [hzero, neg_zero] using hd
  | coe k =>
    exact isRegularizedReducedActionStationary_of_minimizing_fin hg hR
      (by exact_mod_cast hn) hγ hmin

include hg hR hflow in
/-- Under joint `C¹` regularity and the all-direction contracted Ricci identity, a `Cⁿ` minimizer
on a boundaryless manifold satisfies the intrinsic reduced Euler equation in the interior. -/
theorem regularizedReducedEulerCovector_eq_zero_of_minimizing [I.Boundaryless]
    (hn : 2 ≤ n)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n α s) → α a = γ a → α b = γ b →
      regularizedReducedAction I g T γ a b ≤ regularizedReducedAction I g T α a b) :
    ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0 :=
  (isRegularizedReducedActionStationary_of_minimizing hg hR hn hγ hmin)
    |>.regularizedReducedEulerCovector_eq_zero hg hR hflow hn

include hg hR in
/-- Under joint `C¹` regularity of the metric and scalar curvature, a `Cⁿ` minimizer (`n ≥ 2`)
of the backward action among square-time competitors is stationary for the regularized
action. This applies on manifolds with boundary and at initial square time zero. -/
theorem isRegularizedReducedActionStationary_of_minimizing_backwardReducedAction_comp_sqrt
    (ha : 0 ≤ a) (hab : a ≤ b) (hn : 2 ≤ n)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n α s) → α a = γ a → α b = γ b →
      backwardReducedAction I g T (γ ∘ Real.sqrt) (a ^ 2) (b ^ 2) ≤
        backwardReducedAction I g T (α ∘ Real.sqrt) (a ^ 2) (b ^ 2)) :
    IsRegularizedReducedActionStationary I n g T γ a b := by
  apply isRegularizedReducedActionStationary_of_minimizing hg hR hn hγ
  intro α hα hαa hαb
  have hmd {β : ℝ → M}
      (hβ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n β s) :
      ∀ s ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I β s := by
    intro s hs
    exact ((hβ s (by rw [uIcc_of_le hab]; exact ⟨hs.1.le, hs.2.le⟩)).of_le
      (WithTop.coe_le_coe.mpr (one_le_two.trans hn))).mdifferentiableAt one_ne_zero
  rw [← backwardReducedAction_comp_sqrt ha hab (hmd hγ),
    ← backwardReducedAction_comp_sqrt ha hab (hmd hα)]
  exact hmin α hα hαa hαb

include hg hR hflow in
/-- Under joint `C¹` regularity and the all-direction Ricci identity, a `Cⁿ` minimizer of the
backward action among square-time competitors satisfies the intrinsic Euler equation in the
interval interior on a boundaryless manifold. Initial square time zero is permitted. -/
theorem regularizedReducedEulerCovector_eq_zero_of_minimizing_backwardReducedAction_comp_sqrt
    [I.Boundaryless] (ha : 0 ≤ a) (hab : a ≤ b) (hn : 2 ≤ n)
    (hγ : ∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ s)
    (hmin : ∀ α : ℝ → M,
      (∀ s ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n α s) → α a = γ a → α b = γ b →
      backwardReducedAction I g T (γ ∘ Real.sqrt) (a ^ 2) (b ^ 2) ≤
        backwardReducedAction I g T (α ∘ Real.sqrt) (a ^ 2) (b ^ 2)) :
    ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T γ s = 0 :=
  (isRegularizedReducedActionStationary_of_minimizing_backwardReducedAction_comp_sqrt
    hg hR ha hab hn hγ hmin).regularizedReducedEulerCovector_eq_zero hg hR hflow hn

end TauCeti.Manifold
