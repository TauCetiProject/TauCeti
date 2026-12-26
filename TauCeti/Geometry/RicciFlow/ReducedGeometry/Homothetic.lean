/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Reduced distance for homothetic metrics

At finite reference distance, suppose the scale of the complete reference metric is continuous
and positive in the open square-time interval and its reciprocal is interval integrable. If
scalar curvature is spatially constant in the interior and the square-time potential is
interval integrable, the potential is the same for all admissible paths. The kinetic energy is
minimized by a reference geodesic at speed proportional to the reciprocal scale.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T b : ℝ} {p q : M} {w R : ℝ → ℝ}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem regularizedDensity_eq_of_homothetic
    {α : ℝ → M} {s : ℝ} (hs : s ∈ Ioo 0 b)
    (hmetric : ∀ s ∈ Ioo 0 b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Ioo 0 b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    regularizedReducedActionDensity g T α s =
      w s * ‖curveVelocity I α s‖ ^ 2 / 2 + 2 * s ^ 2 * R s := by
  simp only [regularizedReducedActionDensity_def, hmetric s hs, hscalar s hs]

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompleteSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- At finite reference distance some admissible path attains the weighted reference-distance
cost plus the integrated scalar potential. -/
theorem exists_isReducedActionPath_of_homothetic (hb : 0 < b) (hpq : edist p q < ⊤)
    (hw : ContinuousOn w (Ioo 0 b)) (hpos : ∀ s ∈ Ioo 0 b, 0 < w s)
    (hint : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume 0 b)
    (hR : IntervalIntegrable (fun s ↦ 2 * s ^ 2 * R s) volume 0 b)
    (hmetric : ∀ s ∈ Ioo 0 b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Ioo 0 b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    ∃ α, IsReducedActionPath I g T b p q α ∧
      regularizedReducedAction I g T α 0 b =
        (edist p q).toReal ^ 2 / (2 * ∫ s in 0..b, (w s)⁻¹) + (∫ s in 0..b, 2 * s ^ 2 * R s) := by
  let u (t : ℝ) := ∫ s in 0..t, (w s)⁻¹
  have hinv : ContinuousOn (fun s ↦ (w s)⁻¹) (Ioo 0 b) := hw.inv₀ fun s hs ↦ (hpos s hs).ne'
  have hu₀ : u 0 = 0 := intervalIntegral.integral_same
  have hu₁ : 0 < ∫ s in 0..b, (w s)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun s hs ↦ inv_pos.2 (hpos s hs)) hb
  have hub : 0 < u b := hu₁
  -- Run a minimizing reference geodesic in reciprocal-weight time.
  obtain ⟨γ, hγ₀, hγ₁, hγ, hspeed⟩ :=
    exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div (I := I) (N := M) (a := 0) hub hpq
  have hucont : ContinuousOn u (Icc 0 b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 hint) ⟨le_rfl, hb.le⟩
  have hud (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt u (w s)⁻¹ s :=
    intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by simpa only [uIcc_of_le hs.1.le, uIcc_of_le hb.le]
        using Icc_subset_Icc_right hs.2.le))
      (hinv.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hinv.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hu : ContDiffOn ℝ 1 u (Ioo 0 b) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    exact ⟨fun s hs ↦ (hud s hs).differentiableAt.differentiableWithinAt,
      hinv.congr fun s hs ↦ (hud s hs).hasDerivWithinAt.derivWithin
        (isOpen_Ioo.uniqueDiffOn s hs)⟩
  let D : ℝ := ((edist p q).toReal / u b) ^ 2 / 2
  have hden (s : ℝ) (hs : s ∈ Ioo 0 b) :
      regularizedReducedActionDensity g T (γ ∘ u) s =
      D * (w s)⁻¹ + 2 * s ^ 2 * R s := by
    rw [regularizedDensity_eq_of_homothetic (α := γ ∘ u) hs hmetric hscalar,
      curveVelocity_comp (hud s hs)
        (hγ.mdifferentiableAt (by norm_num)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_pos.2 (hpos s hs)).le, hspeed]
    rw [sub_zero]
    dsimp [D]
    field_simp [(hpos s hs).ne']
  have hL := hint.const_mul D
  refine ⟨γ ∘ u, ⟨hb.le, by simpa only [Function.comp_apply, hu₀] using hγ₀, hγ₁,
    hγ.continuous.comp_continuousOn hucont,
    (hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp_contMDiffOn
      hu.contMDiffOn, ?_⟩, ?_⟩
  · exact (hL.add hR).congr_uIoo (by rw [uIoo_of_le hb.le]; exact fun s hs ↦ (hden s hs).symm)
  · rw [regularizedReducedAction_def, intervalIntegral.integral_congr_Ioo_of_le hb.le hden,
      intervalIntegral.integral_add hL hR, intervalIntegral.integral_const_mul]
    dsimp only [D, u]
    field_simp [hu₁.ne']

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For endpoints at finite reference distance on a valid positive backward slab, the homothetic
reduced distance is the normalized sum of the weighted reference-distance cost and the integrated
scalar potential. The metric and scalar curvature identities are needed only in the interior. -/
theorem reducedDistance_eq_of_homothetic {S : Set ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ S) (hpq : edist p q < ⊤)
    (hw : ContinuousOn w (Ioo 0 (Real.sqrt τ)))
    (hpos : ∀ s ∈ Ioo 0 (Real.sqrt τ), 0 < w s)
    (hint : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume 0 (Real.sqrt τ))
    (hR : IntervalIntegrable (fun s ↦ 2 * s ^ 2 * R s) volume 0 (Real.sqrt τ))
    (hmetric : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    reducedDistance I g S T p q τ =
      ((((edist p q).toReal ^ 2 / (2 * ∫ s in 0..Real.sqrt τ, (w s)⁻¹) +
          (∫ s in 0..Real.sqrt τ, 2 * s ^ 2 * R s)) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  have hb := Real.sqrt_pos.2 hτ
  obtain ⟨α, hα, ha⟩ := exists_isReducedActionPath_of_homothetic
    (p := p) (q := q) hb hpq hw hpos hint hR hmetric hscalar
  apply le_antisymm
  · simpa only [ha] using hα.reducedDistance_le hτ hslab
  · refine (le_reducedDistance_iff hτ hslab).2 fun β hβ ↦ EReal.coe_le_coe ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply hβ.le_regularizedReducedAction_of_weighted_kinetic_comparison hb
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hpos s hs) hint hR
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hscalar s hs (β s)).ge
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hmetric s hs (β s) (curveVelocity I β s)).ge

end TauCeti.Manifold
