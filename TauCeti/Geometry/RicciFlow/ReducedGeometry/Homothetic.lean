/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Reduced distance for homothetic metrics

If the metric is a positive time-dependent multiple of a complete reference metric and the
scalar curvature is spatially constant, the potential term of the reduced action is the same
for all competitors. The kinetic energy is minimized by a reference geodesic run at speed
proportional to the reciprocal metric factor.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A continuous curve that is `C¹` on the open interval and has integrable speed has endpoint
distance at most the speed integral. -/
private theorem edist_le_integral_speed {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hreg : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo a b))
    (hV : IntervalIntegrable (fun s ↦ ‖curveVelocity I γ s‖) volume a b) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (∫ s in a..b, ‖curveVelocity I γ s‖) := by
  let C : ℝ≥0∞ := ENNReal.ofReal (∫ s in a..b, ‖curveVelocity I γ s‖)
  have hordered (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      edist (γ s) (γ t) ≤ C := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    calc
      edist (γ s) (γ t) ≤ Manifold.pathELength I γ s t :=
        IsRiemannianManifold.edist_le_pathELength (hreg.mono hsub) hst
      _ = ENNReal.ofReal (∫ r in s..t, ‖curveVelocity I γ r‖) :=
        hreg.pathELength_eq_ofReal_integral_norm_curveVelocity isOpen_Ioo
          (by rwa [uIcc_of_le hst])
      _ ≤ C := ENNReal.ofReal_le_ofReal
        (intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hV)
  have hinterior (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
      edist (γ s) (γ t) ≤ C := by
    obtain hst | hts := le_total s t
    · exact hordered s t hs ht hst
    · rw [edist_comm]
      exact hordered t s ht hs hts
  have ha : NeBot (𝓝[Ioo a b] a) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have hb : NeBot (𝓝[Ioo a b] b) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  have hstart : Tendsto γ (𝓝[Ioo a b] a) (𝓝 (γ a)) :=
    (hγ a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self
  have hend : Tendsto γ (𝓝[Ioo a b] b) (𝓝 (γ b)) :=
    (hγ b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
  apply le_of_tendsto (tendsto_const_nhds.edist hend)
  filter_upwards [self_mem_nhdsWithin (s := Ioo a b) (a := b)] with t ht
  apply le_of_tendsto (hstart.edist tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin (s := Ioo a b) (a := a)] with s hs
  exact hinterior s t hs ht

private theorem sq_edist_le_weighted_energy {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hreg : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo a b))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < w s)
    (hE : IntervalIntegrable (fun s ↦ w s * ‖curveVelocity I γ s‖ ^ 2) volume a b) :
    (edist (γ a) (γ b)).toReal ^ 2 ≤
      (∫ s in a..b, w s * ‖curveVelocity I γ s‖ ^ 2) * (∫ s in a..b, (w s)⁻¹) := by
  let f (s : ℝ) := Real.sqrt (w s) * ‖curveVelocity I γ s‖
  let g (s : ℝ) := (Real.sqrt (w s))⁻¹
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hf : ContinuousOn f (Ioo a b) :=
    (Real.continuous_sqrt.comp_continuousOn (hw.mono Ioo_subset_Icc_self)).mul
      (hreg.continuousOn_norm_curveVelocity isOpen_Ioo)
  have hg : ContinuousOn g (Icc a b) := (Real.continuous_sqrt.comp_continuousOn hw).inv₀
    (fun s hs ↦ (Real.sqrt_pos.2 (hpos s hs)).ne')
  have hf_sq : ∀ s ∈ Ioo a b, f s ^ 2 = w s * ‖curveVelocity I γ s‖ ^ 2 := by
    intro s hs
    simp [f, mul_pow, Real.sq_sqrt (hpos s (Ioo_subset_Icc_self hs)).le]
  have hg_sq : ∀ s ∈ Ioo a b, g s ^ 2 = (w s)⁻¹ := by
    intro s hs
    simp [g, inv_pow, Real.sq_sqrt (hpos s (Ioo_subset_Icc_self hs)).le]
  have hfg : ∀ s ∈ Ioo a b, f s * g s = ‖curveVelocity I γ s‖ := by
    intro s hs
    dsimp [f, g]
    rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos s (Ioo_subset_Icc_self hs))).ne',
      one_mul]
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable measurableSet_Ioo)).2
      ((hE.1.mono_set Ioo_subset_Ioc_self).congr_fun (fun s hs ↦ (hf_sq s hs).symm)
        measurableSet_Ioo)
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
      (((hg.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hV : IntervalIntegrable (fun s ↦ ‖curveVelocity I γ s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((hf₂.integrable_mul hg₂).congr
        (eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) hfg))
  have hlen := edist_le_integral_speed hab hγ hreg hV
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun s _ ↦ norm_nonneg (curveVelocity I γ s))
  have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  rw [ENNReal.toReal_ofReal hnonneg] at hdist
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2
  apply hsq.trans
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  simpa only [μ, setIntegral_congr_fun measurableSet_Ioo hfg,
    setIntegral_congr_fun measurableSet_Ioo hf_sq, setIntegral_congr_fun measurableSet_Ioo hg_sq]
    using sq_integral_mul_le_integral_sq_mul_integral_sq hf₂ hg₂

end TauCeti.Manifold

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
    {α : ℝ → M} {s : ℝ} (hs : s ∈ Icc 0 b)
    (hmetric : ∀ s ∈ Icc 0 b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Icc 0 b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s) =
      w s * ‖curveVelocity I α s‖ ^ 2 / 2 + 2 * s ^ 2 * R s := by
  rw [hmetric s hs, hscalar s hs]

private theorem continuousOn_homotheticPotential (hR : ContinuousOn R (Icc 0 b)) :
    ContinuousOn (fun s : ℝ ↦ 2 * s ^ 2 * R s) (Icc 0 b) :=
  ((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hR

/-- All admissible paths for a homothetic family have action at least the weighted
reference-distance cost plus the integrated scalar potential. -/
theorem IsReducedActionPath.le_regularizedReducedAction_of_homothetic {α : ℝ → M}
    (hα : IsReducedActionPath I g T b p q α) (hb : 0 < b)
    (hw : ContinuousOn w (Icc 0 b)) (hpos : ∀ s ∈ Icc 0 b, 0 < w s)
    (hR : ContinuousOn R (Icc 0 b))
    (hmetric : ∀ s ∈ Icc 0 b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Icc 0 b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    (edist p q).toReal ^ 2 / (2 * ∫ s in 0..b, (w s)⁻¹) + (∫ s in 0..b, 2 * s ^ 2 * R s) ≤
      regularizedReducedAction I g T α 0 b := by
  have hpot := (continuousOn_homotheticPotential hR).intervalIntegrable_of_Icc (μ := volume) hb.le
  have hEq (s : ℝ) (hs : s ∈ Icc 0 b) :=
    regularizedDensity_eq_of_homothetic (α := α) hs hmetric hscalar
  have hsplit : IntervalIntegrable
      (fun s ↦ w s * ‖curveVelocity I α s‖ ^ 2 / 2 + 2 * s ^ 2 * R s) volume 0 b :=
    hα.intervalIntegrable.congr_uIoo (by
      rw [uIoo_of_le hb.le]
      exact fun s hs ↦ hEq s (Ioo_subset_Icc_self hs))
  have hhalf : IntervalIntegrable (fun s ↦ w s * ‖curveVelocity I α s‖ ^ 2 / 2) volume 0 b :=
    hsplit.sub hpot |>.congr (fun s _ ↦ add_sub_cancel_right _ _)
  have hkin : IntervalIntegrable (fun s ↦ w s * ‖curveVelocity I α s‖ ^ 2) volume 0 b :=
    hhalf.const_mul 2 |>.congr (fun _ _ ↦ by ring)
  have hpositive : 0 < ∫ s in 0..b, (w s)⁻¹ :=
    intervalIntegral.integral_pos hb (hw.inv₀ fun s hs ↦ (hpos s hs).ne')
      (fun s hs ↦ (inv_pos.2 (hpos s (Ioc_subset_Icc_self hs))).le)
      ⟨0, ⟨le_rfl, hb.le⟩, inv_pos.2 (hpos 0 ⟨le_rfl, hb.le⟩)⟩
  have hbound := sq_edist_le_weighted_energy hb hα.continuousOn hα.contMDiffOn hw hpos hkin
  rw [hα.source, hα.target] at hbound
  rw [regularizedReducedAction_def, intervalIntegral.integral_congr_Ioo_of_le hb.le
    (fun s hs ↦ hEq s (Ioo_subset_Icc_self hs)), intervalIntegral.integral_add hhalf hpot,
    intervalIntegral.integral_div]
  apply add_le_add_left
  apply (div_le_iff₀ (mul_pos (by norm_num) hpositive)).2
  calc
    _ ≤ (∫ s in 0..b, w s * ‖curveVelocity I α s‖ ^ 2) * (∫ s in 0..b, (w s)⁻¹) := hbound
    _ = _ := by ring

private theorem hasDerivAt_homotheticParameter
    {s : ℝ} (hs : s ∈ Ioo 0 b) (h : ContinuousOn w (Icc 0 b)) :
    HasDerivAt (fun t ↦ ∫ u in 0..t, w u) (w s) s := by
  have hcont := h.continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact intervalIntegral.integral_hasDerivAt_right
    ((h.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont

private theorem contDiffOn_homotheticParameter
    (h : ContinuousOn w (Icc 0 b)) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ s in 0..t, w s) (Ioo 0 b) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ (hasDerivAt_homotheticParameter hs h).differentiableAt
    |>.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_zero.2 (h.mono Ioo_subset_Icc_self)).congr
    (fun s hs ↦ (hasDerivAt_homotheticParameter hs h).deriv)

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompleteSpace M]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- At finite reference distance a reparametrized minimizing geodesic realizes the homothetic
action bound. Its reference speed is proportional to the reciprocal of the metric factor. -/
theorem exists_isReducedActionPath_of_homothetic (hb : 0 < b) (hpq : edist p q < ⊤)
    (hw : ContinuousOn w (Icc 0 b)) (hpos : ∀ s ∈ Icc 0 b, 0 < w s)
    (hR : ContinuousOn R (Icc 0 b))
    (hmetric : ∀ s ∈ Icc 0 b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Icc 0 b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    ∃ α, IsReducedActionPath I g T b p q α ∧
      regularizedReducedAction I g T α 0 b =
        (edist p q).toReal ^ 2 / (2 * ∫ s in 0..b, (w s)⁻¹) + (∫ s in 0..b, 2 * s ^ 2 * R s) := by
  let u (t : ℝ) := ∫ s in 0..t, (w s)⁻¹
  have hinv : ContinuousOn (fun s ↦ (w s)⁻¹) (Icc 0 b) := hw.inv₀ fun s hs ↦ (hpos s hs).ne'
  have hu₀ : u 0 = 0 := intervalIntegral.integral_same
  have hu₁ : 0 < u b := intervalIntegral.integral_pos hb hinv
    (fun s hs ↦ (inv_pos.2 (hpos s (Ioc_subset_Icc_self hs))).le)
    ⟨0, ⟨le_rfl, hb.le⟩, inv_pos.2 (hpos 0 ⟨le_rfl, hb.le⟩)⟩
  obtain ⟨γ, hγ₀, hγ₁, hγ, hspeed⟩ :=
    exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div (I := I) (N := M) (a := 0) hu₁ hpq
  have hu : ContinuousOn u (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hinv.intervalIntegrable_of_Icc hb.le) left_mem_uIcc
  let D : ℝ := ((edist p q).toReal / u b) ^ 2 / 2
  have hden (s : ℝ) (hs : s ∈ Ioo 0 b) :
      (g (T - s ^ 2)).inner ((γ ∘ u) s) (curveVelocity I (γ ∘ u) s)
        (curveVelocity I (γ ∘ u) s) / 2 + 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature ((γ ∘ u) s) =
      D * (w s)⁻¹ + 2 * s ^ 2 * R s := by
    rw [regularizedDensity_eq_of_homothetic (α := γ ∘ u) (Ioo_subset_Icc_self hs) hmetric hscalar,
      curveVelocity_comp (hasDerivAt_homotheticParameter hs hinv)
        (hγ.mdifferentiableAt (by norm_num)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_pos.2 (hpos s (Ioo_subset_Icc_self hs))).le, hspeed]
    rw [sub_zero]
    dsimp [D]
    field_simp [(hpos s (Ioo_subset_Icc_self hs)).ne']
  have hL := (hinv.const_mul D).intervalIntegrable_of_Icc (μ := volume) hb.le
  have hP := (continuousOn_homotheticPotential hR).intervalIntegrable_of_Icc (μ := volume) hb.le
  refine ⟨γ ∘ u, ⟨hb.le, by simpa only [Function.comp_apply, hu₀] using hγ₀, hγ₁,
    hγ.continuous.comp_continuousOn hu, (hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp_contMDiffOn
      (contDiffOn_homotheticParameter hinv).contMDiffOn, ?_⟩, ?_⟩
  · exact (hL.add hP).congr_uIoo (by rw [uIoo_of_le hb.le]; exact fun s hs ↦ (hden s hs).symm)
  · rw [regularizedReducedAction_def, intervalIntegral.integral_congr_Ioo_of_le hb.le hden,
      intervalIntegral.integral_add hL hP, intervalIntegral.integral_const_mul]
    -- The reciprocal-scale integral is the elapsed time of the reference geodesic.
    change D * u b + _ = (edist p q).toReal ^ 2 / (2 * u b) + _
    dsimp only [D]
    field_simp [hu₁.ne']

/-- On every valid positive backward slab, the homothetic reduced distance is the
normalized sum of the weighted reference-distance cost and the scalar potential. -/
theorem reducedDistance_eq_of_homothetic {S : Set ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ S) (hpq : edist p q < ⊤)
    (hw : ContinuousOn w (Icc 0 (Real.sqrt τ)))
    (hpos : ∀ s ∈ Icc 0 (Real.sqrt τ), 0 < w s)
    (hR : ContinuousOn R (Icc 0 (Real.sqrt τ)))
    (hmetric : ∀ s ∈ Icc 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v = w s * ‖v‖ ^ 2)
    (hscalar : ∀ s ∈ Icc 0 (Real.sqrt τ), ∀ x : M, (g (T - s ^ 2)).scalarCurvature x = R s) :
    reducedDistance I g S T p q τ =
      ((((edist p q).toReal ^ 2 / (2 * ∫ s in 0..Real.sqrt τ, (w s)⁻¹) +
          (∫ s in 0..Real.sqrt τ, 2 * s ^ 2 * R s)) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  have hb := Real.sqrt_pos.2 hτ
  obtain ⟨α, hα, ha⟩ := exists_isReducedActionPath_of_homothetic
    (p := p) (q := q) hb hpq hw hpos hR hmetric hscalar
  apply le_antisymm
  · simpa only [ha] using hα.reducedDistance_le hτ hslab
  · refine (le_reducedDistance_iff hτ hslab).2 fun β hβ ↦ EReal.coe_le_coe ?_
    exact div_le_div_of_nonneg_right
      (hβ.le_regularizedReducedAction_of_homothetic hb hw hpos hR hmetric hscalar) (by positivity)

end TauCeti.Manifold
