/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Compact
import TauCeti.Geometry.RicciFlow.ReducedAction.TimeChange
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Stability of admissible actions under square-time dilation

On a bounded square-time interval the action controls the reference kinetic integral.
This gives uniform control of the action change for bounded-action competitors.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.2 (coercivity).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold intervalIntegral

namespace TauCeti.Manifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Square-time dilation moves physical time by less than the chosen time modulus. -/
private theorem abs_dilated_time_sub_lt {B T r s δ : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hs : s ∈ Icc 0 B) (hrs : r * s ≤ B) (hδ : |r - 1| < δ / (2 * B ^ 2)) :
    |(T - (r * s) ^ 2) - (T - s ^ 2)| < δ := by
  have hsAbs : |s| ≤ B := by simpa only [abs_of_nonneg hs.1] using hs.2
  have hrsAbs : |r * s| ≤ B := by simpa only [abs_of_nonneg (mul_nonneg hr.le hs.1)] using hrs
  have hdiff : |r * s - s| ≤ |r - 1| * B := by
    rw [show r * s - s = (r - 1) * s by rw [sub_mul, one_mul], abs_mul]
    exact mul_le_mul_of_nonneg_left hsAbs (abs_nonneg _)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  calc
    _ ≤ |r * s - s| * 2 * max |r * s| |s| := by
      simpa using (abs_pow_sub_pow_le (r * s) s 2)
    _ ≤ (|r - 1| * B) * 2 * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiff (by norm_num)) (max_le hrsAbs hsAbs)
        ((abs_nonneg (r * s)).trans (le_max_left _ _)) (by positivity)
    _ = |r - 1| * (2 * B ^ 2) := by ring
    _ < δ := (lt_div_iff₀ (by positivity : 0 < 2 * B ^ 2)).mp hδ

/-- A kinetic coefficient near `1/2` preserves a weighted error bound. -/
private theorem abs_kinetic_perturbation_le {η C c P Q w : ℝ} (hC : 0 < C)
    (hP : |P| ≤ C * w) (hPQ : |P - Q| ≤ η * w)
    (hc : |c - 1 / 2| ≤ η / (2 * C)) : |c * P - Q / 2| ≤ η * w := calc
  _ = |c * P - (1 / 2) * Q| := by rw [div_eq_inv_mul Q, one_div]
  _ ≤ (1 / 2) * (η * w) + (η / (2 * C)) * (C * w) :=
    abs_mul_sub_mul_le_of_abs_le (by rw [abs_of_nonneg (by positivity)]) hPQ hc hP
  _ = _ := by field_simp; ring

/-- A scalar coefficient near `2` preserves the error bound after weighting by `s ^ 2`. -/
private theorem abs_scalar_perturbation_le {η B K c s U V : ℝ} (hB : 0 < B) (hK : 0 < K)
    (hs : s ^ 2 ≤ B ^ 2) (hU : |U| ≤ K) (hV : |U - V| ≤ η / (4 * B ^ 2))
    (hc : |c - 2| ≤ η / (2 * B ^ 2 * K)) :
    |c * s ^ 2 * U - 2 * s ^ 2 * V| ≤ η := calc
  _ = |c * (s ^ 2 * U) - 2 * (s ^ 2 * V)| := by rw [mul_assoc, mul_assoc]
  _ ≤ 2 * (B ^ 2 * (η / (4 * B ^ 2))) + (η / (2 * B ^ 2 * K)) * (B ^ 2 * K) := by
    refine abs_mul_sub_mul_le_of_abs_le abs_two.le ?_ hc ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul hs hV (abs_nonneg _) (sq_nonneg B)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul hs hU (abs_nonneg _) (sq_nonneg B)
  _ = _ := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T b B : ℝ} {p q : M} {α : ℝ → M}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A pointwise comparison of dilated densities gives both integrability and an action bound
after changing variables back to the original interval. -/
private theorem IsReducedActionPath.intervalIntegrable_comp_div_and_abs_action_sub_le
    (hα : IsReducedActionPath I g T b p q α) {r η : ℝ} (hr : 0 < r) (hB : r * b ≤ B)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ))
    (hV : IntervalIntegrable (fun s ↦ ‖curveVelocity I α s‖ ^ 2) volume 0 b)
    (hpoint : ∀ s ∈ Ioo 0 b,
      |((g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
        (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s)) -
        regularizedReducedActionDensity g T α s| ≤ η * (‖curveVelocity I α s‖ ^ 2 + 1)) :
    IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r))) volume 0
        (r * b) ∧
      |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 (r * b) -
        regularizedReducedAction I g T α 0 b| ≤
        η * ((∫ s in 0..b, ‖curveVelocity I α s‖ ^ 2) + b) := by
  let t (s : ℝ) := T - (r * s) ^ 2
  let D (s : ℝ) := (g (t s)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
    (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (t s)).scalarCurvature (α s)
  let F := regularizedReducedActionDensity g T α
  let W (s : ℝ) := η * (‖curveVelocity I α s‖ ^ 2 + 1)
  have ht : Continuous t := by dsimp [t]; fun_prop
  have htmem : MapsTo t (Ioo 0 b) (Icc (T - B ^ 2) T) := fun s hs ↦
    Real.mapsTo_sub_sq_Icc (T := T) ((mul_nonneg hr.le hα.nonneg).trans hB)
      ⟨mul_nonneg hr.le hs.1.le, (mul_le_mul_of_nonneg_left hs.2.le hr.le).trans hB⟩
  have hv : ContinuousOn (fun s ↦ TotalSpace.mk' E (α s) (curveVelocity I α s)) (Ioo 0 b) := by
    rw [← funext (curveVelocityLift_apply (I := I) α)]
    exact hα.contMDiffOn.continuousOn_curveVelocityLift isOpen_Ioo
  have hkin := hg.continuousOn_inner_comp ht.continuousOn htmem hv hv
  have hscalar := hR.comp (ht.continuousOn.prodMk hα.contMDiffOn.continuousOn)
    (fun s hs ↦ ⟨htmem hs, mem_univ (α s)⟩)
  have hD : ContinuousOn D (Ioo 0 b) := (hkin.div_const _).add
    (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hscalar)
  have hW : IntervalIntegrable W volume 0 b := (hV.add intervalIntegrable_const).const_mul _
  have hDi : IntervalIntegrable D volume 0 b := by
    apply (hW.add hα.intervalIntegrable.abs).mono_fun'
    · rw [uIoc_of_le hα.nonneg, ← restrict_Ioo_eq_restrict_Ioc]
      exact hD.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hα.nonneg, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      calc
        ‖D s‖ = |(D s - F s) + F s| := by rw [sub_add_cancel, Real.norm_eq_abs]
        _ ≤ |D s - F s| + |F s| := abs_add_le _ _
        _ ≤ W s + |F s| := add_le_add_left (hpoint s hs) _
  constructor
  · have h := (intervalIntegrable_regularizedReducedActionDensity_comp_div_iff
      (g := g) T α 0 b r).mpr hDi
    simpa only [mul_zero] using h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hα.nonneg
      (hDi.sub hα.intervalIntegrable).abs hW hpoint
    have h' := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s ↦ D s - F s) hα.nonneg).trans h
    rw [intervalIntegral.integral_sub hDi hα.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hV intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h'
    rw [← mul_zero r, regularizedReducedAction_comp_div T α 0 b r, mul_zero,
      regularizedReducedAction_def]
    exact h'

/-- Changes in the metric, curvature and dilation coefficients give a uniform modulus for the
action density, weighted by one plus the squared reference velocity. -/
private theorem exists_dilated_density_modulus {S : Set M} {K : ℝ} (hS : IsCompact S)
    (hB : 0 < B) (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hK : 0 < K)
    (hscalar : ∀ t ∈ Icc (T - B ^ 2) T, ∀ x ∈ S, |(g t).scalarCurvature x| ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r > 0, |r - 1| < δ → ∀ s ∈ Icc 0 B, r * s ≤ B →
      ∀ x ∈ S, ∀ v : TangentSpace I x,
        |((g (T - (r * s) ^ 2)).inner x v v / (2 * r) +
          2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature x) -
          ((g (T - s ^ 2)).inner x v v / 2 + 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x)| ≤
        η * (‖v‖ ^ 2 + 1) := by
  obtain ⟨_, _, C, hC, hkin⟩ := IsContinuousMetricFamilyOn.exists_uniform_inner_bounds
    (M := M) (F := E) (V := TangentSpace I) hg isCompact_Icc hS
  obtain ⟨d₁, hd₁, hmod₁⟩ := IsContinuousMetricFamilyOn.exists_inner_time_modulus
    (M := M) (F := E) (V := TangentSpace I) hg isCompact_Icc hS hη
  have hcurv := hc.mono (prod_mono Subset.rfl (subset_univ S))
  obtain ⟨d₂, hd₂, hmod₂⟩ := hcurv.exists_dist_lt_uniformOn_right isCompact_Icc hS
    (show 0 < η / (4 * B ^ 2) by positivity)
  have hcont₁ : ContinuousAt (fun r : ℝ ↦ 1 / (2 * r)) 1 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  obtain ⟨d₃, hd₃, hmod₃⟩ := Metric.continuousAt_iff.mp hcont₁ _
    (show 0 < η / (2 * C) by positivity)
  have hcont₂ : ContinuousAt (fun r : ℝ ↦ 2 * r ^ 3) 1 := by fun_prop
  obtain ⟨d₄, hd₄, hmod₄⟩ := Metric.continuousAt_iff.mp hcont₂ _
    (show 0 < η / (2 * B ^ 2 * K) by positivity)
  refine ⟨min (min d₁ d₂ / (2 * B ^ 2)) (min d₃ d₄), by positivity, ?_⟩
  intro r hr hrδ s hs hrs x hx v
  have hδ₁ := (lt_min_iff.mp hrδ).1
  have hδ₂ := lt_min_iff.mp (lt_min_iff.mp hrδ).2
  let t := T - s ^ 2
  let u := T - (r * s) ^ 2
  have ht := Real.mapsTo_sub_sq_Icc (T := T) hB.le hs
  have hu := Real.mapsTo_sub_sq_Icc (T := T) hB.le ⟨mul_nonneg hr.le hs.1, hrs⟩
  have hs₂ : s ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs.1 hs.2 _
  have htime : |u - t| < min d₁ d₂ := abs_dilated_time_sub_lt hB hr hs hrs hδ₁
  have h₃ := hmod₃ (x := r) (by simpa only [Real.dist_eq] using hδ₂.1)
  have h₄ := hmod₄ (x := r) (by simpa only [Real.dist_eq] using hδ₂.2)
  simp only [Real.dist_eq, mul_one] at h₃
  simp only [Real.dist_eq, one_pow, mul_one] at h₄
  let P := (g u).inner x v v
  let Q := (g t).inner x v v
  let U := (g u).scalarCurvature x
  let V := (g t).scalarCurvature x
  have hP : |P| ≤ C * ‖v‖ ^ 2 :=
    (abs_of_nonneg ((g u).toRiemannianMetric.inner_self_nonneg x v)).le.trans
      (hkin u hu x hx v).2
  have hkinDiff : |P / (2 * r) - Q / 2| ≤ η * ‖v‖ ^ 2 := by
    simpa only [div_eq_inv_mul P, one_div] using abs_kinetic_perturbation_le hC hP
      (hmod₁ u hu t ht (lt_min_iff.mp htime).1 x hx v) h₃.le
  have hUV := hmod₂ u hu t ht x hx (by simpa only [Real.dist_eq] using (lt_min_iff.mp htime).2)
  have hUV' : |U - V| < η / (4 * B ^ 2) := by simpa only [Real.dist_eq] using hUV
  have hscalDiff := abs_scalar_perturbation_le hB hK hs₂
    (hscalar u hu x hx) hUV'.le h₄.le
  -- Use the names of the kinetic and scalar terms to apply the two separate estimates.
  change |P / (2 * r) + 2 * r ^ 3 * s ^ 2 * U - (Q / 2 + 2 * s ^ 2 * V)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hkinDiff hscalDiff).trans_eq (by ring))

/-- Slab curvature and kinetic bounds control the squared speed of each bounded-action path. -/
private theorem IsReducedActionPath.intervalIntegrable_sq_norm_curveVelocity_and_le_slab_energy
    (hα : IsReducedActionPath I g T b p q α) {m K L : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hb : b ≤ B) (hL : regularizedReducedAction I g T α 0 b ≤ L)
    (hR : ∀ s ∈ Ioo 0 b, -K ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hkin : ∀ s ∈ Ioo 0 b, m * ‖curveVelocity I α s‖ ^ 2 ≤
      (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s)) :
    IntervalIntegrable (fun s ↦ ‖curveVelocity I α s‖ ^ 2) volume 0 b ∧
      (∫ s in 0..b, ‖curveVelocity I α s‖ ^ 2) ≤ 2 / m * (max 0 L + 2 * K * B ^ 3 / 3) := by
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖curveVelocity I α s‖ ^ 2)
      (volume.restrict (uIoc 0 b)) := by
    rw [uIoc_of_le hα.nonneg, ← restrict_Ioo_eq_restrict_Ioc]
    have hc := (hα.contMDiffOn.continuousOn_norm_curveVelocity isOpen_Ioo).fun_pow 2
    exact hc.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨hV, hE⟩ := intervalIntegrable_sq_norm_curveVelocity_and_energy_le_of_kinetic_comparison
    (g := g) (K := K) (Q := m⁻¹) hα.nonneg (inv_nonneg.mpr hm.le) hα.intervalIntegrable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hR s hs)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa only [div_eq_inv_mul] using (le_div_iff₀' hm).mpr (hkin s hs))
    hmeas
  simp only [energy_def, zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero] at hE
  refine ⟨hV, ?_⟩
  calc
    _ ≤ 2 * (m⁻¹ * (regularizedReducedAction I g T α 0 b + 2 * K * b ^ 3 / 3)) := by
      linarith only [hE]
    _ = 2 / m * (regularizedReducedAction I g T α 0 b + 2 * K * b ^ 3 / 3) := by
      simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hL.trans (le_max_right _ _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hα.nonneg hb _) (by positivity)) (by positivity))) (by positivity)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Uniform dilation on a slab with a positive upper bound on duration. -/
private theorem exists_uniform_action_dilation_bound_of_pos {S : Set M}
    (hS : IsCompact S) (hB : 0 < B)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {b r : ℝ}, b ≤ B → 0 < r → r * b ≤ B → |r - 1| < δ →
      ∀ {p q : M} {α : ℝ → M}, IsReducedActionPath I g T b p q α → MapsTo α (Icc 0 b) S →
        regularizedReducedAction I g T α 0 b ≤ L →
        IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r))) volume 0
            (r * b) ∧
          |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 (r * b) -
            regularizedReducedAction I g T α 0 b| ≤ ε := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle (g T)
  obtain ⟨m, hm, _, _, hkin⟩ := IsContinuousMetricFamilyOn.exists_uniform_inner_bounds
    (M := M) (F := E) (V := TangentSpace I) hg isCompact_Icc hS
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ S)))
  let K := max 1 N
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  have hscalar (t : ℝ) (ht : t ∈ Icc (T - B ^ 2) T) (x : M) (hx : x ∈ S) :
      |(g t).scalarCurvature x| ≤ K :=
    (Real.norm_eq_abs _ ▸ hN (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)
  let E₀ := 2 / m * (max 0 L + 2 * K * B ^ 3 / 3)
  let η := ε / (E₀ + B)
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hη : 0 < η := div_pos hε (add_pos_of_nonneg_of_pos hE₀ hB)
  obtain ⟨δ, hδ, hmod⟩ := exists_dilated_density_modulus hS hB hg hc hK hscalar hη
  refine ⟨δ, hδ, fun {b r} hb hr hrb hrδ {p q α} hα hαS hL ↦ ?_⟩
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 b) : s ∈ Icc 0 B := ⟨hs.1.le, hs.2.le.trans hb⟩
  have ht s hs := Real.mapsTo_sub_sq_Icc (T := T) hB.le (hmem s hs)
  have hmemS {s : ℝ} (hs : s ∈ Ioo 0 b) : α s ∈ S := hαS (Ioo_subset_Icc_self hs)
  obtain ⟨hV, hE⟩ := hα.intervalIntegrable_sq_norm_curveVelocity_and_le_slab_energy hm hK.le hb hL
    (fun s hs ↦ (abs_le.mp (hscalar _ (ht s hs) (α s) (hmemS hs))).1)
    (fun s hs ↦ (hkin _ (ht s hs) (α s) (hmemS hs) (curveVelocity I α s)).1)
  obtain ⟨hint, herr⟩ := hα.intervalIntegrable_comp_div_and_abs_action_sub_le hr hrb
    hg hc hV (η := η)
    (fun s hs ↦ by
      rw [regularizedReducedActionDensity_def]
      exact hmod r hr hrδ s (hmem s hs)
        ((mul_le_mul_of_nonneg_left hs.2.le hr.le).trans hrb) _ (hmemS hs) (curveVelocity I α s))
  refine ⟨hint, herr.trans ?_⟩
  calc
    _ ≤ η * (E₀ + B) := mul_le_mul_of_nonneg_left (add_le_add hE hb) hη.le
    _ = ε := div_mul_cancel₀ ε (add_pos_of_nonneg_of_pos hE₀ hB).ne'

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A sufficiently small relative change of duration changes the action of every competitor
in a fixed compact set and below a fixed action bound by at most the prescribed error. -/
theorem exists_uniform_action_dilation_bound {S : Set M} (hS : IsCompact S)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {b r : ℝ}, b ≤ B → r * b ≤ B → |r - 1| < δ →
      ∀ {p q : M} {α : ℝ → M}, IsReducedActionPath I g T b p q α → MapsTo α (Icc 0 b) S →
        regularizedReducedAction I g T α 0 b ≤ L →
        IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r))) volume 0
            (r * b) ∧
          |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 (r * b) -
            regularizedReducedAction I g T α 0 b| ≤ ε := by
  rcases lt_or_ge 0 B with hB | hB
  · obtain ⟨δ, hδ, hdilate⟩ := exists_uniform_action_dilation_bound_of_pos hS hB hg hc L hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro b r hb hrb hrδ p q α hα hαS hL
    have hclose := lt_min_iff.mp hrδ
    have hr : 0 < r := by linarith only [(abs_lt.mp hclose.2).1]
    exact hdilate hb hr hrb hclose.1 hα hαS hL
  · refine ⟨1, zero_lt_one, ?_⟩
    intro b r hb _ _ p q α hα _ _
    have hb₀ : b = 0 := le_antisymm (hb.trans hB) hα.nonneg
    subst b
    simp only [mul_zero, regularizedReducedAction_self, sub_self, abs_zero]
    exact ⟨IntervalIntegrable.refl, hε.le⟩

end TauCeti.Manifold
