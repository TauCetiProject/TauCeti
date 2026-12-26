/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.RicciFlow.ReducedAction.Coercivity
import TauCeti.Geometry.RicciFlow.ReducedAction.TimeChange
import TauCeti.Geometry.RicciFlow.ReducedGeometry.SlabBounds

/-!
# Stability of admissible actions under square-time dilation

On a bounded square-time interval the action controls the reference kinetic integral.
This gives uniform control of the action change for bounded-action competitors.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold intervalIntegral

namespace TauCeti.Manifold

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
theorem IsReducedActionPath.intervalIntegrable_comp_div_and_abs_action_sub_le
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
      (g := g) T α 0 b hr).mpr hDi
    simpa only [mul_zero] using h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hα.nonneg
      (hDi.sub hα.intervalIntegrable).abs hW hpoint
    have h' := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s ↦ D s - F s) hα.nonneg).trans h
    rw [intervalIntegral.integral_sub hDi hα.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hV intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h'
    rw [← mul_zero r, regularizedReducedAction_comp_div T α 0 b hr, mul_zero,
      regularizedReducedAction_def]
    exact h'

variable [I.Boundaryless] [CompactSpace M]

/-- The curvature part of the dilated action changes by at most `η` when both the curvature
and the cubic dilation coefficient lie within their respective tolerances. -/
private theorem abs_dilated_scalar_sub_le {η K r s U V : ℝ} (hB : 0 < B) (hK : 0 < K)
    (hs : s ^ 2 ≤ B ^ 2) (hU : |U| ≤ K) (hV : |U - V| ≤ η / (4 * B ^ 2))
    (hr : |2 * r ^ 3 - 2| ≤ η / (2 * B ^ 2 * K)) :
    |2 * r ^ 3 * s ^ 2 * U - 2 * s ^ 2 * V| ≤ η := calc
  _ = |2 * s ^ 2 * (U - V) + (2 * r ^ 3 - 2) * (s ^ 2 * U)| := by ring_nf
  _ ≤ (2 * s ^ 2) * |U - V| + |2 * r ^ 3 - 2| * (s ^ 2 * |U|) := by
    have h := abs_add_le (2 * s ^ 2 * (U - V)) ((2 * r ^ 3 - 2) * (s ^ 2 * U))
    rw [abs_mul (2 * s ^ 2) (U - V), abs_mul (2 * r ^ 3 - 2) (s ^ 2 * U),
      abs_mul (s ^ 2) U, abs_of_nonneg (show 0 ≤ 2 * s ^ 2 by positivity),
      abs_of_nonneg (sq_nonneg s)] at h
    exact h
  _ ≤ (2 * B ^ 2) * (η / (4 * B ^ 2)) + (η / (2 * B ^ 2 * K)) * (B ^ 2 * K) :=
    add_le_add (mul_le_mul (by linarith only [hs]) hV (abs_nonneg _) (by positivity))
      (mul_le_mul hr (mul_le_mul hs hU (abs_nonneg _) (sq_nonneg _))
        (by positivity) ((abs_nonneg _).trans hr))
  _ = _ := by field_simp; ring

/-- The kinetic part of the dilated action changes by at most `η * w` when the metric
changes by at most `η * w` and the reciprocal dilation coefficient stays close to `1/2`. -/
private theorem abs_dilated_kinetic_sub_le {η C r P Q w : ℝ} (hC : 0 < C)
    (hP : |P| ≤ C * w) (hPQ : |P - Q| ≤ η * w)
    (hr : |1 / (2 * r) - 1 / 2| ≤ η / (2 * C)) : |P / (2 * r) - Q / 2| ≤ η * w := calc
  _ = |(P - Q) / 2 + (1 / (2 * r) - 1 / 2) * P| := by ring_nf
  _ ≤ |P - Q| / 2 + |1 / (2 * r) - 1 / 2| * |P| := by
    simpa only [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_mul] using
      abs_add_le ((P - Q) / 2) ((1 / (2 * r) - 1 / 2) * P)
  _ ≤ (η * w) / 2 + (η / (2 * C)) * (C * w) :=
    add_le_add (div_le_div_of_nonneg_right hPQ two_pos.le)
      (mul_le_mul hr hP (abs_nonneg _) ((abs_nonneg _).trans hr))
  _ = _ := by field_simp; ring

/-- The change in physical time is bounded linearly in the dilation error on the slab. -/
private theorem abs_sub_sq_dilated_sub_le {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 B)
    (hrs : r * s ≤ B) : |(T - (r * s) ^ 2) - (T - s ^ 2)| ≤ |r - 1| * (2 * B ^ 2) := by
  have hs₀ := hs.1
  have hrs₀ := mul_nonneg hr.le hs₀
  calc
    _ = |r - 1| * (s * (r * s + s)) := by
      have he : (T - (r * s) ^ 2) - (T - s ^ 2) = -((r - 1) * (s * (r * s + s))) := by
        ring
      rw [he, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hs₀ (add_nonneg hrs₀ hs₀))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ B * (B + B) :=
          mul_le_mul hs.2 (add_le_add hrs hs.2) (add_nonneg hrs₀ hs₀) (hs₀.trans hs.2)
        _ = _ := by ring

/-- Changes in the metric, curvature and dilation coefficients give a uniform modulus for the
action density, weighted by one plus the squared reference velocity. -/
private theorem exists_dilated_density_modulus (hB : 0 < B)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r > 0, |r - 1| < δ → ∀ s ∈ Icc 0 B, r * s ≤ B →
      ∀ (x : M) (v : TangentSpace I x),
        |((g (T - (r * s) ^ 2)).inner x v v / (2 * r) +
          2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature x) -
          ((g (T - s ^ 2)).inner x v v / 2 + 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x)| ≤
        η * (‖v‖ ^ 2 + 1) := by
  let hg' := hg.isContinuousMetricFamilyOn
  obtain ⟨_, _, C, hC, hkin⟩ := hg'.exists_uniform_kinetic_bounds
  obtain ⟨K, hK, hscalar⟩ := hg.exists_uniform_scalar_bound
  obtain ⟨d₁, hd₁, hmod₁⟩ := hg'.exists_kinetic_time_modulus hη
  obtain ⟨d₂, hd₂, hmod₂⟩ := hg.exists_scalar_time_modulus
    (show 0 < η / (4 * B ^ 2) by positivity)
  have hcont₁ : ContinuousAt (fun r : ℝ ↦ 1 / (2 * r)) 1 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  obtain ⟨d₃, hd₃, hmod₃⟩ := Metric.continuousAt_iff.mp hcont₁ _
    (show 0 < η / (2 * C) by positivity)
  have hcont₂ : ContinuousAt (fun r : ℝ ↦ 2 * r ^ 3) 1 := by fun_prop
  obtain ⟨d₄, hd₄, hmod₄⟩ := Metric.continuousAt_iff.mp hcont₂ _
    (show 0 < η / (2 * B ^ 2 * K) by positivity)
  refine ⟨min (min d₁ d₂ / (2 * B ^ 2)) (min d₃ d₄), by positivity, ?_⟩
  intro r hr hrδ s hs hrs x v
  have hδ₁ := (lt_min_iff.mp hrδ).1
  have hδ₂ := lt_min_iff.mp (lt_min_iff.mp hrδ).2
  let t := T - s ^ 2
  let u := T - (r * s) ^ 2
  have ht := Real.mapsTo_sub_sq_Icc (T := T) hB.le hs
  have hu := Real.mapsTo_sub_sq_Icc (T := T) hB.le ⟨mul_nonneg hr.le hs.1, hrs⟩
  have hs₂ : s ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs.1 hs.2 _
  have htime : |u - t| < min d₁ d₂ := (abs_sub_sq_dilated_sub_le hr hs hrs).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < 2 * B ^ 2)).mp hδ₁)
  have h₃ : |1 / (2 * r) - 1 / 2| < η / (2 * C) := by
    simpa only [Real.dist_eq, mul_one] using
      hmod₃ (x := r) (by rw [Real.dist_eq]; exact hδ₂.1)
  have h₄ : |2 * r ^ 3 - 2| < η / (2 * B ^ 2 * K) := by
    simpa only [Real.dist_eq, one_pow, mul_one] using
      hmod₄ (x := r) (by rw [Real.dist_eq]; exact hδ₂.2)
  let P := (g u).inner x v v
  let Q := (g t).inner x v v
  let U := (g u).scalarCurvature x
  let V := (g t).scalarCurvature x
  have hP : |P| ≤ C * ‖v‖ ^ 2 := by
    have hP₀ : 0 ≤ P := by
      simpa only [P, ContMDiffRiemannianMetric.toRiemannianMetric_inner] using
        (g u).toRiemannianMetric.inner_self_nonneg x v
    rw [abs_of_nonneg hP₀]
    exact (hkin u hu x v).2
  have hkinDiff := abs_dilated_kinetic_sub_le hC hP
    (hmod₁ u hu t ht (lt_min_iff.mp htime).1 x v) h₃.le
  have hscalDiff := abs_dilated_scalar_sub_le hB hK hs₂ (hscalar u hu x)
    (hmod₂ u hu t ht (lt_min_iff.mp htime).2 x).le h₄.le
  -- Use the names of the kinetic and scalar terms to apply the two separate estimates.
  change |P / (2 * r) + 2 * r ^ 3 * s ^ 2 * U - (Q / 2 + 2 * s ^ 2 * V)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hkinDiff hscalDiff).trans_eq (by ring))

/-- On a compact smooth metric slab, a sufficiently small relative change of duration changes
the action of every competitor below a fixed action bound by at most the prescribed error. -/
theorem exists_uniform_action_dilation_bound (hB : 0 < B)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {b r : ℝ}, b ≤ B → 0 < r → r * b ≤ B → |r - 1| < δ →
      ∀ {p q : M} {α : ℝ → M}, IsReducedActionPath I g T b p q α →
        regularizedReducedAction I g T α 0 b ≤ L →
        IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r))) volume 0
            (r * b) ∧
          |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 (r * b) -
            regularizedReducedAction I g T α 0 b| ≤ ε := by
  obtain ⟨m, hm, _, _, hkin⟩ := hg.isContinuousMetricFamilyOn.exists_uniform_kinetic_bounds
  obtain ⟨K, hK, hscalar⟩ := hg.exists_uniform_scalar_bound
  let E₀ := 2 / m * (max 0 L + 2 * K * B ^ 3 / 3)
  let η := ε / (E₀ + B)
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hη : 0 < η := div_pos hε (add_pos_of_nonneg_of_pos hE₀ hB)
  obtain ⟨δ, hδ, hmod⟩ := exists_dilated_density_modulus hB hg hη
  refine ⟨δ, hδ, fun {b r} hb hr hrb hrδ {p q α} hα hL ↦ ?_⟩
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 b) : s ∈ Icc 0 B := ⟨hs.1.le, hs.2.le.trans hb⟩
  have ht (s : ℝ) (hs : s ∈ Ioo 0 b) : T - s ^ 2 ∈ Icc (T - B ^ 2) T :=
    Real.mapsTo_sub_sq_Icc (T := T) hB.le (hmem s hs)
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖curveVelocity I α s‖ ^ 2)
      (volume.restrict (uIoc 0 b)) := by
    rw [uIoc_of_le hα.nonneg, ← restrict_Ioo_eq_restrict_Ioc]
    have hc := (hα.contMDiffOn.continuousOn_norm_curveVelocity isOpen_Ioo).fun_pow 2
    exact hc.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨hV, hE⟩ := intervalIntegrable_sq_norm_curveVelocity_and_energy_le_of_kinetic_comparison
    (g := g) (K := K) (Q := m⁻¹) hα.nonneg (inv_nonneg.mpr hm.le) hα.intervalIntegrable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (abs_le.mp (hscalar _ (ht s hs) (α s))).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa only [div_eq_inv_mul] using
        (le_div_iff₀' hm).mpr (hkin _ (ht s hs) (α s) (curveVelocity I α s)).1)
    hmeas
  simp only [energy_def, zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero] at hE
  have hE' : (∫ s in 0..b, ‖curveVelocity I α s‖ ^ 2) ≤ E₀ := by
    calc
      _ ≤ 2 * (m⁻¹ * (regularizedReducedAction I g T α 0 b + 2 * K * b ^ 3 / 3)) := by
        linarith only [hE]
      _ = 2 / m * (regularizedReducedAction I g T α 0 b + 2 * K * b ^ 3 / 3) := by
        simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ E₀ := mul_le_mul_of_nonneg_left (add_le_add (hL.trans (le_max_right _ _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hα.nonneg hb _) (by positivity)) (by positivity))) (by positivity)
  obtain ⟨hint, herr⟩ := hα.intervalIntegrable_comp_div_and_abs_action_sub_le hr hrb
    hg.isContinuousMetricFamilyOn (continuousOn_scalarCurvature_Icc g hg) hV (η := η)
    (fun s hs ↦ by
      rw [regularizedReducedActionDensity_def]
      exact hmod r hr hrδ s (hmem s hs)
        ((mul_le_mul_of_nonneg_left hs.2.le hr.le).trans hrb) (α s) (curveVelocity I α s))
  refine ⟨hint, herr.trans ?_⟩
  calc
    _ ≤ η * (E₀ + B) := mul_le_mul_of_nonneg_left (add_le_add hE' hb) hη.le
    _ = ε := div_mul_cancel₀ ε (add_pos_of_nonneg_of_pos hE₀ hB).ne'

end TauCeti.Manifold
