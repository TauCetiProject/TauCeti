/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
# Linewise continuity and a metric with Euclidean line restrictions

The function `lineCounterexample` is continuous along affine lines
(`continuous_lineCounterexample_affineLine`) but takes the value `1 / 2` on the punctured parabola
(`lineCounterexample_parabola_eq_half`). Pulling back the sum metric along its graph gives
`lineCounterexampleMetric`, with the usual line topologies and a strictly finer ambient topology.
-/

public section

open WithLp
open scoped Topology

namespace TauCeti

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The function `x²y / (x⁴ + y²)` on the Euclidean plane, zero at the origin by `div_zero`. -/
noncomputable def lineCounterexample (p : ℝ²) : ℝ :=
  p 0 ^ 2 * p 1 / (p 0 ^ 4 + p 1 ^ 2)

/-- The coordinate formula for `lineCounterexample`. -/
@[simp] theorem lineCounterexample_apply (p : ℝ²) :
    lineCounterexample p = p 0 ^ 2 * p 1 / (p 0 ^ 4 + p 1 ^ 2) := by rfl

/-- The value of `lineCounterexample` at the origin. -/
theorem lineCounterexample_zero : lineCounterexample 0 = 0 := by simp

/-- The restriction of `lineCounterexample` to any parametrized affine line is continuous. -/
theorem continuous_lineCounterexample_affineLine (a v : ℝ²) :
    Continuous (fun t : ℝ ↦ lineCounterexample (a + t • v)) := by
  have hcoord (i : Fin 2) : Continuous (fun t : ℝ ↦ (a + t • v) i) :=
    (PiLp.continuous_apply 2 _ i).comp (by fun_prop)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases ht : a + t • v = 0
  · have hshift (s : ℝ) : a + s • v = (s - t) • v := calc
      a + s • v = a + t • v + (s - t) • v := by
        rw [add_assoc, ← add_smul, add_comm t, sub_add_cancel]
      _ = (s - t) • v := by rw [ht, zero_add]
    by_cases hv : v 1 = 0
    · have hzero (s : ℝ) : lineCounterexample (a + s • v) = 0 := by
        simp [hshift, hv]
      simp only [hzero]
      exact continuousAt_const
    · have hden (s : ℝ) : 0 < (s - t) ^ 2 * v 0 ^ 4 + v 1 ^ 2 :=
        add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hv)
      have heq (s : ℝ) : lineCounterexample (a + s • v) =
          (s - t) * v 0 ^ 2 * v 1 / ((s - t) ^ 2 * v 0 ^ 4 + v 1 ^ 2) := by
        rcases eq_or_ne s t with rfl | hs
        · simp only [ht, lineCounterexample_zero, sub_self, zero_mul, zero_div]
        simp only [hshift, lineCounterexample_apply, PiLp.smul_apply, smul_eq_mul]
        have hfactor : ((s - t) * v 0) ^ 4 + ((s - t) * v 1) ^ 2 =
            (s - t) ^ 2 * ((s - t) ^ 2 * v 0 ^ 4 + v 1 ^ 2) := by ring
        rw [hfactor]
        field_simp [sub_ne_zero.mpr hs, (hden s).ne']
      simp only [heq]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (hden t).ne'
  · have hd : (a + t • v) 0 ^ 4 + (a + t • v) 1 ^ 2 ≠ 0 := by
      intro hz
      have h := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hz
      apply ht
      ext i
      fin_cases i
      · exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h.1
      · exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h.2
    exact ((hcoord 0 |>.pow 2 |>.mul (hcoord 1)).continuousAt).div
      (((hcoord 0).pow 4).add ((hcoord 1).pow 2)).continuousAt hd

/-- On the parabola `(t, t²)` away from its vertex, `lineCounterexample` equals `1 / 2`. -/
theorem lineCounterexample_parabola_eq_half {t : ℝ} (ht : t ≠ 0) :
    lineCounterexample (toLp 2 ![t, t ^ 2]) = 1 / 2 := by
  simp only [lineCounterexample_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hden : t ^ 4 + (t ^ 2) ^ 2 = 2 * t ^ 4 := by ring
  rw [hden]
  field_simp

/-- The punctured parabola witnesses the failure of Euclidean continuity of
`lineCounterexample` at the origin. -/
theorem not_continuousAt_lineCounterexample : ¬ ContinuousAt lineCounterexample 0 := by
  have hcurve : Continuous (fun t : ℝ ↦ (toLp 2 ![t, t ^ 2] : ℝ²)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> fun_prop
  have hzero : (toLp 2 ![(0 : ℝ), 0 ^ 2] : ℝ²) = 0 := by
    ext i
    fin_cases i <;> norm_num
  intro hf
  have hc : ContinuousAt (fun t : ℝ ↦ lineCounterexample (toLp 2 ![t, t ^ 2])) 0 :=
    hf.comp_of_eq (hcurve.continuousAt (x := 0)) hzero
  have htend : Filter.Tendsto (fun t : ℝ ↦ lineCounterexample (toLp 2 ![t, t ^ 2]))
      (𝓝[≠] 0) (𝓝 0) := by
    have ht := hc.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    simpa only [hzero, lineCounterexample_zero] using ht.tendsto
  have heq : (fun t : ℝ ↦ lineCounterexample (toLp 2 ![t, t ^ 2])) =ᶠ[𝓝[≠] 0]
      fun _ ↦ (1 / 2 : ℝ) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦
      lineCounterexample_parabola_eq_half (by simpa using ht)
  have hhalf : (1 / 2 : ℝ) = 0 :=
    tendsto_const_nhds_iff.mp ((Filter.tendsto_congr' heq).mp htend)
  norm_num at hhalf

/-- The metric obtained by pulling back the `ℓ¹` product metric along the graph of
`lineCounterexample`. -/
@[instance_reducible] noncomputable def lineCounterexampleMetric : MetricSpace ℝ² :=
  MetricSpace.induced (fun p : ℝ² ↦ toLp 1 (p, lineCounterexample p))
    (fun _ _ h ↦ congrArg (fun z : WithLp 1 (ℝ² × ℝ) ↦ z.fst) h) inferInstance

/-- The distance for `lineCounterexampleMetric` is Euclidean distance plus the absolute
difference of the function values. -/
@[simp] theorem lineCounterexampleMetric_dist (p q : ℝ²) :
    @dist _ lineCounterexampleMetric.toDist p q =
      ‖p - q‖ + |lineCounterexample p - lineCounterexample q| := by
  exact (WithLp.prod_dist_eq_of_L1 _ _).trans
    (congrArg₂ (· + ·) (dist_eq_norm _ _) (Real.dist_eq _ _))

/-- The topology of `lineCounterexampleMetric` is strictly finer than the Euclidean topology. -/
theorem lineCounterexampleMetric_topology_lt :
    lineCounterexampleMetric.toUniformSpace.toTopologicalSpace <
      (inferInstance : TopologicalSpace ℝ²) := by
  have hid : Continuous[lineCounterexampleMetric.toUniformSpace.toTopologicalSpace, inferInstance]
      (id : ℝ² → ℝ²) := by
    refine (@Metric.continuous_iff _ _ lineCounterexampleMetric.toPseudoMetricSpace _ _).mpr ?_
    intro p ε hε
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [lineCounterexampleMetric_dist] at hq
    simpa only [id_eq, dist_eq_norm] using (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hq
  refine lt_of_le_not_ge (continuous_id_iff_le.mp hid) fun h ↦ ?_
  have hf : Continuous[lineCounterexampleMetric.toUniformSpace.toTopologicalSpace, inferInstance]
      lineCounterexample := by
    refine (@Metric.continuous_iff _ _ lineCounterexampleMetric.toPseudoMetricSpace _ _).mpr ?_
    intro p ε hε
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [lineCounterexampleMetric_dist] at hq
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hq
  have hrev :
      Continuous[inferInstance, lineCounterexampleMetric.toUniformSpace.toTopologicalSpace]
        (id : ℝ² → ℝ²) := continuous_id_iff_le.mpr h
  have hfrom : Continuous lineCounterexample :=
    @Continuous.comp ℝ² ℝ² ℝ inferInstance
      lineCounterexampleMetric.toUniformSpace.toTopologicalSpace inferInstance
      id lineCounterexample hf hrev
  exact not_continuousAt_lineCounterexample hfrom.continuousAt

/-- The restriction of `lineCounterexample` to an affine line has the usual subspace continuity. -/
theorem continuousOn_lineCounterexample (a v : ℝ²) :
    ContinuousOn lineCounterexample (Set.range (fun t : ℝ ↦ a + t • v)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  suffices Continuous (fun p : Set.range (fun t : ℝ ↦ a + t • v) ↦ lineCounterexample p.val) by
    exact this
  by_cases hv : v = 0
  · have hconst (p : Set.range (fun t : ℝ ↦ a + t • v)) : p.val = a := by
      obtain ⟨t, ht⟩ := p.property
      simpa [hv] using ht.symm
    simp only [hconst]
    exact continuous_const
  · have hi : ∃ i : Fin 2, v i ≠ 0 := by
      by_contra! h
      exact hv (by ext i; exact h i)
    obtain ⟨i, hi⟩ := hi
    have hparam (p : Set.range (fun t : ℝ ↦ a + t • v)) :
        a + ((p.val i - a i) / v i) • v = p.val := by
      obtain ⟨t, ht⟩ := p.property
      rw [← ht]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
        mul_div_cancel_right₀ _ hi]
    have hcoord : Continuous (fun p : Set.range (fun t : ℝ ↦ a + t • v) ↦ p.val i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal
    have hparameter : Continuous (fun p : Set.range (fun t : ℝ ↦ a + t • v) ↦
        (p.val i - a i) / v i) := (hcoord.sub continuous_const).div_const _
    simpa only [Function.comp_def, hparam] using
      (continuous_lineCounterexample_affineLine a v).comp hparameter

/-- The topology induced by `lineCounterexampleMetric` on an affine line is Euclidean. -/
theorem lineCounterexampleMetric_line (a v : ℝ²) :
    TopologicalSpace.induced (fun p : Set.range (fun t : ℝ ↦ a + t • v) ↦ (p : ℝ²))
      lineCounterexampleMetric.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (Set.range (fun t : ℝ ↦ a + t • v))) := by
  apply le_antisymm (induced_mono lineCounterexampleMetric_topology_lt.le)
  refine continuous_iff_le_induced.mp ?_
  have hf := continuousOn_iff_continuous_domRestrict.mp (continuousOn_lineCounterexample a v)
  have hgraph := MetricSpace.isometry_induced
    (fun p : ℝ² ↦ toLp 1 (p, lineCounterexample p))
    (fun _ _ h ↦ congrArg (fun z : WithLp 1 (ℝ² × ℝ) ↦ z.fst) h)
  exact (@Isometry.comp_continuous_iff _ _
    lineCounterexampleMetric.toEMetricSpace.toPseudoEMetricSpace _ _ _ _ hgraph _).mp
      ((WithLp.homeomorphProd 1 ℝ² ℝ).symm.continuous_toFun.comp (continuous_subtypeVal.prodMk hf))

end TauCeti
