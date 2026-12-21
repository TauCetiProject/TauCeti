/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.Graph
import Mathlib.Tactic

/-!
# Linewise continuity and a metric with Euclidean line restrictions

The function `lineCounterexample` is continuous along affine lines
(`continuous_lineCounterexample_affineLine`) but takes the value `1 / 2` on the punctured parabola
(`lineCounterexample_parabola_eq_half`). Pulling back the sum metric along its graph gives
a `TauCeti.MetricSpace.graphMetric`, with the usual line topologies and a strictly finer ambient
topology.
-/

public section

open WithLp
open scoped Topology

namespace TauCeti.Examples.LinewiseContinuity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The function `x²y / (x⁴ + y²)` on the Euclidean plane, zero at the origin by `div_zero`. -/
noncomputable def lineCounterexample (p : ℝ²) : ℝ :=
  p 0 ^ 2 * p 1 / (p 0 ^ 4 + p 1 ^ 2)

/-- The coordinate formula for `lineCounterexample`. -/
@[simp] theorem lineCounterexample_apply (p : ℝ²) :
    lineCounterexample p = p 0 ^ 2 * p 1 / (p 0 ^ 4 + p 1 ^ 2) := by rfl

/-- The value of `lineCounterexample` at the origin. -/
theorem lineCounterexample_zero : lineCounterexample 0 = 0 := by simp

/-- The denominator of `lineCounterexample` is nonzero away from the origin. -/
theorem lineCounterexample_denominator_ne_zero {p : ℝ²} (hp : p ≠ 0) : p 0 ^ 4 + p 1 ^ 2 ≠ 0 := by
  intro h
  have hz : p 0 ^ 4 = 0 ∧ p 1 ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg_left (by positivity) (by positivity)).mp h
  apply hp
  ext i
  fin_cases i
  · simpa using hz.1
  · simpa using hz.2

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
  · have hd := lineCounterexample_denominator_ne_zero ht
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

/-- The graph metric of `lineCounterexample` has strictly finer topology than the Euclidean
metric. -/
theorem graphMetric_lineCounterexample_topology_lt :
    (TauCeti.MetricSpace.graphMetric lineCounterexample).toUniformSpace.toTopologicalSpace <
      (inferInstance : TopologicalSpace ℝ²) :=
  lt_of_le_of_ne (TauCeti.MetricSpace.graphMetric_topology_le lineCounterexample) fun h ↦ by
    have hf := (TauCeti.MetricSpace.graphMetric_topology_eq_iff_continuous lineCounterexample).mp h
    exact not_continuousAt_lineCounterexample hf.continuousAt

/-- On each affine line, `lineCounterexample` is continuous for the Euclidean subspace topology. -/
theorem continuousOn_lineCounterexample_affineLine (a v : ℝ²) :
    ContinuousOn lineCounterexample (Set.range (fun t : ℝ ↦ a + t • v)) :=
  (continuous_lineCounterexample_affineLine a v).continuousOn_range_affineLine

/-- The graph metric of `lineCounterexample` induces the Euclidean topology on each affine line. -/
theorem induced_graphMetric_lineCounterexample_affineLine_eq (a v : ℝ²) :
    TopologicalSpace.induced (fun p : Set.range (fun t : ℝ ↦ a + t • v) ↦ (p : ℝ²))
      (TauCeti.MetricSpace.graphMetric lineCounterexample).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (Set.range (fun t : ℝ ↦ a + t • v))) :=
  TauCeti.MetricSpace.induced_graphMetric_eq_of_continuousOn
    (continuousOn_lineCounterexample_affineLine a v)

end TauCeti.Examples.LinewiseContinuity
