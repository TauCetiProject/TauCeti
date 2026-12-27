/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Compact
import TauCeti.Probability.Process.SkorokhodSpace.Tight

/-!
# Checks: tight sets of laws of càdlàg paths

These examples check the characterizations `TauCeti.Cadlag.isTightMeasureSet_iff`,
`Dense.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus` and
`TauCeti.Cadlag.isTightMeasureSet_iff_map_eval_zero_and_maxJump_and_cadlagModulus` on point masses.

* The point masses at the paths `1_{[1 + 1 / (n + 1), ∞)}` are tight. Those at the spikes
  `1_{[1, 1 + 1 / (n + 1))}` are not: all their values lie in `[0, 1]`, but their modulus is not
  controlled.
* The point masses at constant paths `a n` satisfy the condition on the modulus for every sequence
  `a`, and are tight iff the `a n` lie in a compact set. So compact containment cannot be omitted
  (`a n = n`), and boundedness of the values cannot replace it (an orthonormal sequence).
* In the incomplete space `(0, ∞)`, the point masses at the paths `t ↦ max |t - 1| (1 / (n + 1))`
  satisfy the condition on the modulus and have tight laws at every time `t ≠ 1`, but are not tight.
  So completeness cannot be omitted in the second characterization.
* The paths `a n 1_{[1, ∞)}` vanish at time `0`, and their modulus vanishes for `δ < 1`. For the
  real numbers `a n = n` their point masses are not tight, so the condition on the largest jump
  cannot be omitted in the third characterization. For an orthonormal sequence the largest jumps are
  at most `1` and the point masses are not tight either, so the assumption that closed balls are
  compact cannot be omitted there.
-/

open Filter MeasureTheory Set TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped ENNReal NNReal Topology

public noncomputable section

namespace TauCeti.Examples.SkorokhodTight

-- The point masses at `1_{[1 + 1 / (n + 1), ∞)}` are tight.
example : IsTightMeasureSet
    (range fun n : ℕ ↦ Measure.dirac (unitStep (1 + 1 / ((n : ℝ≥0) + 1)))) :=
  (tendsto_unitStep one_pos).isTightMeasureSet_range_dirac

/-- If `1 / (n + 1) ≤ δ`, then the spike `1_{[1, 1 + 1 / (n + 1))}` has modulus at least `1` at gap
`δ` and horizon `2`. -/
theorem one_le_cadlagModulus_spike {δ : ℝ≥0} {n : ℕ} (hn : 1 / ((n : ℝ≥0) + 1) ≤ δ) :
    1 ≤ cadlagModulus (spike n) δ 2 := by
  refine le_cadlagModulus_of_le_edist (a := 1) (b := 1 + 1 / ((n : ℝ≥0) + 1)) one_lt_two
    le_self_add (by gcongr) (fun s hs ↦ ⟨s, ⟨le_rfl, hs⟩, ?_⟩) ?_
  · simp [spike_apply, unitStep_apply, not_le.2 hs, edist_dist]
  · simp [spike_apply, unitStep_apply, edist_dist]

-- The point masses at the spikes satisfy compact containment, but not the condition on the modulus.
example (n : ℕ) (t : ℝ≥0) : spike n t ∈ Icc (0 : ℝ) 1 := by
  rw [spike_apply, unitStep_apply]
  split_ifs <;> simp

/-- The point masses at the spikes `1_{[1, 1 + 1 / (n + 1))}` are not tight. -/
theorem not_isTightMeasureSet_range_dirac_spike :
    ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (spike n)) := fun h ↦ by
  obtain ⟨δ, hδ, hδn⟩ := (isTightMeasureSet_iff.1 h).2 2 two_pos 1 (1 / 2) one_pos (by simp)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hle := hδn _ (mem_range_self n)
  rw [Measure.dirac_apply_of_mem (one_le_cadlagModulus_spike hn.le)] at hle
  exact hle.not_gt (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)

-- The point masses at constant paths satisfy the condition on the modulus, whatever their values.
example {E : Type*} [PseudoEMetricSpace E] (a : E) (δ : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) :
    cadlagModulus (const a) δ T = 0 := by
  simp [hT]

-- Compact containment is needed: the constant paths `n` leave every compact set.
example : ¬IsTightMeasureSet (range fun n : ℕ ↦ Measure.dirac (const (n : ℝ))) := fun h ↦ by
  obtain ⟨K, hK, hKn⟩ := isTightMeasureSet_range_dirac_const_iff.1 h
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact (hC _ (hKn n)).not_gt (by simpa using hn)

-- Boundedness of the values is not enough: constant paths at the vectors of an orthonormal sequence
-- stay at distance `1` from `0`, but their point masses are not tight.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ℕ → H}
    (he : Orthonormal ℝ e) : (∀ n, ‖e n‖ = 1) ∧
      ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (const (e n))) := by
  refine ⟨he.1, fun h ↦ ?_⟩
  borelize H
  exact not_isTightMeasureSet_range_dirac_of_pairwise_le_dist (Real.sqrt_pos.2 two_pos)
    (fun i j hij ↦ (he.dist_eq_sqrt_two hij).ge)
    (isTightMeasureSet_range_dirac_iff.2 (isTightMeasureSet_range_dirac_const_iff.1 h))

/-- The path `t ↦ max |t - 1| (1 / (n + 1))`, with values in `(0, ∞)`. -/
def cutPath (n : ℕ) : Cadlag (Ioi (0 : ℝ)) :=
  ofContinuous ⟨fun t ↦ ⟨max |(t : ℝ) - 1| (1 / ((n : ℝ) + 1)),
    lt_max_of_lt_right Nat.one_div_pos_of_nat⟩, by fun_prop⟩

/-- The values of `t ↦ max |t - 1| (1 / (n + 1))`. -/
theorem coe_cutPath_apply (n : ℕ) (t : ℝ≥0) :
    (cutPath n t : ℝ) = max |(t : ℝ) - 1| (1 / ((n : ℝ) + 1)) := by
  simp [cutPath]

/-- The same path, seen as a real path. -/
def realCutPath (n : ℕ) : Cadlag ℝ :=
  ⟨Subtype.val ∘ cutPath n, (cutPath n).isCadlag.continuous_comp continuous_subtypeVal⟩

/-- The values of the real path `t ↦ max |t - 1| (1 / (n + 1))`. -/
theorem realCutPath_apply (n : ℕ) (t : ℝ≥0) :
    realCutPath n t = max |(t : ℝ) - 1| (1 / ((n : ℝ) + 1)) :=
  coe_cutPath_apply n t

/-- Among real paths, the paths `t ↦ max |t - 1| (1 / (n + 1))` converge to `t ↦ |t - 1|`. The limit
vanishes at `1`, so it is not a path in `(0, ∞)`. -/
theorem tendsto_realCutPath :
    Tendsto realCutPath atTop (𝓝 (ofContinuous ⟨fun t ↦ |(t : ℝ) - 1|, by fun_prop⟩)) := by
  refine tendsto_of_tendstoLocallyUniformly (TendstoUniformly.tendstoLocallyUniformly ?_)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with n hn t
  have hpos : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  simp only [realCutPath_apply, coe_ofContinuous, ContinuousMap.coe_mk]
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_max_left _ _)), sub_lt_iff_lt_add]
  exact max_lt (by linarith) (by linarith [abs_nonneg ((t : ℝ) - 1)])

-- Completeness is needed to replace compact containment by tightness at a dense set of times. The
-- point masses at the paths `cutPath n` in `(0, ∞)` satisfy the condition on the modulus.
example {T : ℝ≥0} (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, Measure.dirac (cutPath n) {x | ε ≤ cadlagModulus x δ T} = 0 := by
  have hcompact : IsCompact (closure (range realCutPath)) :=
    tendsto_realCutPath.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  obtain ⟨δ, hδε, hδ⟩ := ((((isCompact_closure_iff.1 hcompact).2 T hT).eventually_lt_const hε).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  have hcoe : ⇑(realCutPath n) = Subtype.val ∘ cutPath n := rfl
  have hle : cadlagModulus (cutPath n) δ T < ε := by
    rw [← isometry_subtypeVal.cadlagModulus_comp, ← hcoe]
    exact (le_iSup₂_of_le _ (mem_range_self n) le_rfl).trans_lt hδε
  simp [Measure.dirac_apply, hle]

-- Their values at every time `t ≠ 1` have tight laws.
example {t : ℝ≥0} (ht : t ≠ 1) :
    IsTightMeasureSet (range fun n ↦ (Measure.dirac (cutPath n)).map fun x ↦ x t) := by
  have hpos : 0 < |(t : ℝ) - 1| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast ht))
  have hlim : Tendsto (fun n ↦ cutPath n t) atTop (𝓝 ⟨|(t : ℝ) - 1|, hpos⟩) := by
    refine tendsto_subtype_rng.2 ?_
    simp only [coe_cutPath_apply]
    simpa only [max_eq_left hpos.le] using
      (tendsto_const_nhds (x := |(t : ℝ) - 1|)).max
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [Measure.map_dirac' (measurable_eval t)]
  exact hlim.isTightMeasureSet_range_dirac

-- But they are not tight: their values `1 / (n + 1)` at time `1` leave every compact subset of
-- `(0, ∞)`.
example : ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (cutPath n)) := fun h ↦ by
  have ht := h.cadlag_map_eval 1
  simp only [← range_comp, Function.comp_def, Measure.map_dirac' (measurable_eval 1)] at ht
  obtain ⟨K, hK, hmem⟩ := ht.exists_isCompact_forall_mem_of_dirac
  obtain ⟨y, -, hy⟩ := hK.exists_isMinOn (f := Subtype.val) ⟨_, hmem 0⟩
    continuous_subtypeVal.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 y.property)
  have hle := isMinOn_iff.1 hy _ (hmem n)
  rw [coe_cutPath_apply] at hle
  refine (hle.trans_eq ?_).not_gt hn
  simp [Nat.cast_add_one_pos n |>.le]

/-- The path `a 1_{[1, ∞)}`. -/
def jumpAtOne {E : Type*} [TopologicalSpace E] [Zero E] (a : E) : Cadlag E :=
  stepPath 1 fun j ↦ if j = 0 then 0 else a

/-- The path `a 1_{[1, ∞)}` vanishes before time `1` and takes the value `a` from then on. -/
@[simp]
theorem jumpAtOne_apply {E : Type*} [TopologicalSpace E] [Zero E] (a : E) (t : ℝ≥0) :
    jumpAtOne a t = if 1 ≤ t then a else 0 := by
  simp [jumpAtOne, ← not_le]

/-- If the point masses at the paths `a i 1_{[1, ∞)}` are tight, then so are those at the `a i`. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.range_dirac_of_jumpAtOne {ι E : Type*}
    [PseudoEMetricSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E] {a : ι → E}
    (h : IsTightMeasureSet (range fun i ↦ Measure.dirac (jumpAtOne (a i)))) :
    IsTightMeasureSet (range fun i ↦ Measure.dirac (a i)) := by
  simpa [← range_comp, Function.comp_def, Measure.map_dirac' (measurable_eval 1)] using
    h.cadlag_map_eval 1

-- Whatever `a` is, the path `a 1_{[1, ∞)}` starts at `0`, and its modulus vanishes for `δ < 1`.
example {E : Type*} [PseudoEMetricSpace E] [Zero E] (a : E) {δ T : ℝ≥0} (hδ : δ < 1) (hT : 0 < T) :
    jumpAtOne a 0 = 0 ∧ cadlagModulus (jumpAtOne a) δ T = 0 :=
  ⟨by simp, cadlagModulus_stepPath_eq_zero _ (by simpa using hδ) hT⟩

-- The condition on the largest jump is needed: the point masses at the paths `n 1_{[1, ∞)}` are not
-- tight.
example : ¬IsTightMeasureSet (range fun n : ℕ ↦ Measure.dirac (jumpAtOne (n : ℝ))) := fun h ↦ by
  obtain ⟨K, hK, hKn⟩ :=
    h.range_dirac_of_jumpAtOne.exists_isCompact_forall_mem_of_dirac
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact (hC _ (hKn n)).not_gt (by simpa using hn)

-- The closed balls have to be compact: for an orthonormal sequence `e` in a real inner product
-- space, complete or not, the jumps of the paths `e n 1_{[1, ∞)}` are at most `1`, but the point
-- masses at these paths are not tight.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ℕ → H}
    (he : Orthonormal ℝ e) : (∀ n T, (jumpAtOne (e n)).maxJump T ≤ 1) ∧
      ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (jumpAtOne (e n))) := by
  refine ⟨fun n T ↦ ?_, fun h ↦ ?_⟩
  · rw [jumpAtOne, maxJump_stepPath]
    refine NNReal.coe_le_one.2 (Finset.sup_le fun j _ ↦ ?_)
    rcases j with _ | j <;> simp [← NNReal.coe_le_one, he.1 n]
  · borelize H
    exact not_isTightMeasureSet_range_dirac_of_pairwise_le_dist (Real.sqrt_pos.2 two_pos)
      (fun i j hij ↦ (he.dist_eq_sqrt_two hij).ge) h.range_dirac_of_jumpAtOne

end TauCeti.Examples.SkorokhodTight
