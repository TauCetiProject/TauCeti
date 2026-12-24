/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
public import TauCeti.Topology.ContinuousMap.Interpolate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Basic.NNReal.Floor
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Step paths on the unit interval and linear interpolation

For a sequence `s : ℕ → E` and a speed `c ≥ 0`, `TauCeti.CadlagUnit.unitStepPath c s` is the càdlàg
path `t ↦ s ⌊c t⌋` on the unit interval. It is the restriction to `[0,1]` of the half-line step path
`TauCeti.Cadlag.stepPath c s`, and the rescaled restriction to `[0, t]` of a step path of speed `c`
is the step path of speed `c t`. It is a continuous function of the sequence, hence a measurable one
when `E` is second countable.

For a real sequence `w` and an integer speed `n`, the step path can be compared with the polygonal
path `TauCeti.interpolate n w` through the points `(j / n, w j)`, `j ≤ n`: their distance is at most
the largest increment `|w (j + 1) - w j|`, `j < n`. So if the largest increments of random sequences
tend to `0` in probability and the polygonal paths converge in law in `D([0,1]; ℝ)`, the step paths
converge in law to the same limit. This transfers invariance principles from continuous polygonal
paths to step paths.

## Main declarations

* `TauCeti.CadlagUnit.unitStepPath`: the step path of a sequence.
* `TauCeti.CadlagUnit.continuous_unitStepPath`, `TauCeti.CadlagUnit.measurable_unitStepPath`: its
  dependence on the sequence.
* `TauCeti.CadlagUnit.leftLim_unitStepPath`, `TauCeti.CadlagUnit.iInf_unitStepPath`: its left limits
  and its infimum.
* `TauCeti.CadlagUnit.dist_unitStepPath_apply_interpolate_apply_le`,
  `TauCeti.CadlagUnit.dist_unitStepPath_ofContinuous_interpolate_le`: the uniform distance and the
  distance in `D([0,1]; ℝ)` to the polygonal path.
* `TauCeti.CadlagUnit.tendstoInProbability_dist_unitStepPath_ofContinuous_interpolate`,
  `TauCeti.CadlagUnit.tendstoInDistribution_unitStepPath_of_interpolate`: the consequences for
  random sequences.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999: §8, (8.5),
  for the polygonal path of a random walk, and §14, (14.1), p. 146, for its step path.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal unitInterval

namespace TauCeti

namespace CadlagUnit

variable {E : Type*}

section Basic

variable [TopologicalSpace E]

/-- The step path `t ↦ s ⌊c t⌋` of the sequence `s` on the unit interval, run at speed `c`. -/
noncomputable def unitStepPath (c : ℝ≥0) (s : ℕ → E) : CadlagUnit E :=
  Cadlag.restrictUnit 1 (Cadlag.stepPath c s)

variable (c : ℝ≥0) (s : ℕ → E)

/-- The value of the step path at time `t` is the term of index `⌊c t⌋`. -/
@[simp] theorem unitStepPath_apply (t : I) :
    unitStepPath c s t = s ⌊c * unitInterval.toNNReal t⌋₊ := by
  simp [unitStepPath]

/-- The value of the step path at time `t`, with the index `⌊c t⌋` computed in `ℝ`. -/
theorem unitStepPath_apply_eq_natFloor_coe (t : I) : unitStepPath c s t = s ⌊(c : ℝ) * t⌋₊ := by
  rw [unitStepPath_apply, ← NNReal.natFloor_coe, NNReal.coe_mul, unitInterval.coe_toNNReal]

/-- At speed `0`, the step path stays at the first term. -/
@[simp] theorem unitStepPath_zero : unitStepPath 0 s = const (s 0) := by
  ext t
  simp

/-- The step path of a constant sequence is constant. -/
@[simp] theorem unitStepPath_const (e : E) : unitStepPath c (fun _ ↦ e) = const e := by
  ext t
  simp

variable {c s}

/-- On the unit interval, the step path of speed `c` only depends on the terms of index at most
`c`. -/
theorem unitStepPath_congr {s' : ℕ → E} (h : ∀ j : ℕ, j ≤ c → s j = s' j) :
    unitStepPath c s = unitStepPath c s' := by
  ext t
  rw [unitStepPath_apply, unitStepPath_apply]
  exact h _ ((Nat.floor_le zero_le).trans
    (mul_le_of_le_one_right' (unitInterval.toNNReal_le_one t)))

/-- The left limit of the step path at time `t` is the term of index `⌈c t⌉ - 1`; at `t = 0`, where
the left limit is the value, this is the first term. -/
@[simp] theorem leftLim_unitStepPath [T1Space E] (t : I) :
    Function.leftLim (unitStepPath c s) t = s (⌈c * unitInterval.toNNReal t⌉₊ - 1) := by
  refine (leftLim_eq_of_map_eq ?_ (by simp)).trans (Cadlag.leftLim_stepPath s _)
  rw [← unitInterval.map_toNNReal_nhdsLT, map_map]
  exact congrArg (map · _) (funext fun u ↦ by simp)

/-- If `s i` is the least of the terms `s j`, `j ≤ c`, it is the infimum of the step path. -/
theorem iInf_unitStepPath [ConditionallyCompleteLattice E] {i : ℕ} (hi : i ≤ c)
    (h : ∀ j : ℕ, j ≤ c → s i ≤ s j) : ⨅ t, unitStepPath c s t = s i := by
  refine IsLeast.csInf_eq ⟨?_, forall_mem_range.2 fun t ↦ ?_⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp [Nat.cast_eq_zero.1 (nonpos_iff_eq_zero.1 hi)]⟩
    · refine ⟨⟨i / c, by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) c.coe_nonneg⟩, ?_⟩
      beta_reduce
      rw [unitStepPath_apply_eq_natFloor_coe, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hc),
        Nat.floor_natCast]
  · rw [unitStepPath_apply]
    exact h _ ((Nat.floor_le zero_le).trans
      (mul_le_of_le_one_right' (unitInterval.toNNReal_le_one t)))

end Basic

end CadlagUnit

/-- The rescaled restriction to `[0, t]` of a step path of speed `c` is a step path of speed
`c t`. -/
@[simp] theorem Cadlag.restrictUnit_stepPath {E : Type*} [TopologicalSpace E] (t c : ℝ≥0)
    (s : ℕ → E) : restrictUnit t (stepPath c s) = CadlagUnit.unitStepPath (c * t) s := by
  ext u
  simp [mul_assoc]

namespace CadlagUnit

section Sequence

variable {E : Type*} [PseudoEMetricSpace E]

/-- The step path on the unit interval is a continuous function of the sequence, for the product
topology on sequences and the J1 topology on paths. -/
theorem continuous_unitStepPath (c : ℝ≥0) :
    Continuous (unitStepPath c : (ℕ → E) → CadlagUnit E) := by
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_of_tendstoUniformly ?_
  have h := (Cadlag.tendstoUniformlyOn_stepPath (tendsto_id (x := 𝓝 s)) c 1).comp
    unitInterval.toNNReal
  have huniv : unitInterval.toNNReal ⁻¹' Iic 1 = univ :=
    eq_univ_of_forall unitInterval.toNNReal_le_one
  rw [huniv, tendstoUniformlyOn_univ] at h
  have hcoe (s : ℕ → E) : ⇑(unitStepPath c s) = Cadlag.stepPath c s ∘ unitInterval.toNNReal := by
    ext t
    simp
  simpa only [hcoe, id_eq] using h

/-- For second countable `E`, the step path on the unit interval is a measurable function of the
sequence, for the product σ-algebra on sequences. -/
theorem measurable_unitStepPath [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (c : ℝ≥0) :
    Measurable (unitStepPath c : (ℕ → E) → CadlagUnit E) :=
  (continuous_unitStepPath c).measurable

end Sequence

/-! ### Comparison with the polygonal path -/

/-- If consecutive terms of `w 0, …, w n` differ by at most `M`, where `M ≥ 0`, the step path
`t ↦ w ⌊n t⌋` and the polygonal path through the points `(j / n, w j)` are at distance at most `M`
at every time. -/
theorem dist_unitStepPath_apply_interpolate_apply_le {n : ℕ} {w : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j < n, |w (j + 1) - w j| ≤ M) (t : I) :
    dist (unitStepPath n w t) (interpolate n w t) ≤ M := by
  rw [unitStepPath_apply_eq_natFloor_coe, NNReal.coe_natCast, dist_comm, Real.dist_eq]
  exact abs_interpolate_apply_sub_le hM h t

/-- **Step path and polygonal path.** If consecutive terms of `w 0, …, w n` differ by at most `M`,
where `M ≥ 0`, the step path `t ↦ w ⌊n t⌋` and the polygonal path through the points `(j / n, w j)`
are at distance at most `M` in `D([0,1]; ℝ)`. -/
theorem dist_unitStepPath_ofContinuous_interpolate_le {n : ℕ} {w : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j < n, |w (j + 1) - w j| ≤ M) :
    dist (unitStepPath n w) (ofContinuous (interpolate n w)) ≤ M :=
  dist_le_of_forall_dist_le fun t ↦ by
    simpa only [coe_ofContinuous] using dist_unitStepPath_apply_interpolate_apply_le hM h t

/-- The step path of speed `n` can be read off from the polygonal path: both have the values
`w j` at the times `j / n`, `j ≤ n`. -/
@[simp] theorem unitStepPath_interpolate (n : ℕ) (w : ℕ → ℝ) :
    unitStepPath n (fun j ↦ interpolate n w (projIcc 0 1 zero_le_one ((j : ℝ) / n))) =
      unitStepPath n w :=
  unitStepPath_congr fun _ hj ↦
    interpolate_apply_of_mul_eq w (natCast_mul_projIcc_div (by exact_mod_cast hj))

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {n : ι → ℕ} {w : ∀ i, Ω i → ℕ → ℝ}

/-- If the largest increment of the first `n i` steps of the random sequences `w i` tends to `0` in
probability, so does the distance between their step paths and their polygonal paths. -/
theorem tendstoInProbability_dist_unitStepPath_ofContinuous_interpolate
    (hmax : TendstoInProbability μ (fun i ω ↦ ⨆ j : Fin (n i), |w i ω (j + 1) - w i ω j|) l 0) :
    TendstoInProbability μ
      (fun i ω ↦ dist (unitStepPath (n i) (w i ω)) (ofContinuous (interpolate (n i) (w i ω)))) l
      0 := by
  refine hmax.of_dist_le (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
  have h0 : 0 ≤ ⨆ j : Fin (n i), |w i ω (j + 1) - w i ω j| := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_dist, abs_of_nonneg h0]
  exact dist_unitStepPath_ofContinuous_interpolate_le h0 fun j hj ↦
    Finite.le_ciSup (fun j : Fin (n i) ↦ |w i ω (j + 1) - w i ω j|) ⟨j, hj⟩

/-- **Convergence in law of step paths from polygonal paths.** If the polygonal paths of random
sequences converge in law in `D([0,1]; ℝ)` and the largest increments tend to `0` in probability,
the step paths converge in law to the same limit. -/
theorem tendstoInDistribution_unitStepPath_of_interpolate [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → CadlagUnit ℝ}
    (hpoly : TendstoInDistribution (fun i ω ↦ ofContinuous (interpolate (n i) (w i ω))) l Z μ μ')
    (hmax : TendstoInProbability μ (fun i ω ↦ ⨆ j : Fin (n i), |w i ω (j + 1) - w i ω j|) l 0) :
    TendstoInDistribution (fun i ω ↦ unitStepPath (n i) (w i ω)) l Z μ μ' := by
  refine hpoly.of_tendstoInProbability_dist (fun i ↦ ?_)
    (tendstoInProbability_dist_unitStepPath_ofContinuous_interpolate hmax)
  -- The step path is a continuous function of the polygonal path.
  have hcont : Continuous fun g : C(I, ℝ) ↦
      unitStepPath (n i) fun j ↦ g (projIcc 0 1 zero_le_one ((j : ℝ) / n i)) :=
    (continuous_unitStepPath _).comp (continuous_pi fun _ ↦ continuous_eval_const _)
  have hg : AEMeasurable (fun ω ↦ interpolate (n i) (w i ω)) (μ i) :=
    isClosedEmbedding_ofContinuous.measurableEmbedding.aemeasurable_comp_iff.1
      (hpoly.forall_aemeasurable i)
  simpa only [Function.comp_def, unitStepPath_interpolate] using
    hcont.measurable.comp_aemeasurable hg

end CadlagUnit

end TauCeti
