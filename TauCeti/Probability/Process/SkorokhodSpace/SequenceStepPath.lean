/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump
public import TauCeti.Topology.Order.Cadlag.Modulus
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Topology.Algebra.Order.Floor
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The step path of a sequence

For a sequence `s : ℕ → E` and a speed `c ≥ 0`, `TauCeti.Cadlag.stepPath c s` is the càdlàg path
`t ↦ s ⌊c t⌋` on the half-line. For `c > 0` it reads the terms of `s` one after the other, each for
a time `1 / c`; at speed `0` it is constant. With `s` the partial sums of a random walk, divided by
a normalizing constant, these are the paths whose convergence in law is the subject of functional
limit theorems such as Donsker's.

For `c > 0`, the path can jump only at the times `(j + 1) / c`, where its jump has size
`dist (s j) (s (j + 1))`; the largest jump on `[0, T]` is thus the largest of these distances with
`j < ⌊c T⌋`. For a real sequence, the running supremum of the path is the step path of the running
maxima of the sequence, and its first-passage time above a level `a` is `j / c`, where `j` is the
first index with `a < s j`, or `∞` if there is no such index.

On a bounded time interval the path only depends on finitely many terms of the sequence, so it is a
continuous function of the sequence for the product topology. When `E` is second countable it is
therefore a measurable one: the step path of a random sequence is a random càdlàg path.

The step paths `TauCeti.Cadlag.finStepPath` have finitely many jumps, at arbitrary times.

## Main declarations

* `TauCeti.Cadlag.stepPath`: the step path of a sequence.
* `TauCeti.Cadlag.continuousAt_stepPath`, `TauCeti.Cadlag.leftLim_stepPath`,
  `TauCeti.Cadlag.jumpSize_stepPath`, `TauCeti.Cadlag.maxJump_stepPath`: its jumps.
* `TauCeti.Cadlag.maxJump_stepPath_sum_range`: the largest jump of the step path of partial sums.
* `TauCeti.Cadlag.runningSup_stepPath`, `TauCeti.Cadlag.firstPassage_stepPath`,
  `TauCeti.Cadlag.firstPassage_stepPath_eq_div`: its running supremum and its first-passage times,
  for a real sequence.
* `TauCeti.Cadlag.cadlagModulus_stepPath_eq_zero`: its càdlàg modulus `w'(·, δ, T)` vanishes for
  `c δ < 1` and `T > 0`.
* `TauCeti.Cadlag.continuous_stepPath`, `TauCeti.Cadlag.measurable_stepPath`: its dependence on the
  sequence.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §14, (14.1),
  p. 146: the normalized step path of a random walk.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Cadlag

variable {E : Type*}

section Basic

variable [TopologicalSpace E]

/-- The step path `t ↦ s ⌊c t⌋` of the sequence `s`, run at speed `c`. -/
noncomputable def stepPath (c : ℝ≥0) (s : ℕ → E) : Cadlag E :=
  ⟨fun t ↦ s ⌊c * t⌋₊, (Nat.isCadlag_floor.comp_monotone mul_right_mono
    (continuous_const_mul c)).continuous_comp continuous_of_discreteTopology⟩

variable (c : ℝ≥0) (s : ℕ → E) (t : ℝ≥0)

/-- The value of the step path at time `t` is the term of index `⌊c t⌋`. -/
@[simp] theorem stepPath_apply : stepPath c s t = s ⌊c * t⌋₊ := (rfl)

/-- At speed `0`, the step path stays at the first term. -/
@[simp] theorem stepPath_zero : stepPath 0 s = const (s 0) := by
  ext t
  simp

/-- The step path of a constant sequence is constant. -/
@[simp] theorem stepPath_const (e : E) : stepPath c (fun _ ↦ e) = const e := by
  ext t
  simp

/-- Just before time `t`, the step path is at the term of index `⌈c t⌉ - 1`. -/
theorem eventually_stepPath_eq_nhdsLT : ∀ᶠ u in 𝓝[<] t, stepPath c s u = s (⌈c * t⌉₊ - 1) := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have h : Tendsto (c * ·) (𝓝[<] t) (𝓝[<] (c * t)) := TendstoNhdsWithinIio.const_mul hc tendsto_id
  filter_upwards [h.eventually (Nat.eventually_floor_eq_ceil_sub_one_nhdsLT _)] with u hu
  rw [stepPath_apply, hu]

variable {c t}

/-- The step path can only jump at the times `t` for which `c t` is a positive integer. -/
theorem continuousAt_stepPath (h : ∀ j : ℕ, c * t ≠ j + 1) : ContinuousAt (stepPath c s) t := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [((continuous_const_mul c).tendsto t).eventually (eventually_natFloor_eq h)]
    with u hu
  rw [stepPath_apply, stepPath_apply, hu]

/-- The left limit of the step path at time `t` is the term of index `⌈c t⌉ - 1`; at `t = 0`, where
the left limit is the value, this is the first term. -/
@[simp] theorem leftLim_stepPath [T1Space E] (t : ℝ≥0) :
    leftLim (stepPath c s) t = s (⌈c * t⌉₊ - 1) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [leftLim_eq_of_isBot IsBotZeroClass.isBot_zero]
    simp
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact (tendsto_const_nhds_iff.1 (((stepPath c s).isCadlag.tendsto_nhdsLT_leftLim t).congr'
    (eventually_stepPath_eq_nhdsLT c s t))).symm

end Basic

section Jumps

variable [PseudoMetricSpace E] (c : ℝ≥0) (s : ℕ → E)

/-- The jump of the step path at time `t` leads from the term of index `⌈c t⌉ - 1` to the term of
index `⌊c t⌋`. These indices differ only if `c t` is a positive integer. -/
@[simp] theorem jumpSize_stepPath (t : ℝ≥0) :
    (stepPath c s).jumpSize t = dist (s (⌈c * t⌉₊ - 1)) (s ⌊c * t⌋₊) := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [jumpSize_eq_dist, ← stepPath_apply c s t]
  refine tendsto_nhds_unique
    (((stepPath c s).isCadlag.tendsto_nhdsLT_leftLim t).dist tendsto_const_nhds) ?_
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_stepPath_eq_nhdsLT c s t] with u hu
  rw [hu]

variable {c}

/-- At time `(j + 1) / c`, the jump size of the step path is the distance between the terms of index
`j` and `j + 1`. It vanishes if they are at distance `0`. -/
theorem jumpSize_stepPath_natCast_add_one_div (hc : c ≠ 0) (j : ℕ) :
    (stepPath c s).jumpSize ((j + 1) / c) = dist (s j) (s (j + 1)) := by
  have h : c * ((j + 1) / c) = ((j + 1 : ℕ) : ℝ≥0) := by
    rw [mul_div_cancel₀ _ hc, Nat.cast_add_one]
  rw [jumpSize_stepPath, h, Nat.ceil_natCast, Nat.floor_natCast, Nat.add_sub_cancel]

/-- The largest jump of the step path on `[0, T]` is the largest distance between consecutive terms
`s j` and `s (j + 1)` with `j < ⌊c T⌋`. It is `0` if `c T < 1`, where there is no such `j`. -/
@[simp] theorem maxJump_stepPath (T : ℝ≥0) :
    (stepPath c s).maxJump T =
      ((Finset.range ⌊c * T⌋₊).sup fun j ↦ nnDist (s j) (s (j + 1)) : ℝ≥0) := by
  refine le_antisymm (maxJump_le_iff.2 fun t ht ↦ ?_) ?_
  · rw [jumpSize_stepPath, ← coe_nnDist, NNReal.coe_le_coe]
    rcases (Nat.floor_le_ceil (c * t)).lt_or_eq with h | h
    · have hceil := Nat.ceil_le_floor_add_one (c * t)
      have hindex : ⌈c * t⌉₊ - 1 = ⌊c * t⌋₊ := by omega
      simp [hindex]
    · have hle : ⌊c * t⌋₊ ≤ ⌊c * T⌋₊ := Nat.floor_mono (mul_right_mono ht)
      rw [← h]
      generalize ⌊c * t⌋₊ = k at hle ⊢
      rcases k with _ | j
      · simp
      · exact Finset.le_sup (f := fun j ↦ nnDist (s j) (s (j + 1))) (Finset.mem_range.2 hle)
  · lift (stepPath c s).maxJump T to ℝ≥0 using maxJump_nonneg _ T with M hM
    refine NNReal.coe_le_coe.2 (Finset.sup_le fun j hj ↦ ?_)
    have hj' : j + 1 ≤ ⌊c * T⌋₊ := Finset.mem_range.1 hj
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hj
    rw [← NNReal.coe_le_coe, coe_nnDist, hM,
      ← jumpSize_stepPath_natCast_add_one_div s hc]
    refine le_maxJump _ ((div_le_iff₀' (pos_iff_ne_zero.2 hc)).2 ?_)
    exact_mod_cast (Nat.le_floor_iff' j.succ_ne_zero).1 hj'

/-- The largest jump on `[0, T]` of the step path of the partial sums of `f` is the largest norm
`‖f j‖` with `j < ⌊c T⌋`, and `0` if there is no such `j`. -/
theorem maxJump_stepPath_sum_range {E : Type*} [SeminormedAddCommGroup E] (c : ℝ≥0) (f : ℕ → E)
    (T : ℝ≥0) : (stepPath c fun j ↦ ∑ i ∈ Finset.range j, f i).maxJump T =
      ((Finset.range ⌊c * T⌋₊).sup fun j ↦ ‖f j‖₊ : ℝ≥0) := by
  simp [Finset.sum_range_succ, nnDist_eq_nnNorm]

end Jumps

section Real

variable (c : ℝ≥0) (s : ℕ → ℝ)

/-- The running supremum of the step path of a real sequence is the step path of its running
maxima `max (s 0, …, s j)`. -/
@[simp] theorem runningSup_stepPath : (stepPath c s).runningSup = stepPath c (partialSups s) := by
  ext t
  refine eq_of_forall_ge_iff fun a ↦ ?_
  simp only [runningSup_le_iff, stepPath_apply, partialSups_le_iff]
  refine ⟨fun h j hj ↦ ?_, fun h u hu ↦ h _ (Nat.floor_mono (mul_right_mono hu))⟩
  rcases eq_zero_or_pos c with rfl | hc
  · simpa [show j = 0 by simpa using hj] using h 0 zero_le
  · simpa [mul_div_cancel₀ _ hc.ne'] using
      h (j / c) ((div_le_iff₀' hc).2 ((Nat.le_floor_iff zero_le).1 hj))

/-- For `c ≠ 0`, the first-passage time above `a` of the step path of a real sequence is `j / c`,
where `j` is the first index with `a < s j`, or `∞` if there is no such index. For `c = 0` it is `0`
if `a < s 0` and `∞` otherwise; the formula still holds, since `0 / 0 = 0` and `j / 0 = ∞` for
`j ≠ 0`. -/
theorem firstPassage_stepPath (a : ℝ) :
    firstPassage a (stepPath c s) = ⨅ (j : ℕ) (_ : a < s j), (j / c : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun j hj ↦ ?_) (le_firstPassage_iff.2 fun t ht ↦ ?_)
  · rcases eq_or_ne c 0 with rfl | hc
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp [firstPassage_const_of_lt hj]
      · simp [ENNReal.div_zero, hj0]
    · refine (firstPassage_le_of_lt_apply (t := j / c) ?_).trans_eq ?_
      · simpa [mul_div_cancel₀ _ hc] using hj
      · rw [ENNReal.coe_div hc, ENNReal.coe_natCast]
  · refine iInf₂_le_of_le ⌊c * t⌋₊ (by simpa using ht) (ENNReal.div_le_of_le_mul' ?_)
    exact_mod_cast Nat.floor_le (zero_le (a := c * t))

/-- If `j` is the first index with `a < s j`, then the step path of `s` at speed `c` first exceeds
`a` at time `j / c`, which is `∞` if `c = 0` and `j ≠ 0`. -/
theorem firstPassage_stepPath_eq_div {a : ℝ} {j : ℕ} (hj : a < s j) (h : ∀ i < j, s i ≤ a) :
    firstPassage a (stepPath c s) = j / c := by
  rw [firstPassage_stepPath]
  refine le_antisymm (iInf₂_le j hj) (le_iInf₂ fun i hi ↦ ?_)
  gcongr
  exact not_lt.1 fun hij ↦ (h i hij).not_gt hi

end Real

/-- The jumps of the step path at speed `c` are at least `1 / c` apart, and the first one is not
before time `1 / c`. So its càdlàg modulus `w'(·, δ, T)` vanishes if `c δ < 1` and `T > 0`. -/
theorem cadlagModulus_stepPath_eq_zero [PseudoEMetricSpace E] {c δ T : ℝ≥0} (s : ℕ → E)
    (hδ : c * δ < 1) (hT : 0 < T) : cadlagModulus (stepPath c s) δ T = 0 := by
  rcases eq_zero_or_pos c with rfl | hc
  · simpa using cadlagModulus_const (s 0) δ hT
  have hn : 0 < ⌈c * T⌉₊ := Nat.ceil_pos.2 (mul_pos hc hT)
  -- the path is constant on the intervals of the partition `0, 1 / c, 2 / c, …`
  refine nonpos_iff_eq_zero.1 <| (cadlagModulus_le (n := ⌈c * T⌉₊) (p := fun j ↦ j / c) (by simp)
    (fun j _ ↦ ?_) ?_ ?_).trans (iSup₂_le fun j _ ↦ ?_)
  · rw [Nat.cast_add_one, add_div]
    gcongr
    rwa [lt_div_iff₀' hc]
  · rw [div_lt_iff₀' hc, ← Nat.lt_ceil]
    exact Nat.sub_lt hn one_pos
  · rw [le_div_iff₀' hc]
    exact Nat.le_ceil _
  · have hfloor {t : ℝ≥0} (ht : t ∈ Ico (j / c : ℝ≥0) ((j + 1 : ℕ) / c)) : ⌊c * t⌋₊ = j := by
      rw [Nat.floor_eq_iff zero_le, ← div_le_iff₀' hc, ← lt_div_iff₀' hc, ← Nat.cast_add_one]
      exact ht
    refine Metric.ediam_le ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [stepPath_apply, stepPath_apply, hfloor ht, hfloor hu, edist_self]

section Sequence

/-- If the sequences `s i` converge to `s₀` term by term, their step paths converge uniformly on
every bounded time interval, where only finitely many terms matter. -/
theorem tendstoUniformlyOn_stepPath [UniformSpace E] {ι : Type*} {l : Filter ι}
    {s : ι → ℕ → E} {s₀ : ℕ → E} (hs : Tendsto s l (𝓝 s₀)) (c T : ℝ≥0) :
    TendstoUniformlyOn (fun i ↦ ⇑(stepPath c (s i))) (stepPath c s₀) l (Iic T) := by
  have h : TendstoUniformlyOn s s₀ l (Iic ⌊c * T⌋₊) :=
    (finite_Iic _).tendstoUniformlyOn_iff.2 fun j _ ↦ tendsto_pi_nhds.1 hs j
  have hcoe (s : ℕ → E) : ⇑(stepPath c s) = s ∘ fun t ↦ ⌊c * t⌋₊ := funext (stepPath_apply c s)
  simp only [hcoe]
  exact (h.comp _).mono fun t ht ↦ Nat.floor_mono (mul_right_mono ht)

variable [PseudoEMetricSpace E]

/-- The step path is a continuous function of the sequence, for the product topology on sequences
and the J1 topology on paths. -/
theorem continuous_stepPath (c : ℝ≥0) : Continuous (stepPath c : (ℕ → E) → Cadlag E) := by
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_of_tendstoLocallyUniformly ?_
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  obtain ⟨T, hT⟩ := hK.bddAbove
  exact (tendstoUniformlyOn_stepPath tendsto_id c T).mono hT

/-- For second countable `E`, the step path is a measurable function of the sequence, for the
product σ-algebra on sequences. -/
theorem measurable_stepPath [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (c : ℝ≥0) : Measurable (stepPath c : (ℕ → E) → Cadlag E) :=
  (continuous_stepPath c).measurable

end Sequence

end TauCeti.Cadlag
