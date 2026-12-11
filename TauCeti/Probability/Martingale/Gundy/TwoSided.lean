/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.RunningMax
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# The Gundy decomposition of a martingale indexed by `ℤ`

Let `f` be a martingale indexed by `ℤ` with values in a real Banach space, on a filtration whose
levels are σ-finite, with an almost everywhere limit `u` at `-∞`, and let `a ≥ 0` be a height.
The Gundy decomposition writes `f = g + b + h` as a sum of three martingales for the same
filtration. At `-∞` the backward limit is split at the height: `g → 1_{‖u‖ < a} u`,
`b → 1_{‖u‖ ≥ a} u` and `h → 0`. At every time `n`,

* the good part is bounded: `‖gₙ‖ ≤ 2a` almost everywhere, and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* the bad part vanishes off a small set: `a · μ {b★ₙ > 0} ≤ 3‖fₙ‖₁`, where
  `b★ₙ = sup_{j ≤ n} ‖bⱼ‖` is `TauCeti.runningMax`;
* the third part has small variation: `∑_{j ≤ n} ‖hⱼ - hⱼ₋₁‖₁ ≤ 4‖fₙ‖₁`.

A step at which `f` does not move almost everywhere is a step at which none of the three parts
moves. This is the two-sided form of `MeasureTheory.Martingale.exists_gundy_decomposition`, whose
martingales start at time `0`; here the whole past contributes to each part.

## Implementation notes

The construction is that of the one-sided decomposition, run over the whole past. Let
`Jₖ = 1_{Cₖ₊₁} (fₖ₊₁ - fₖ)` be the jump of `f` at its first crossing of the height, where `Cₖ` is
the event that `‖f‖` reaches `a` for the first time at `k`; at most one `Cₖ` contains a given
point. The compensator `Aₙ = ∑_{k < n} ‖E[Jₖ | ℱₖ]‖` is a series over the past, valued in
`ℝ≥0∞`. The predictable event `{k < σ}` is the run set: `‖u‖ < a`, `‖fⱼ‖ < a` for all `j ≤ k`,
and `Aₖ₊₁ < a`. It decreases in `k`, and almost every point with `‖u‖ < a` lies in a run set,
because `‖fⱼ‖ → ‖u‖` and `Aₖ → 0` at `-∞`. Then

* `hₙ = ∑_{k < n} 1_{k < σ} (Jₖ - E[Jₖ | ℱₖ])`,
* `bₙ = 1_{‖u‖ ≥ a} fₙ + ∑_{k < n} 1_{-∞ < σ ≤ k} (fₖ₊₁ - fₖ)`,
* `gₙ = fₙ - bₙ - hₙ`.

All three series converge at every point: the first has at most one jump and compensators of
total norm at most `a`, and the second has finitely many nonzero terms. Before `σ ∧ n` the good
part is `f_{σ ∧ n}` with the crossing jump removed, of norm at most `min(a, ‖f_{σ ∧ n}‖)`, plus
compensators of total norm at most `a`. The events `{σ ∧ n = j}` are disjoint and known at time
`j`, so the norm of `f_{σ ∧ n}` integrates to at most `‖fₙ‖₁`; the same holds for the crossing
events, which bounds `∑_{k < n} ‖Jₖ‖₁` by `2‖fₙ‖₁`. The weak maximal inequality over the whole
past, `MeasureTheory.Martingale.mul_measure_le_runningMax_le`, dominates `‖u‖` by the running
maximum and gives the bound on the bad part.

## Main result

* `MeasureTheory.Martingale.exists_gundy_decomposition_int`: the Gundy decomposition of a
  Banach-valued martingale indexed by `ℤ` on a σ-finite filtration.

## References

* R. F. Gundy, *A decomposition for `L¹`-bounded martingales*, Ann. Math. Statist. 39 (1968),
  134–138, Theorem 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Theorem 3.4.1.
* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31,
  Theorem 6.2.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace MeasureTheory.Martingale

/-! ### Sums over the whole past -/

/-- The sum `∑_{k < n} x k` over the whole past of `n`, counted backwards from `n - 1`. -/
private def pastSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (x : ℤ → M) (n : ℤ) : M :=
  ∑' i : ℕ, x (n - 1 - i)

private theorem pastSum_succ {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousAdd M] {x : ℤ → M} {n : ℤ} (hx : Summable fun i : ℕ ↦ x (n - 1 - i)) :
    pastSum x (n + 1) = pastSum x n + x n := by
  have h (i : ℕ) : n + 1 - 1 - ((i + 1 : ℕ) : ℤ) = n - 1 - i := by push_cast; ring
  rw [pastSum, tsum_eq_zero_add' (by simpa only [h] using hx)]
  simp only [h]
  simp only [Nat.cast_zero, sub_zero, add_sub_cancel_right, pastSum, add_comm]

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [NormedAddCommGroup E] {f : ℤ → Ω → E} {a : ℝ≥0} {n k : ℤ} {ω : Ω}

/-! ### The construction -/

section Defs

variable (μ ℱ f a)

/-- The backward limit of `f`, where it exists. -/
private def backLim (ω : Ω) : E := limUnder atBot fun n ↦ f n ω

/-- The event that `‖f‖` reaches the height `a` for the first time at time `k`. -/
private def crossSet (k : ℤ) : Set Ω := {ω | (a : ℝ) ≤ ‖f k ω‖ ∧ ∀ j < k, ‖f j ω‖ < a}

/-- The jump of `f` from time `k` to `k + 1` when `k + 1` is the first crossing time. -/
private def crossingJump (k : ℤ) : Ω → E := (crossSet f a (k + 1)).indicator (f (k + 1) - f k)

end Defs

/-! ### Crossing events -/

private theorem stronglyMeasurable_backLim [CompleteSpace E] (hf : StronglyAdapted ℱ f) (n : ℤ) :
    StronglyMeasurable[ℱ n] (backLim f) := by
  have h : backLim f = fun ω ↦ limUnder atBot fun k ↦ f (min k n) ω := by
    ext ω
    simp only [backLim, limUnder]
    congr 1
    exact Filter.map_congr ((eventually_le_atBot n).mono fun k hk ↦ by simp [min_eq_left hk])
  rw [h]
  -- The measurable space is the level `ℱ n`, not the ambient instance, so it is passed explicitly.
  exact @StronglyMeasurable.limUnder ℤ Ω E (ℱ n) _ _ atBot _ _ _ _
    fun k ↦ (hf (min k n)).mono (ℱ.mono (min_le_right k n))

private theorem measurableSet_crossSet (hf : StronglyAdapted ℱ f) (k : ℤ) :
    MeasurableSet[ℱ k] (crossSet f a k) := by
  have h : crossSet f a k =
      {ω | (a : ℝ) ≤ ‖f k ω‖} ∩ ⋂ j, ⋂ (_ : j < k), {ω | ‖f j ω‖ < a} := by
    ext ω
    simp [crossSet]
  rw [h]
  exact (measurableSet_le measurable_const (hf k).norm.measurable).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
      measurableSet_lt ((hf j).mono (ℱ.mono hj.le)).norm.measurable measurable_const)

private theorem disjoint_crossSet {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (crossSet f a k) (crossSet f a l) := by
  wlog h : k < l generalizing k l
  · exact (this hkl.symm (lt_of_le_of_ne (not_lt.1 h) hkl.symm)).symm
  exact Set.disjoint_left.2 fun ω hk hl ↦ (not_lt.2 hk.1) (hl.2 k h)

private theorem stronglyMeasurable_crossingJump (hf : StronglyAdapted ℱ f) (k : ℤ) :
    StronglyMeasurable[ℱ (k + 1)] (crossingJump f a k) :=
  ((hf (k + 1)).sub ((hf k).mono (ℱ.mono (by omega)))).indicator
    (measurableSet_crossSet hf (k + 1))

private theorem crossingJump_eq_zero (h : ω ∉ crossSet f a (k + 1)) : crossingJump f a k ω = 0 :=
  Set.indicator_of_notMem h _

variable [NormedSpace ℝ E]

section Defs

variable (μ ℱ f a)

/-- The predictable sum `Aₙ = ∑_{k < n} ‖E[Jₖ | ℱₖ]‖` of the conditional crossing jumps. -/
private def compensator (n : ℤ) (ω : Ω) : ℝ≥0∞ :=
  pastSum (fun k ↦ ‖μ[crossingJump f a k | ℱ k] ω‖ₑ) n

/-- The predictable event `{k < σ}`: the backward limit and `f` up to time `k` lie below the height,
and so does the compensator at time `k + 1`. -/
private def runSet (k : ℤ) : Set Ω :=
  {ω | ‖backLim f ω‖ < a ∧ (∀ j ≤ k, ‖f j ω‖ < a) ∧ compensator μ ℱ f a (k + 1) ω < a}

/-- The event `{σ > -∞}`. -/
private def runStarted : Set Ω := ⋃ k, runSet μ ℱ f a k

/-- The difference of the bad part at time `k + 1`, apart from the part where `‖f_{-∞}‖ ≥ a`. -/
private def badStep (k : ℤ) : Ω → E :=
  (runStarted μ ℱ f a \ runSet μ ℱ f a k).indicator (f (k + 1) - f k)

/-- The bad part. -/
private def badPart (n : ℤ) (ω : Ω) : E :=
  {x | (a : ℝ) ≤ ‖backLim f x‖}.indicator (f n) ω + pastSum (fun k ↦ badStep μ ℱ f a k ω) n

/-- The crossing jumps collected before `σ ∧ n`. -/
private def jumpSum (n : ℤ) (ω : Ω) : E :=
  pastSum (fun k ↦ (runSet μ ℱ f a k).indicator (crossingJump f a k) ω) n

/-- Their compensators. -/
private def compSum (n : ℤ) (ω : Ω) : E :=
  pastSum (fun k ↦ (runSet μ ℱ f a k).indicator (μ[crossingJump f a k | ℱ k]) ω) n

/-- The part of small variation. -/
private def jumpPart (n : ℤ) : Ω → E := jumpSum μ ℱ f a n - compSum μ ℱ f a n

/-- The stopped martingale with the crossing jump removed. -/
private def goodMain (n : ℤ) : Ω → E := f n - badPart μ ℱ f a n - jumpSum μ ℱ f a n

/-- The good part. -/
private def goodPart (n : ℤ) : Ω → E := f n - badPart μ ℱ f a n - jumpPart μ ℱ f a n

end Defs

/-! ### Elementary properties -/

private theorem goodPart_eq (n : ℤ) :
    goodPart μ ℱ f a n = goodMain μ ℱ f a n + compSum μ ℱ f a n := by
  ext ω
  simp only [goodPart, goodMain, jumpPart, Pi.add_apply, Pi.sub_apply]
  abel

private theorem measurable_compensator (k : ℤ) :
    Measurable[ℱ k] (compensator μ ℱ f a (k + 1)) :=
  -- The measurable space is the level `ℱ k`, not the ambient instance, so it is passed explicitly.
  @Measurable.tsum Ω ℝ≥0∞ ℕ (ℱ k) _ _ _ _ _ _ _ _ _ _ _ _
    fun i ↦ (stronglyMeasurable_condExp.mono (ℱ.mono (by omega))).eNorm

private theorem compensator_succ (n : ℤ) (ω : Ω) :
    compensator μ ℱ f a (n + 1) ω =
      compensator μ ℱ f a n ω + ‖μ[crossingJump f a n | ℱ n] ω‖ₑ :=
  pastSum_succ (x := fun k ↦ ‖μ[crossingJump f a k | ℱ k] ω‖ₑ) CompleteLattice.summable

private theorem compensator_mono {n n' : ℤ} (h : n ≤ n') (ω : Ω) :
    compensator μ ℱ f a n ω ≤ compensator μ ℱ f a n' ω := by
  have hi (i : ℕ) : n - 1 - i = n' - 1 - ((i + (n' - n).toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  unfold compensator pastSum
  set g : ℤ → ℝ≥0∞ := fun k ↦ ‖μ[crossingJump f a k | ℱ k] ω‖ₑ
  calc ∑' i : ℕ, g (n - 1 - i) = ∑' i : ℕ, g (n' - 1 - ((i + (n' - n).toNat : ℕ) : ℤ)) :=
        tsum_congr fun i ↦ by rw [← hi]
    _ ≤ ∑' j : ℕ, g (n' - 1 - j) := tsum_comp_le_tsum_of_injective
        (f := fun i : ℕ ↦ i + (n' - n).toNat) (add_left_injective _) fun j : ℕ ↦ g (n' - 1 - j)

private theorem runSet_anti {k l : ℤ} (hkl : k ≤ l) :
    runSet μ ℱ f a l ⊆ runSet μ ℱ f a k := fun _ ⟨h₁, h₂, h₃⟩ ↦
  ⟨h₁, fun j hj ↦ h₂ j (hj.trans hkl), (compensator_mono (by omega) _).trans_lt h₃⟩

private theorem norm_backLim_lt_of_mem_runStarted (hω : ω ∈ runStarted μ ℱ f a) :
    ‖backLim f ω‖ < a := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
  exact hk.1


variable [CompleteSpace E]

private theorem integrable_crossingJump (hf : Martingale f ℱ μ) (k : ℤ) :
    Integrable (crossingJump f a k) μ :=
  ((hf.integrable _).sub (hf.integrable _)).indicator
    (ℱ.le _ _ (measurableSet_crossSet hf.stronglyAdapted (k + 1)))

private theorem measurableSet_runSet (hf : StronglyAdapted ℱ f) (k : ℤ) :
    MeasurableSet[ℱ k] (runSet μ ℱ f a k) := by
  have h : runSet μ ℱ f a k = {ω | ‖backLim f ω‖ < a} ∩
      (⋂ j, ⋂ (_ : j ≤ k), {ω | ‖f j ω‖ < a}) ∩ {ω | compensator μ ℱ f a (k + 1) ω < a} := by
    ext ω
    simp [runSet, and_assoc]
  rw [h]
  exact ((measurableSet_lt (stronglyMeasurable_backLim hf k).norm.measurable measurable_const).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
      measurableSet_lt ((hf j).mono (ℱ.mono hj)).norm.measurable measurable_const)).inter
    (measurableSet_lt (measurable_compensator k) measurable_const)

private theorem measurableSet_runStarted (hf : StronglyAdapted ℱ f) (n : ℤ) :
    MeasurableSet[ℱ n] (runStarted μ ℱ f a) := by
  have h : runStarted μ ℱ f a = ⋃ k, runSet μ ℱ f a (min k n) :=
    Set.Subset.antisymm (Set.iUnion_mono fun k ↦ runSet_anti (min_le_left k n))
      (Set.iUnion_subset fun k ↦ Set.subset_iUnion (fun k ↦ runSet μ ℱ f a k) (min k n))
  rw [h]
  exact MeasurableSet.iUnion fun k ↦ ℱ.mono (min_le_right k n) _ (measurableSet_runSet hf _)


/-! ### Summability -/

section Summability

omit [CompleteSpace E]

private theorem summable_badStep (n : ℤ) (ω : Ω) :
    Summable fun i : ℕ ↦ badStep μ ℱ f a (n - 1 - i) ω := by
  by_cases hω : ω ∈ runStarted μ ℱ f a
  · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hω
    refine summable_of_ne_finset_zero (s := Finset.range (n - 1 - k₀).toNat) fun i hi ↦ ?_
    have hi' : n - 1 - (i : ℤ) ≤ k₀ := by
      have := Int.self_le_toNat (n - 1 - k₀)
      simp only [Finset.mem_range, not_lt] at hi
      omega
    exact Set.indicator_of_notMem (Set.notMem_sdiff_of_mem (runSet_anti hi' hk₀)) _
  · have h (i : ℕ) : badStep μ ℱ f a (n - 1 - i) ω = 0 :=
      Set.indicator_of_notMem (fun h ↦ hω (Set.sdiff_subset h)) _
    simp only [h]
    exact summable_zero

private theorem summable_indicator_crossingJump (n : ℤ) (ω : Ω) :
    Summable fun i : ℕ ↦
      (runSet μ ℱ f a (n - 1 - i)).indicator (crossingJump f a (n - 1 - i)) ω := by
  -- At most one crossing event contains `ω`.
  by_cases h : ∃ i : ℕ, ω ∈ crossSet f a (n - i)
  · obtain ⟨i, hi⟩ := h
    refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    rw [Set.indicator_apply_eq_zero]
    refine fun _ ↦ crossingJump_eq_zero fun hc ↦ ?_
    rw [Finset.mem_singleton] at hj
    exact Set.disjoint_left.1 (disjoint_crossSet (by omega)) hc hi
  · push Not at h
    refine summable_of_ne_finset_zero (s := ∅) fun j _ ↦ ?_
    rw [Set.indicator_apply_eq_zero]
    exact fun _ ↦ crossingJump_eq_zero (by rw [show n - 1 - (j : ℤ) + 1 = n - j by ring]; exact h j)

/-- Before `σ ∧ n` the compensators sum to at most `a`. -/
private theorem tsum_eNorm_indicator_condExp_le (n : ℤ) (ω : Ω) :
    ∑' i : ℕ, ‖(runSet μ ℱ f a (n - 1 - i)).indicator
      (μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)]) ω‖ₑ ≤ a := by
  classical
  set y : ℕ → ℝ≥0∞ := fun i ↦ ‖(runSet μ ℱ f a (n - 1 - i)).indicator
    (μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)]) ω‖ₑ with hy
  by_cases h : ∃ i : ℕ, ω ∈ runSet μ ℱ f a (n - 1 - i)
  · -- The run sets containing `ω` are those from the first index `i₀` on.
    have hrun (i : ℕ) (hi : Nat.find h ≤ i) : ω ∈ runSet μ ℱ f a (n - 1 - i) :=
      runSet_anti (by omega) (Nat.find_spec h)
    rw [← (CompleteLattice.summable (f := fun i ↦ y (i + Nat.find h))).sum_add_tsum_nat_add',
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hy]
        simp only
        rw [Set.indicator_of_notMem (Nat.find_min h (Finset.mem_range.1 hi)), eNorm_zero],
      zero_add]
    calc ∑' i, y (i + Nat.find h) = compensator μ ℱ f a (n - 1 - Nat.find h + 1) ω := by
          simp only [hy, compensator, pastSum]
          refine tsum_congr fun i ↦ ?_
          have hk : n - 1 - ((i + Nat.find h : ℕ) : ℤ) = n - 1 - Nat.find h + 1 - 1 - i := by
            push_cast
            ring
          rw [Set.indicator_of_mem (hrun _ (by omega)), hk]
      _ ≤ a := (Nat.find_spec h).2.2.le
  · push Not at h
    simp [hy, Set.indicator_of_notMem (h _)]

end Summability

private theorem summable_indicator_condExp (n : ℤ) (ω : Ω) :
    Summable fun i : ℕ ↦ (runSet μ ℱ f a (n - 1 - i)).indicator
      (μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)]) ω := by
  have h := (tsum_eNorm_indicator_condExp_le (μ := μ) (ℱ := ℱ) (f := f) (a := a) n ω).trans_lt
    ENNReal.coe_lt_top
  simp_rw [eNorm_eq_nnNorm] at h
  exact Summable.of_nnNorm_bounded (g := fun i ↦ ‖(runSet μ ℱ f a (n - 1 - i)).indicator
    (μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)]) ω‖₊)
    (ENNReal.tsum_coe_ne_top_iff_summable.1 h.ne) fun _ ↦ le_rfl

/-! ### One-step recursions -/

omit [CompleteSpace E] in
private theorem badPart_succ (n : ℤ) (ω : Ω) :
    badPart μ ℱ f a (n + 1) ω = badPart μ ℱ f a n ω +
      {x | (a : ℝ) ≤ ‖backLim f x‖}.indicator (f (n + 1) - f n) ω +
      (runStarted μ ℱ f a \ runSet μ ℱ f a n).indicator (f (n + 1) - f n) ω := by
  rw [badPart, badPart, pastSum_succ (x := fun k ↦ badStep μ ℱ f a k ω) (summable_badStep n ω),
    badStep]
  by_cases h : ω ∈ {x | (a : ℝ) ≤ ‖backLim f x‖}
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.sub_apply]
    abel
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    abel

omit [CompleteSpace E] in
private theorem jumpSum_succ (n : ℤ) (ω : Ω) :
    jumpSum μ ℱ f a (n + 1) ω =
      jumpSum μ ℱ f a n ω + (runSet μ ℱ f a n).indicator (crossingJump f a n) ω :=
  pastSum_succ (x := fun k ↦ (runSet μ ℱ f a k).indicator (crossingJump f a k) ω)
    (summable_indicator_crossingJump n ω)

private theorem compSum_succ (n : ℤ) (ω : Ω) :
    compSum μ ℱ f a (n + 1) ω =
      compSum μ ℱ f a n ω + (runSet μ ℱ f a n).indicator (μ[crossingJump f a n | ℱ n]) ω :=
  pastSum_succ (x := fun k ↦ (runSet μ ℱ f a k).indicator (μ[crossingJump f a k | ℱ k]) ω)
    (summable_indicator_condExp n ω)

private theorem jumpPart_succ (n : ℤ) (ω : Ω) :
    jumpPart μ ℱ f a (n + 1) ω = jumpPart μ ℱ f a n ω +
      (runSet μ ℱ f a n).indicator (crossingJump f a n - μ[crossingJump f a n | ℱ n]) ω := by
  simp only [jumpPart, Pi.sub_apply, jumpSum_succ, compSum_succ]
  by_cases h : ω ∈ runSet μ ℱ f a n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.sub_apply]
    abel
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    abel

omit [CompleteSpace E] in
/-- After the run has started, the good part without compensators moves with `f`, minus the
crossing jump, as long as the run lasts. -/
private theorem goodMain_succ (hω : ω ∈ runStarted μ ℱ f a) (n : ℤ) :
    goodMain μ ℱ f a (n + 1) ω = goodMain μ ℱ f a n ω +
      (runSet μ ℱ f a n).indicator (f (n + 1) - f n - crossingJump f a n) ω := by
  have hD : ω ∉ {x | (a : ℝ) ≤ ‖backLim f x‖} :=
    not_le.2 (norm_backLim_lt_of_mem_runStarted hω)
  simp only [goodMain, Pi.sub_apply, badPart_succ, jumpSum_succ, Set.indicator_of_notMem hD]
  by_cases h : ω ∈ runSet μ ℱ f a n
  · rw [Set.indicator_of_notMem (Set.notMem_sdiff_of_mem h), Set.indicator_of_mem h,
      Set.indicator_of_mem h, Pi.sub_apply, Pi.sub_apply]
    abel
  · rw [Set.indicator_of_mem ((Set.mem_sdiff ω).2 ⟨hω, h⟩), Set.indicator_of_notMem h,
      Set.indicator_of_notMem h, Pi.sub_apply]
    abel

/-! ### The parts along a path -/

section Pointwise

omit [CompleteSpace E]

private theorem badPart_eq_zero (hω : ω ∈ runSet μ ℱ f a (n - 1)) : badPart μ ℱ f a n ω = 0 := by
  rw [badPart, Set.indicator_of_notMem (not_le.2 hω.1), zero_add, pastSum]
  exact (tsum_congr fun i ↦ Set.indicator_of_notMem
    (Set.notMem_sdiff_of_mem (runSet_anti (by omega) hω)) _).trans tsum_zero

private theorem jumpSum_eq (hω : ω ∈ runSet μ ℱ f a (n - 1)) :
    jumpSum μ ℱ f a n ω = crossingJump f a (n - 1) ω := by
  rw [jumpSum, pastSum, tsum_eq_single 0 fun i hi ↦ ?_]
  · simp [Set.indicator_of_mem hω]
  -- Before time `n` the height is not crossed.
  rw [Set.indicator_apply_eq_zero]
  exact fun _ ↦ crossingJump_eq_zero fun hc ↦ not_le.2 (hω.2.1 _ (by omega)) hc.1

omit [NormedSpace ℝ E] in
/-- Removing the crossing jump at `k + 1` from `f (k + 1)` leaves a vector of norm below `a` and at
most `‖f (k + 1)‖`. -/
private theorem norm_sub_crossingJump_le (hlt : ∀ j ≤ k, ‖f j ω‖ < a) :
    ‖f (k + 1) ω - crossingJump f a k ω‖ ≤ ‖f (k + 1) ω‖ ∧
      ‖f (k + 1) ω - crossingJump f a k ω‖ < a := by
  by_cases hc : (a : ℝ) ≤ ‖f (k + 1) ω‖
  · have hmem : ω ∈ crossSet f a (k + 1) := ⟨hc, fun j hj ↦ hlt j (by omega)⟩
    rw [crossingJump, Set.indicator_of_mem hmem, Pi.sub_apply, sub_sub_cancel]
    exact ⟨(hlt k le_rfl).le.trans hc, hlt k le_rfl⟩
  · rw [crossingJump_eq_zero fun h ↦ hc h.1, sub_zero]
    exact ⟨le_rfl, not_le.1 hc⟩

private theorem norm_goodMain_le (hω : ω ∈ runSet μ ℱ f a (n - 1)) :
    ‖goodMain μ ℱ f a n ω‖ ≤ ‖f n ω‖ ∧ ‖goodMain μ ℱ f a n ω‖ < a := by
  have h := norm_sub_crossingJump_le (k := n - 1) hω.2.1
  rw [sub_add_cancel] at h
  simpa [goodMain, badPart_eq_zero hω, jumpSum_eq hω] using h

/-- After the run has stopped, the good part without compensators is frozen. -/
private theorem goodMain_eq_of_notMem (hω : ω ∈ runStarted μ ℱ f a) {j : ℤ}
    (hj : ω ∉ runSet μ ℱ f a j) (hjn : j ≤ n) : goodMain μ ℱ f a n ω = goodMain μ ℱ f a j ω := by
  induction n, hjn using Int.leInduction with
  | base => rfl
  | succ n hjn ih =>
    rw [goodMain_succ hω, Set.indicator_of_notMem fun h ↦ hj (runSet_anti hjn h), add_zero, ih]

/-- Along a path on which the run has started, `σ ∧ n` is either `n` or a time `j < n` with
`ω ∈ runSet (j - 1) \ runSet j`. -/
private theorem mem_runSet_or_exists (hω : ω ∈ runStarted μ ℱ f a) (n : ℤ) :
    ω ∈ runSet μ ℱ f a (n - 1) ∨
      ∃ j < n, ω ∈ runSet μ ℱ f a (j - 1) ∧ ω ∉ runSet μ ℱ f a j := by
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hω
  rcases le_total n (k₀ + 1) with hn | hn
  · exact Or.inl (runSet_anti (by omega) hk₀)
  induction n, hn using Int.leInduction with
  | base => exact Or.inl (by simpa using hk₀)
  | succ n _ ih =>
    by_cases hn' : ω ∈ runSet μ ℱ f a n
    · exact Or.inl (by simpa using hn')
    · rcases ih with h | ⟨j, hj, h⟩
      · exact Or.inr ⟨n, by omega, h, hn'⟩
      · exact Or.inr ⟨j, by omega, h⟩

end Pointwise

section Defs

variable (μ ℱ f a)

/-- The event `{σ ∧ n = n - i}`: for `i = 0` the event `{n ≤ σ}`, and for `i > 0` the event
`{σ = n - i}`. -/
private def stopSet (n : ℤ) (i : ℕ) : Set Ω :=
  if i = 0 then runSet μ ℱ f a (n - 1) else runSet μ ℱ f a (n - i - 1) \ runSet μ ℱ f a (n - i)

end Defs

private theorem measurableSet_stopSet (hf : StronglyAdapted ℱ f) (n : ℤ) (i : ℕ) :
    MeasurableSet[ℱ (n - i)] (stopSet μ ℱ f a n i) := by
  unfold stopSet
  split_ifs with hi
  · exact ℱ.mono (by omega) _ (measurableSet_runSet hf _)
  · exact (ℱ.mono (by omega) _ (measurableSet_runSet hf _)).diff (measurableSet_runSet hf _)

omit [CompleteSpace E] in
private theorem pairwise_disjoint_stopSet (n : ℤ) :
    Pairwise (Function.onFun Disjoint (stopSet μ ℱ f a n)) := by
  refine (pairwise_disjoint_on _).2 fun i l hil ↦ Set.disjoint_left.2 fun ω hi hl ↦ ?_
  have hi' : ω ∈ runSet μ ℱ f a (n - i - 1) := by
    unfold stopSet at hi
    split_ifs at hi with h0
    · simpa [h0] using hi
    · exact ((Set.mem_sdiff ω).1 hi).1
  have hl' : ω ∉ runSet μ ℱ f a (n - l) := by
    unfold stopSet at hl
    rw [ite_eq_right (by omega)] at hl
    exact ((Set.mem_sdiff ω).1 hl).2
  exact hl' (runSet_anti (by omega) hi')

omit [CompleteSpace E] in
private theorem exists_mem_stopSet (hω : ω ∈ runStarted μ ℱ f a) (n : ℤ) :
    ∃ i : ℕ, ω ∈ stopSet μ ℱ f a n i ∧ ‖goodMain μ ℱ f a n ω‖ ≤ ‖f (n - i) ω‖ ∧
      ‖goodMain μ ℱ f a n ω‖ < a := by
  rcases mem_runSet_or_exists hω n with h | ⟨j, hj, hj₁, hj₂⟩
  · exact ⟨0, by simpa [stopSet] using h, by simpa using norm_goodMain_le h⟩
  · have hj' : ((n - j).toNat : ℤ) = n - j := Int.toNat_of_nonneg (by omega)
    refine ⟨(n - j).toNat, ?_, ?_⟩
    · rw [stopSet, ite_eq_right (by omega), hj', sub_sub_cancel]
      exact (Set.mem_sdiff ω).2 ⟨by simpa using hj₁, hj₂⟩
    · rw [hj', sub_sub_cancel, goodMain_eq_of_notMem hω hj₂ hj.le]
      exact norm_goodMain_le hj₁

omit [CompleteSpace E] in
/-- Where `‖f_{-∞}‖ ≥ a`, the bad part is `f` and the other parts vanish. -/
private theorem parts_of_le_norm_backLim (h : (a : ℝ) ≤ ‖backLim f ω‖) (n : ℤ) :
    badPart μ ℱ f a n ω = f n ω ∧ jumpSum μ ℱ f a n ω = 0 ∧ compSum μ ℱ f a n ω = 0 := by
  have hrun (k : ℤ) : ω ∉ runSet μ ℱ f a k := fun hk ↦ not_lt.2 h hk.1
  have hstart : ω ∉ runStarted μ ℱ f a := fun hs ↦
    not_lt.2 h (norm_backLim_lt_of_mem_runStarted hs)
  refine ⟨?_, ?_, ?_⟩
  · rw [badPart, Set.indicator_of_mem (show ω ∈ {x | (a : ℝ) ≤ ‖backLim f x‖} from h), pastSum]
    simp [badStep, Set.indicator_of_notMem (fun h' ↦ hstart (Set.sdiff_subset h'))]
  · simp [jumpSum, pastSum, hrun]
  · simp [compSum, pastSum, hrun]

omit [CompleteSpace E] in
private theorem eNorm_compSum_le (n : ℤ) (ω : Ω) :
    ‖compSum μ ℱ f a n ω‖ₑ ≤ a ∧ ‖compSum μ ℱ f a n ω‖ₑ ≤ compensator μ ℱ f a n ω := by
  refine ⟨eNorm_tsum_le_tsum_eNorm.trans (tsum_eNorm_indicator_condExp_le n ω),
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i ↦ ?_)⟩
  rw [eNorm_indicator_eq_indicator_eNorm]
  exact Set.indicator_le_self _ _ _

omit [CompleteSpace E] in
private theorem tendsto_compensator_atBot {m' : ℤ} (h : compensator μ ℱ f a m' ω ≠ ∞) :
    Tendsto (fun n ↦ compensator μ ℱ f a n ω) atBot (𝓝 0) := by
  set y : ℕ → ℝ≥0∞ := fun i ↦ ‖μ[crossingJump f a (m' - 1 - i) | ℱ (m' - 1 - i)] ω‖ₑ with hy
  have hN : Tendsto (fun n : ℤ ↦ (m' - n).toNat) atBot atTop :=
    tendsto_atTop.2 fun N ↦ (eventually_le_atBot (m' - N)).mono fun n hn ↦ by
      have := Int.self_le_toNat (m' - n)
      omega
  refine ((ENNReal.tendsto_sum_nat_add y h).comp hN).congr' ?_
  filter_upwards [eventually_le_atBot m'] with n hn
  simp only [Function.comp, hy, compensator, pastSum]
  refine tsum_congr fun i ↦ ?_
  rw [show m' - 1 - ((i + (m' - n).toNat : ℕ) : ℤ) = n - 1 - i by
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring]

/-! ### Measurability and integrability -/

private theorem stronglyMeasurable_badPart (hf : StronglyAdapted ℱ f) (n : ℤ) :
    StronglyMeasurable[ℱ n] (badPart μ ℱ f a n) := by
  have hD : MeasurableSet[ℱ n] {x | (a : ℝ) ≤ ‖backLim f x‖} :=
    measurableSet_le measurable_const (stronglyMeasurable_backLim hf n).norm.measurable
  have hstep (k : ℤ) : StronglyMeasurable[ℱ (k + 1)] (badStep μ ℱ f a k) :=
    ((hf (k + 1)).sub ((hf k).mono (ℱ.mono (by omega)))).indicator
      (ℱ.mono (by omega) _ ((measurableSet_runStarted hf k).diff (measurableSet_runSet hf k)))
  -- The measurable space is the level `ℱ n`, not the ambient instance, so it is passed explicitly.
  exact ((hf n).indicator hD).add (@StronglyMeasurable.tsum Ω E ℕ (ℱ n) _ _ _ _ _ _ _ _ _
    fun i ↦ (hstep (n - 1 - i)).mono (ℱ.mono (by omega)))

private theorem stronglyMeasurable_jumpSum (hf : StronglyAdapted ℱ f) (n : ℤ) :
    StronglyMeasurable[ℱ n] (jumpSum μ ℱ f a n) :=
  -- The measurable space is the level `ℱ n`, as in `stronglyMeasurable_badPart`.
  @StronglyMeasurable.tsum Ω E ℕ (ℱ n) _ _ _ _ _ _ _ _ _ fun i ↦
    ((stronglyMeasurable_crossingJump hf (n - 1 - i)).mono (ℱ.mono (by omega))).indicator
      (ℱ.mono (by omega) _ (measurableSet_runSet hf (n - 1 - i)))

private theorem stronglyMeasurable_compSum (hf : StronglyAdapted ℱ f) (n : ℤ) :
    StronglyMeasurable[ℱ n] (compSum μ ℱ f a n) :=
  -- The measurable space is the level `ℱ n`, as in `stronglyMeasurable_badPart`.
  @StronglyMeasurable.tsum Ω E ℕ (ℱ n) _ _ _ _ _ _ _ _ _ fun i ↦
    (stronglyMeasurable_condExp.mono (ℱ.mono (by omega : n - 1 - (i : ℤ) ≤ n))).indicator
      (ℱ.mono (by omega) _ (measurableSet_runSet hf (n - 1 - i)))

variable [SigmaFiniteFiltration μ ℱ]

/-- The crossing jumps before time `n` have total `L¹` norm at most `2‖fₙ‖₁`. -/
private theorem tsum_lintegral_crossingJump_le (hf : Martingale f ℱ μ) (n : ℤ) :
    ∑' i : ℕ, ∫⁻ ω, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ ≤ 2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  have hC (k : ℤ) := measurableSet_crossSet (a := a) hf.stronglyAdapted k
  calc ∑' i : ℕ, ∫⁻ ω, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ
      ≤ ∑' i : ℕ, 2 * ∫⁻ ω in crossSet f a (n - i), ‖f (n - i) ω‖ₑ ∂μ := by
        refine tsum_le_tsum fun i ↦ ?_
        have hk : n - 1 - (i : ℤ) + 1 = n - i := by ring
        simp_rw [crossingJump, hk, eNorm_indicator_eq_indicator_eNorm]
        rw [lintegral_indicator (ℱ.le _ _ (hC _)), ← lintegral_const_mul' _ _ (by simp)]
        refine setLIntegral_mono' (ℱ.le _ _ (hC _)) fun ω hω ↦ ?_
        -- On the crossing event the previous value has norm below `a ≤ ‖f (n - i)‖`.
        have hle : ‖f (n - 1 - i) ω‖ₑ ≤ ‖f (n - i) ω‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hω.2 _ (by omega)).le.trans hω.1)
        calc ‖(f (n - i) - f (n - 1 - i)) ω‖ₑ ≤ ‖f (n - i) ω‖ₑ + ‖f (n - 1 - i) ω‖ₑ :=
              eNorm_sub_le
          _ ≤ 2 * ‖f (n - i) ω‖ₑ := by rw [two_mul]; gcongr
    _ = 2 * ∑' i : ℕ, ∫⁻ ω in crossSet f a (n - i), ‖f (n - i) ω‖ₑ ∂μ := ENNReal.tsum_mul_left
    _ ≤ 2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
        gcongr
        exact hf.tsum_setLIntegral_eNorm_le (fun i : ℕ ↦ n - i) (fun i ↦ by omega)
          (fun i ↦ hC _) fun i j hij ↦
            disjoint_crossSet (f := f) (a := a) (show n - (i : ℤ) ≠ n - j by omega)

/-- Markov's inequality for the compensator rests on `‖Aₙ‖₁ ≤ 2‖fₙ‖₁`. -/
private theorem lintegral_compensator_le (hf : Martingale f ℱ μ) (n : ℤ) :
    ∫⁻ ω, compensator μ ℱ f a n ω ∂μ ≤ 2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  simp only [compensator, pastSum]
  rw [lintegral_tsum fun i ↦ (stronglyMeasurable_condExp.mono (ℱ.le _)).eNorm.aemeasurable]
  refine (tsum_le_tsum fun i ↦ ?_).trans (tsum_lintegral_crossingJump_le (a := a) hf n)
  rw [← eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm (integrable_crossingJump hf _).aestronglyMeasurable]
  exact eLpNorm_condExp_le_eLpNorm _ le_rfl

private theorem integrable_jumpSum (hf : Martingale f ℱ μ) (n : ℤ) :
    Integrable (jumpSum μ ℱ f a n) μ := by
  refine ⟨(stronglyMeasurable_jumpSum hf.stronglyAdapted n).mono (ℱ.le n)
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ ω, ‖jumpSum μ ℱ f a n ω‖ₑ ∂μ
      ≤ ∫⁻ ω, ∑' i : ℕ, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ := by
        refine lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i ↦ ?_)
        rw [eNorm_indicator_eq_indicator_eNorm]
        exact Set.indicator_le_self _ _ _
    _ = ∑' i : ℕ, ∫⁻ ω, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ :=
        lintegral_tsum fun i ↦ (integrable_crossingJump hf _).aestronglyMeasurable.eNorm
    _ < ∞ := (tsum_lintegral_crossingJump_le hf n).trans_lt
        (ENNReal.mul_lt_top (by simp) (hf.integrable n).hasFiniteIntegral)

private theorem integrable_compSum (hf : Martingale f ℱ μ) (n : ℤ) :
    Integrable (compSum μ ℱ f a n) μ := by
  refine ⟨(stronglyMeasurable_compSum hf.stronglyAdapted n).mono (ℱ.le n)
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_mono fun ω ↦ (eNorm_compSum_le n ω).2).trans_lt
    ((lintegral_compensator_le hf n).trans_lt
      (ENNReal.mul_lt_top (by simp) (hf.integrable n).hasFiniteIntegral))

omit [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- The backward limit of `f` exists almost everywhere. -/
private theorem ae_tendsto_backLim {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (backLim f ω)) ∧ backLim f ω = u ω := by
  filter_upwards [hu] with ω hω
  have h : backLim f ω = u ω := hω.limUnder_eq
  exact ⟨h ▸ hω, h⟩

/-- Almost every path with `‖f_{-∞}‖ < a` lies in some run set. -/
private theorem ae_le_norm_backLim_or_mem_runStarted (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) :
    ∀ᵐ ω ∂μ, (a : ℝ) ≤ ‖backLim f ω‖ ∨ ω ∈ runStarted μ ℱ f a := by
  have hfin : ∀ᵐ ω ∂μ, compensator μ ℱ f a (0 + 1) ω < ∞ :=
    ae_lt_top ((measurable_compensator 0).mono (ℱ.le 0) le_rfl)
      ((lintegral_compensator_le hf _).trans_lt
        (ENNReal.mul_lt_top (by simp) (hf.integrable _).hasFiniteIntegral)).ne
  filter_upwards [ae_tendsto_backLim hu, hfin] with ω h₁ h₂
  replace h₁ := h₁.1
  by_cases hb : ‖backLim f ω‖ < a
  · right
    obtain ⟨k₁, hk₁⟩ := (h₁.norm.eventually (gt_mem_nhds hb)).exists_forall_of_atBot
    have hpos : (0 : ℝ≥0∞) < a := by
      exact_mod_cast (norm_nonneg _).trans_lt hb
    obtain ⟨k₂, hk₂⟩ :=
      ((tendsto_compensator_atBot h₂.ne).eventually (gt_mem_nhds hpos)).exists_forall_of_atBot
    exact Set.mem_iUnion.2 ⟨min k₁ (k₂ - 1), hb, fun j hj ↦ hk₁ j (by omega), hk₂ _ (by omega)⟩
  · exact Or.inl (not_lt.1 hb)

/-- Off a null set, the good part without compensators is bounded by `f` at time `σ ∧ n`. -/
private theorem ae_eNorm_goodMain_le (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (n : ℤ) :
    ∀ᵐ ω ∂μ, ‖goodMain μ ℱ f a n ω‖ₑ ≤
      ∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω := by
  filter_upwards [ae_le_norm_backLim_or_mem_runStarted (a := a) hf hu] with ω hω
  rcases hω with h | h
  · obtain ⟨h₁, h₂, -⟩ := parts_of_le_norm_backLim (μ := μ) (ℱ := ℱ) h n
    simp [goodMain, h₁, h₂]
  · obtain ⟨i, hi, hle, -⟩ := exists_mem_stopSet h n
    refine le_trans ?_ (le_tsum _ i)
    rw [Set.indicator_of_mem hi, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle

private theorem lintegral_tsum_stopSet_le (hf : Martingale f ℱ μ) (n : ℤ) :
    ∫⁻ ω, ∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω ∂μ ≤
      ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  have hS (i : ℕ) := measurableSet_stopSet (μ := μ) (a := a) hf.stronglyAdapted n i
  rw [lintegral_tsum fun i ↦ ((hf.integrable _).aestronglyMeasurable.eNorm).indicator
    (ℱ.le _ _ (hS i))]
  simp_rw [lintegral_indicator (ℱ.le _ _ (hS _))]
  exact hf.tsum_setLIntegral_eNorm_le (fun i : ℕ ↦ n - i) (fun i ↦ by omega) hS
    (pairwise_disjoint_stopSet n)

private theorem integrable_badPart (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (n : ℤ) :
    Integrable (badPart μ ℱ f a n) μ := by
  refine ⟨(stronglyMeasurable_badPart hf.stronglyAdapted n).mono (ℱ.le n)
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hf' := hasFiniteIntegral_iff_eNorm.1 (hf.integrable n).hasFiniteIntegral
  have hJ := integrable_jumpSum (a := a) hf n
  -- `badPart = f - goodMain - jumpSum`, and `goodMain` is controlled on the stopping events.
  calc ∫⁻ ω, ‖badPart μ ℱ f a n ω‖ₑ ∂μ
      ≤ ∫⁻ ω, (‖f n ω‖ₑ +
          ∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω +
          ‖jumpSum μ ℱ f a n ω‖ₑ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_eNorm_goodMain_le (a := a) hf hu n] with ω hω
        have h : badPart μ ℱ f a n ω =
            f n ω - goodMain μ ℱ f a n ω - jumpSum μ ℱ f a n ω := by
          simp only [goodMain, Pi.sub_apply]
          abel
        rw [h]
        calc ‖f n ω - goodMain μ ℱ f a n ω - jumpSum μ ℱ f a n ω‖ₑ
            ≤ ‖f n ω - goodMain μ ℱ f a n ω‖ₑ + ‖jumpSum μ ℱ f a n ω‖ₑ := eNorm_sub_le
          _ ≤ ‖f n ω‖ₑ + ‖goodMain μ ℱ f a n ω‖ₑ + ‖jumpSum μ ℱ f a n ω‖ₑ := by
            gcongr
            exact eNorm_sub_le
          _ ≤ _ := by gcongr
    _ < ∞ := by
        rw [lintegral_add_right' _ hJ.aestronglyMeasurable.eNorm,
          lintegral_add_left' (hf.integrable n).aestronglyMeasurable.eNorm]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hf',
          (lintegral_tsum_stopSet_le hf n).trans_lt hf'⟩,
          hasFiniteIntegral_iff_eNorm.1 hJ.hasFiniteIntegral⟩

/-! ### The three parts are martingales -/

omit [SigmaFiniteFiltration μ ℱ] in
/-- A martingale difference restricted to a predictable event has zero conditional expectation. -/
private theorem condExp_indicator_sub_self (hf : Martingale f ℱ μ) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) : μ[s.indicator (f (n + 1) - f n) | ℱ n] =ᵐ[μ] 0 :=
  (hf.condExp_indicator_sub (by omega) hs n).trans (.of_eq (by simp))

/-- A compensated crossing jump restricted to a predictable event has zero conditional
expectation. -/
private theorem condExp_indicator_crossingJump (hf : Martingale f ℱ μ) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    μ[s.indicator (crossingJump f a n - μ[crossingJump f a n | ℱ n]) | ℱ n] =ᵐ[μ] 0 := by
  have hJ := integrable_crossingJump (a := a) hf n
  have h : μ[crossingJump f a n - μ[crossingJump f a n | ℱ n] | ℱ n] =ᵐ[μ] 0 := by
    refine (condExp_sub hJ integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp]
    simp
  filter_upwards [condExp_indicator (hJ.sub (integrable_condExp (m := ℱ n)
    (f := crossingJump f a n))) hs, h] with ω h₁ h₂
  simp [h₁, h₂]

private theorem martingale_badPart (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) :
    Martingale (badPart μ ℱ f a) ℱ μ := by
  refine martingale_of_condExp_succ (stronglyMeasurable_badPart hf.stronglyAdapted)
    (integrable_badPart hf hu) fun n ↦ ?_
  rw [Order.succ_eq_add_one]
  have hD : MeasurableSet[ℱ n] {x | (a : ℝ) ≤ ‖backLim f x‖} :=
    measurableSet_le measurable_const
      (stronglyMeasurable_backLim hf.stronglyAdapted n).norm.measurable
  have hS := (measurableSet_runStarted (μ := μ) (a := a) hf.stronglyAdapted n).diff
    (measurableSet_runSet (μ := μ) (a := a) hf.stronglyAdapted n)
  have hd := (hf.integrable (n + 1)).sub (hf.integrable n)
  have hb := integrable_badPart (a := a) hf hu n
  rw [show badPart μ ℱ f a (n + 1) = badPart μ ℱ f a n +
      {x | (a : ℝ) ≤ ‖backLim f x‖}.indicator (f (n + 1) - f n) +
      (runStarted μ ℱ f a \ runSet μ ℱ f a n).indicator (f (n + 1) - f n) from
    funext (badPart_succ n)]
  filter_upwards [condExp_add (hb.add (hd.indicator (ℱ.le n _ hD))) (hd.indicator (ℱ.le n _ hS))
    (ℱ n), condExp_add hb (hd.indicator (ℱ.le n _ hD)) (ℱ n), condExp_indicator_sub_self hf hD,
    condExp_indicator_sub_self hf hS] with ω h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, condExp_of_stronglyMeasurable (ℱ.le n)
    (stronglyMeasurable_badPart hf.stronglyAdapted n) hb]
  simp

private theorem martingale_jumpPart (hf : Martingale f ℱ μ) :
    Martingale (jumpPart μ ℱ f a) ℱ μ := by
  have hint (n : ℤ) : Integrable (jumpPart μ ℱ f a n) μ :=
    (integrable_jumpSum hf n).sub (integrable_compSum hf n)
  have hsm (n : ℤ) : StronglyMeasurable[ℱ n] (jumpPart μ ℱ f a n) :=
    (stronglyMeasurable_jumpSum hf.stronglyAdapted n).sub
      (stronglyMeasurable_compSum hf.stronglyAdapted n)
  refine martingale_of_condExp_succ hsm hint fun n ↦ ?_
  rw [Order.succ_eq_add_one]
  have hR := measurableSet_runSet (μ := μ) (a := a) hf.stronglyAdapted n
  have hd := ((integrable_crossingJump (a := a) hf n).sub
    (integrable_condExp (m := ℱ n) (f := crossingJump f a n))).indicator (ℱ.le n _ hR)
  rw [show jumpPart μ ℱ f a (n + 1) = jumpPart μ ℱ f a n +
      (runSet μ ℱ f a n).indicator (crossingJump f a n - μ[crossingJump f a n | ℱ n]) from
    funext (jumpPart_succ n)]
  filter_upwards [condExp_add (hint n) hd (ℱ n), condExp_indicator_crossingJump hf hR]
    with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le n) (hsm n) (hint n)]
  simp

/-! ### Bounds -/

private theorem ae_norm_goodPart_le (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (n : ℤ) :
    ∀ᵐ ω ∂μ, ‖goodPart μ ℱ f a n ω‖ ≤ 2 * a := by
  filter_upwards [ae_le_norm_backLim_or_mem_runStarted (a := a) hf hu] with ω hω
  rcases hω with h | h
  · obtain ⟨h₁, h₂, h₃⟩ := parts_of_le_norm_backLim (μ := μ) (ℱ := ℱ) h n
    simp only [goodPart, jumpPart, Pi.sub_apply, h₁, h₂, h₃, sub_self, norm_zero]
    positivity
  · obtain ⟨-, -, -, hlt⟩ := exists_mem_stopSet h n
    have hc : ‖compSum μ ℱ f a n ω‖ ≤ a := by
      exact_mod_cast eNorm_le_coe.1 (eNorm_compSum_le (μ := μ) (ℱ := ℱ) (f := f) (a := a) n ω).1
    rw [goodPart_eq, Pi.add_apply, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hlt.le hc)

/-- `‖gₙ‖₁ ≤ ‖f_{σ ∧ n}‖₁ + ‖Aₙ‖₁ ≤ ‖fₙ‖₁ + 2‖fₙ‖₁`. -/
private theorem lintegral_goodPart_le (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (n : ℤ) :
    ∫⁻ ω, ‖goodPart μ ℱ f a n ω‖ₑ ∂μ ≤ 3 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  have hS : Measurable fun ω ↦
      ∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω :=
    Measurable.tsum fun i ↦ (((hf.stronglyAdapted _).mono (ℱ.le _)).eNorm).indicator
      (ℱ.le _ _ (measurableSet_stopSet hf.stronglyAdapted n i))
  calc ∫⁻ ω, ‖goodPart μ ℱ f a n ω‖ₑ ∂μ
      ≤ ∫⁻ ω, (∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω +
          compensator μ ℱ f a n ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_eNorm_goodMain_le (a := a) hf hu n] with ω hω
        rw [goodPart_eq, Pi.add_apply]
        exact (eNorm_add_le _ _).trans (add_le_add hω (eNorm_compSum_le n ω).2)
    _ = ∫⁻ ω, ∑' i : ℕ, (stopSet μ ℱ f a n i).indicator (fun x ↦ ‖f (n - i) x‖ₑ) ω ∂μ +
          ∫⁻ ω, compensator μ ℱ f a n ω ∂μ := lintegral_add_left' hS.aemeasurable _
    _ ≤ ∫⁻ ω, ‖f n ω‖ₑ ∂μ + 2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ :=
        add_le_add (lintegral_tsum_stopSet_le hf n) (lintegral_compensator_le hf n)
    _ = 3 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by ring

/-- `a · μ {b★ₙ > 0} ≤ a · μ {f★ₙ ≥ a} + a · μ {Aₙ ≥ a} ≤ ‖fₙ‖₁ + 2‖fₙ‖₁`; the backward limit is
dominated by the running maximum. -/
private theorem mul_measure_runningMax_badPart_le (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (n : ℤ) :
    (a : ℝ≥0∞) * μ {ω | 0 < TauCeti.runningMax (badPart μ ℱ f a) n ω} ≤
      3 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  have hsub : {ω | 0 < TauCeti.runningMax (badPart μ ℱ f a) n ω} ≤ᵐ[μ]
      ({ω | (a : ℝ≥0∞) ≤ TauCeti.runningMax f n ω} ∪
        {ω | (a : ℝ≥0∞) ≤ compensator μ ℱ f a n ω} : Set Ω) := by
    filter_upwards [ae_tendsto_backLim hu] with ω hω hpos
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    -- Then `ω` lies in the run set at time `n - 1`, so the bad part vanishes up to time `n`.
    have hle : ‖backLim f ω‖ₑ ≤ TauCeti.runningMax f n ω :=
      le_of_tendsto (TauCeti.tendsto_runningMax_atBot hω.1)
        ((eventually_le_atBot n).mono fun k hk ↦ TauCeti.monotone_runningMax f ω hk)
    have hlt {x : E} (h : ‖x‖ₑ < a) : ‖x‖ < a := by exact_mod_cast eNorm_lt_coe.1 h
    have hrun : ω ∈ runSet μ ℱ f a (n - 1) :=
      ⟨hlt (hle.trans_lt hcon.1), fun j hj ↦
        hlt ((TauCeti.eNorm_le_runningMax (by omega)).trans_lt hcon.1),
        by rw [sub_add_cancel]; exact hcon.2⟩
    obtain ⟨j, hj, hb⟩ := TauCeti.lt_runningMax_iff.1 hpos
    rw [badPart_eq_zero (runSet_anti (by omega) hrun), eNorm_zero] at hb
    exact lt_irrefl _ hb
  have hA : Measurable (compensator μ ℱ f a n) := by
    have h := measurable_compensator (μ := μ) (ℱ := ℱ) (f := f) (a := a) (n - 1)
    rw [sub_add_cancel] at h
    exact h.mono (ℱ.le _) le_rfl
  calc (a : ℝ≥0∞) * μ {ω | 0 < TauCeti.runningMax (badPart μ ℱ f a) n ω}
      ≤ a * μ {ω | (a : ℝ≥0∞) ≤ TauCeti.runningMax f n ω} +
          a * μ {ω | (a : ℝ≥0∞) ≤ compensator μ ℱ f a n ω} := by
        rw [← mul_add]
        gcongr
        exact (measure_mono_ae hsub).trans (measure_union_le _ _)
    _ ≤ ∫⁻ ω, ‖f n ω‖ₑ ∂μ + 2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ :=
        add_le_add ((hf.mul_measure_le_runningMax_le a n).trans_eq
          (ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable n)))
          ((mul_meas_ge_le_lintegral₀ hA.aemeasurable _).trans (lintegral_compensator_le hf n))
    _ = 3 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by ring

/-- `‖hₖ - hₖ₋₁‖₁ ≤ 2‖Jₖ₋₁‖₁`, and the crossing jumps have total norm at most `2‖fₙ‖₁`. -/
private theorem tsum_eLpNorm_jumpPart_sub_le (hf : Martingale f ℱ μ) (n : ℤ) :
    ∑' j : {k : ℤ // k ≤ n}, eLpNorm (jumpPart μ ℱ f a j - jumpPart μ ℱ f a (j - 1)) 1 μ ≤
      4 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
  -- Count backwards from `n`: `i ↦ n - i` identifies `ℕ` with the integers up to `n`.
  let e : ℕ ≃ {k : ℤ // k ≤ n} :=
    { toFun i := ⟨n - i, by omega⟩
      invFun j := (n - j).toNat
      left_inv i := by simp
      right_inv j := Subtype.ext (by have := j.property; simp; omega) }
  rw [← e.tsum_eq]
  have hstep (i : ℕ) : jumpPart μ ℱ f a (e i) - jumpPart μ ℱ f a (e i - 1) =
      (runSet μ ℱ f a (n - 1 - i)).indicator
        (crossingJump f a (n - 1 - i) - μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)]) := by
    ext ω
    have h := jumpPart_succ (μ := μ) (ℱ := ℱ) (f := f) (a := a) (n - 1 - i) ω
    rw [show n - 1 - (i : ℤ) + 1 = n - i by ring] at h
    simp only [e, Equiv.coe_fn_mk, Pi.sub_apply, show n - (i : ℤ) - 1 = n - 1 - i by ring, h]
    abel
  simp_rw [hstep]
  calc ∑' i : ℕ, eLpNorm ((runSet μ ℱ f a (n - 1 - i)).indicator
        (crossingJump f a (n - 1 - i) - μ[crossingJump f a (n - 1 - i) | ℱ (n - 1 - i)])) 1 μ
      ≤ ∑' i : ℕ, 2 * ∫⁻ ω, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ := by
        refine tsum_le_tsum fun i ↦ ?_
        rw [← eLpNorm_one_eq_lintegral_eNorm (integrable_crossingJump hf _).aestronglyMeasurable,
          two_mul]
        exact (eLpNorm_indicator_le _ (ℱ.le _ _
          (measurableSet_runSet hf.stronglyAdapted _)).nullMeasurableSet).trans
          ((eLpNorm_sub_le le_rfl).trans
          (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm _ le_rfl)))
    _ = 2 * ∑' i : ℕ, ∫⁻ ω, ‖crossingJump f a (n - 1 - i) ω‖ₑ ∂μ := ENNReal.tsum_mul_left
    _ ≤ 2 * (2 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ) := by
        gcongr
        exact tsum_lintegral_crossingJump_le hf n
    _ = 4 * ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by ring

omit [SigmaFiniteFiltration μ ℱ] in
/-- A step at which `f` does not move almost everywhere is a step at which none of the three
parts moves. -/
private theorem parts_ae_eq_of_ae_eq {n : ℤ} (hn : f (n + 1) =ᵐ[μ] f n) :
    goodPart μ ℱ f a (n + 1) =ᵐ[μ] goodPart μ ℱ f a n ∧
      badPart μ ℱ f a (n + 1) =ᵐ[μ] badPart μ ℱ f a n ∧
      jumpPart μ ℱ f a (n + 1) =ᵐ[μ] jumpPart μ ℱ f a n := by
  have hJ : crossingJump f a n =ᵐ[μ] 0 := by
    filter_upwards [hn] with ω hω
    simp [crossingJump, hω]
  have hE : μ[crossingJump f a n | ℱ n] =ᵐ[μ] 0 :=
    (condExp_congr_ae hJ).trans (by rw [condExp_zero])
  have hb : badPart μ ℱ f a (n + 1) =ᵐ[μ] badPart μ ℱ f a n := by
    filter_upwards [hn] with ω hω
    rw [badPart_succ]
    simp [Set.indicator_apply, hω]
  have hh : jumpPart μ ℱ f a (n + 1) =ᵐ[μ] jumpPart μ ℱ f a n := by
    filter_upwards [hJ, hE] with ω h₁ h₂
    rw [jumpPart_succ]
    simp [h₁, h₂]
  refine ⟨?_, hb, hh⟩
  filter_upwards [hn, hb, hh] with ω h₁ h₂ h₃
  simp only [goodPart, Pi.sub_apply, h₁, h₂, h₃]

/-- The backward limits of the three parts split the backward limit of `f` at the height. -/
private theorem ae_tendsto_parts (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ goodPart μ ℱ f a n ω) atBot
        (𝓝 ({x | ‖u x‖ < a}.indicator u ω)) ∧
      Tendsto (fun n ↦ badPart μ ℱ f a n ω) atBot
        (𝓝 ({x | (a : ℝ) ≤ ‖u x‖}.indicator u ω)) ∧
      Tendsto (fun n ↦ jumpPart μ ℱ f a n ω) atBot (𝓝 0) := by
  filter_upwards [ae_le_norm_backLim_or_mem_runStarted (a := a) hf hu, ae_tendsto_backLim hu]
    with ω hω hl
  obtain ⟨hlim, hu'⟩ := hl
  rcases hω with h | h
  · -- Where `‖f_{-∞}‖ ≥ a`, the bad part is `f` and the other parts vanish.
    have hp := parts_of_le_norm_backLim (μ := μ) (ℱ := ℱ) h
    have h' : (a : ℝ) ≤ ‖u ω‖ := hu' ▸ h
    rw [Set.indicator_of_notMem (show ω ∉ {x | ‖u x‖ < a} from not_lt.2 h'),
      Set.indicator_of_mem (show ω ∈ {x | (a : ℝ) ≤ ‖u x‖} from h'), ← hu']
    refine ⟨?_, ?_, ?_⟩
    · simp only [goodPart, jumpPart, Pi.sub_apply, (hp _).1, (hp _).2.1, (hp _).2.2, sub_self]
      exact tendsto_const_nhds
    · simpa only [(hp _).1] using hlim
    · simp only [jumpPart, Pi.sub_apply, (hp _).2.1, (hp _).2.2, sub_self]
      exact tendsto_const_nhds
  · -- Before the time `k₀` of a run set containing `ω`, only the compensators move.
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 h
    have h' : ‖u ω‖ < a := hu' ▸ hk₀.1
    rw [Set.indicator_of_mem (show ω ∈ {x | ‖u x‖ < a} from h'),
      Set.indicator_of_notMem (show ω ∉ {x | (a : ℝ) ≤ ‖u x‖} from not_le.2 h'), ← hu']
    have hev : ∀ᶠ n in atBot, badPart μ ℱ f a n ω = 0 ∧ jumpSum μ ℱ f a n ω = 0 :=
      (eventually_le_atBot k₀).mono fun n hn ↦ by
        have hrun := runSet_anti (by omega : n - 1 ≤ k₀) hk₀
        refine ⟨badPart_eq_zero hrun, ?_⟩
        rw [jumpSum_eq hrun]
        exact crossingJump_eq_zero fun hc ↦ not_le.2 (hk₀.2.1 _ (by omega)) hc.1
    have hfin : compensator μ ℱ f a (k₀ + 1) ω ≠ ∞ := (hk₀.2.2.trans ENNReal.coe_lt_top).ne
    have hV : Tendsto (fun n ↦ compSum μ ℱ f a n ω) atBot (𝓝 0) := by
      have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_compensator_atBot hfin)
      rw [ENNReal.toReal_zero] at hc
      refine squeeze_zero_norm' ((eventually_le_atBot (k₀ + 1)).mono fun n hn ↦ ?_) hc
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono ((compensator_mono hn ω).trans_lt hfin.lt_top).ne
        (eNorm_compSum_le n ω).2
    refine ⟨?_, tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.1.symm), ?_⟩
    · have hlim' := hlim.add hV
      rw [add_zero] at hlim'
      refine hlim'.congr' (hev.mono fun n hn ↦ ?_)
      simp only [goodPart, jumpPart, Pi.sub_apply, hn.1, hn.2]
      abel
    · have hV' := hV.neg
      rw [neg_zero] at hV'
      refine hV'.congr' (hev.mono fun n hn ↦ ?_)
      simp only [jumpPart, Pi.sub_apply, hn.2, zero_sub]

/-! ### The two-sided Gundy decomposition -/

/-- **The Gundy decomposition of a martingale indexed by `ℤ`.** Let `f` be a martingale indexed by
`ℤ` with values in a real Banach space, on a filtration with σ-finite levels, and let `u` be its
almost everywhere limit at `-∞`. At any height `a ≥ 0`, `f = g + b + h` is a sum of three
martingales for the same filtration. At `-∞` the backward limit is split at the height:
`g_{-∞} = 1_{‖u‖ < a} u`, `b_{-∞} = 1_{‖u‖ ≥ a} u` and `h_{-∞} = 0`, as almost everywhere limits.
A step at which `f` does not move almost everywhere is a step at which none of the three parts
moves. At every time `n`:

* `‖gₙ‖ ≤ 2a` almost everywhere and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* `a · μ {ω | 0 < b★ₙ ω} ≤ 3‖fₙ‖₁`, where `b★ₙ = sup_{j ≤ n} ‖bⱼ‖` is `TauCeti.runningMax`;
* `∑_{j ≤ n} ‖hⱼ - hⱼ₋₁‖₁ ≤ 4‖fₙ‖₁`. -/
theorem exists_gundy_decomposition_int (hf : Martingale f ℱ μ) {u : Ω → E}
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (u ω))) (a : ℝ≥0) :
    ∃ g b h : ℤ → Ω → E, Martingale g ℱ μ ∧ Martingale b ℱ μ ∧ Martingale h ℱ μ ∧
      (∀ n, f n = g n + b n + h n) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atBot (𝓝 ({x | ‖u x‖ < a}.indicator u ω)) ∧
        Tendsto (fun n ↦ b n ω) atBot (𝓝 ({x | (a : ℝ) ≤ ‖u x‖}.indicator u ω)) ∧
        Tendsto (fun n ↦ h n ω) atBot (𝓝 0)) ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n →
        g (n + 1) =ᵐ[μ] g n ∧ b (n + 1) =ᵐ[μ] b n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      ∀ n, (∀ᵐ ω ∂μ, ‖g n ω‖ ≤ 2 * a) ∧ eLpNorm (g n) 1 μ ≤ 3 * eLpNorm (f n) 1 μ ∧
        (a : ℝ≥0∞) * μ {ω | 0 < TauCeti.runningMax b n ω} ≤ 3 * eLpNorm (f n) 1 μ ∧
        ∑' j : {k : ℤ // k ≤ n}, eLpNorm (h j - h (j - 1)) 1 μ ≤ 4 * eLpNorm (f n) 1 μ := by
  have hb := martingale_badPart (a := a) hf hu
  have hh := martingale_jumpPart (a := a) hf
  have hg : Martingale (goodPart μ ℱ f a) ℱ μ := (hf.sub hb).sub hh
  have hN (n : ℤ) : eLpNorm (f n) 1 μ = ∫⁻ ω, ‖f n ω‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_eNorm (hf.integrable n).aestronglyMeasurable
  refine ⟨goodPart μ ℱ f a, badPart μ ℱ f a, jumpPart μ ℱ f a, hg, hb, hh, fun n ↦ ?_,
    ae_tendsto_parts hf hu, fun n hn ↦ parts_ae_eq_of_ae_eq hn, fun n ↦
      ⟨ae_norm_goodPart_le hf hu n, ?_, (hN n).symm ▸ mul_measure_runningMax_badPart_le hf hu n,
        (hN n).symm ▸ tsum_eLpNorm_jumpPart_sub_le hf n⟩⟩
  · ext ω
    simp only [goodPart, Pi.add_apply, Pi.sub_apply]
    abel
  · rw [eLpNorm_one_eq_lintegral_eNorm (hg.integrable n).aestronglyMeasurable, hN]
    exact lintegral_goodPart_le hf hu n

end MeasureTheory.Martingale
