/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Elementary tail bounds

## Main results

* `TauCeti.measureReal_le_abs_le_add`: the tail event of an absolute value is the union of the
  upper and lower tails, so its measure is at most the sum of their measures.
* `TauCeti.measureReal_mul_lt_abs_inv_mul_sub_le`: for `k ≥ 0`, the measure of the relative
  deviation event `ε τ < |k⁻¹ X - τ|` is at most the sum of the measures of the events
  `X ≥ (1 + ε) k τ` and `X < (1 - ε) k τ`.
* `TauCeti.measureReal_le_and_le_le_of_le_mul_pow`: if the point masses of a variable with values in
  `ℕ` are at most `C ρ ^ t` for `k ≤ t ≤ m`, then the event that it lies between `k` and `m` has
  measure at most `C ρ ^ k / (1 - ρ)`.
* `TauCeti.ofReal_mul_measure_inter_le_norm_le`: comparison of the weighted measures of two
  superlevel sets of a norm at comparable thresholds.
* `AEMeasurable.measure_lt_le_of_measure_le_le`: under probability measures, comparing
  sublevel probabilities gives the reverse comparison of strict upper tails.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The measure of the event `ε ≤ |f|` is at most the sum of the measures of the upper tail
`ε ≤ f` and the lower tail `ε ≤ -f`. -/
theorem measureReal_le_abs_le_add {f : Ω → ℝ} {ε : ℝ} :
    μ.real {ω | ε ≤ |f ω|} ≤
      μ.real {ω | ε ≤ f ω} + μ.real {ω | ε ≤ -f ω} := by
  have hset : {ω | ε ≤ |f ω|} = {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_abs'.1 h with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl h'
    · rintro (h | h)
      · exact le_abs'.2 (Or.inr h)
      · exact le_abs'.2 (Or.inl (by linarith))
  rw [hset]
  exact measureReal_union_le _ _

/-- For `k ≥ 0`, the relative deviation event `ε τ < |k⁻¹ X - τ|` has at most the sum of the
measures of the events `X ≥ (1 + ε) k τ` and `X < (1 - ε) k τ`. The numbers `ε` and `τ` may have
any sign. -/
theorem measureReal_mul_lt_abs_inv_mul_sub_le [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {k τ : ℝ} [IsFiniteMeasure μ] (hk : 0 ≤ k) (ε : ℝ) :
    μ.real {ω | ε * τ < |k⁻¹ * X ω - τ|} ≤
      μ.real {ω | (1 + ε) * k * τ ≤ X ω} + μ.real {ω | X ω < (1 - ε) * k * τ} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  rcases hk.eq_or_lt with rfl | hk
  · -- For `k = 0` the two events cover the whole space.
    simpa using le_or_gt 0 (X ω)
  have hkX : k * (k⁻¹ * X ω) = X ω := mul_inv_cancel_left₀ hk.ne' _
  rcases lt_abs.1 hω with h | h
  · exact Or.inl (by nlinarith [mul_lt_mul_of_pos_left h hk])
  · exact Or.inr (by nlinarith [mul_lt_mul_of_pos_left h hk])

/-- **A geometric tail bound.** If the measure of the event `X = t` is at most `C ρ ^ t` for every
`t` between `k` and `m`, with `0 ≤ ρ < 1`, then the measure of the event `k ≤ X ≤ m` is at most the
sum `C ρ ^ k / (1 - ρ)` of the whole geometric series from `t = k` on. -/
theorem measureReal_le_and_le_le_of_le_mul_pow {X : Ω → ℕ} {k m : ℕ} {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ t, k ≤ t → t ≤ m → μ.real {ω | X ω = t} ≤ C * ρ ^ t) :
    μ.real {ω | k ≤ X ω ∧ X ω ≤ m} ≤ C * ρ ^ k / (1 - ρ) := by
  have hset : {ω | k ≤ X ω ∧ X ω ≤ m} = ⋃ t ∈ Finset.Ico k (m + 1), {ω | X ω = t} := by
    ext ω
    simp
  rw [hset]
  calc _ ≤ ∑ t ∈ Finset.Ico k (m + 1), μ.real {ω | X ω = t} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.Ico k (m + 1), C * ρ ^ t := Finset.sum_le_sum fun t ht ↦
        h t (Finset.mem_Ico.1 ht).1 (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 ht).2)
    _ ≤ C * (ρ ^ k / (1 - ρ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ0 hρ) hC
    _ = _ := (mul_div_assoc _ _ _).symm

/-- **Superlevel sets of a norm at comparable thresholds.** If `a' < a ≤ b` and `0 < c`, then
`a μ(s ∩ {c a ≤ ‖f‖}) ≤ b μ(s ∩ {c a' < ‖f‖})`, with the numbers read in `ℝ≥0∞`. No measurability is
needed, and the numbers `a`, `a'` and `b` can have any sign. -/
theorem ofReal_mul_measure_inter_le_norm_le {F : Type*} [SeminormedAddCommGroup F] {s : Set Ω}
    {f : Ω → F} {a a' b c : ℝ} (hc : 0 < c) (haa' : a' < a) (hab : a ≤ b) :
    ENNReal.ofReal a * μ (s ∩ {ω | c * a ≤ ‖f ω‖}) ≤
      ENNReal.ofReal b * μ (s ∩ {ω | ENNReal.ofReal (c * a') < ‖f ω‖ₑ}) := by
  rcases le_or_gt a 0 with ha | ha
  · simp [ENNReal.ofReal_of_nonpos ha]
  gcongr with ω
  intro hω
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos hc ha).trans_le hω)).2
    ((mul_lt_mul_of_pos_left haa' hc).trans_le hω)

end TauCeti

/-- If `g ≤ t` is at most as likely as `f ≤ t`, then `t < f` is at most as likely as `t < g`.
The two random variables take values in a linear order and may live on different probability
spaces. Only `f` needs to be almost everywhere measurable. -/
theorem AEMeasurable.measure_lt_le_of_measure_le_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [LinearOrder γ] [TopologicalSpace γ]
    [ClosedIicTopology γ] [MeasurableSpace γ] [OpensMeasurableSpace γ] {f : α → γ} {g : β → γ}
    (hf : AEMeasurable f μ) {t : γ} (h : ν {x | g x ≤ t} ≤ μ {x | f x ≤ t}) :
    μ {x | t < f x} ≤ ν {x | t < g x} := by
  have hm : NullMeasurableSet {x | f x ≤ t} μ :=
    hf.nullMeasurableSet_preimage measurableSet_Iic
  have hle := (tsub_le_tsub_left h 1).trans (by
    simpa only [compl_compl] using Measure.one_sub_measure_compl_le ν {x | g x ≤ t}ᶜ)
  rw [← prob_compl_eq_one_sub₀ hm] at hle
  simpa only [Set.compl_ofPred, not_le] using hle
