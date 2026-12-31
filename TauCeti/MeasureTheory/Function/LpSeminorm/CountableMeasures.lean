/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# A common dominating measure for countably many finite measures

Countably many finite measures `ν k` are all dominated by a single finite measure, up to constants
which depend on `k`: a weighted sum `∑ k, c k • ν k` with small enough positive weights. The
weights can be chosen so that countably many given functions `f n` which are in `Lᵖ(ν k)` for every
`k`, `p < ∞`, are also in `Lᵖ` of the sum. Approximating the functions in `Lᵖ` of the dominating
measure then approximates them in all the spaces `Lᵖ(ν k)` at the same rate.

For `p = ∞` there may be no such measure, even for one function: its essential suprema for the
measures `ν k` can be unbounded.

## Main statements

* `TauCeti.exists_isFiniteMeasure_memLp_forall_le_smul`: the common dominating measure.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemma 1.

## Provenance

The weighted sum of the measures is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, in the proof of `exists_isApproxSeq`.
There the exponent is `2` and the measures are those of a control process.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ε κ κ' : Type*} {mα : MeasurableSpace α} [TopologicalSpace ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] [ENorm ε] [Countable κ] [Countable κ'] {p : ℝ≥0∞}

/-- Countably many finite functions `a n` on a countable type are all dominated by a single finite
function `w`, up to finite constants which depend on `n`. -/
private theorem exists_ne_top_forall_le_mul {a : κ' → κ → ℝ≥0∞} (ha : ∀ n k, a n k ≠ ∞) :
    ∃ w : κ → ℝ≥0∞, (∀ k, w k ≠ ∞) ∧ ∀ n, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k, a n k ≤ C * w k := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat κ
  obtain ⟨e', he'⟩ := Countable.exists_injective_nat κ'
  -- `w k` bounds `a n k` for the finitely many `n` coded before `k`; for a given `n`, only
  -- finitely many `k` are left
  have hs (k : κ) : {n | e' n ≤ e k}.Finite := (Set.finite_Iic (e k)).preimage he'.injOn
  have ht (n : κ') : {k | e k ≤ e' n}.Finite := (Set.finite_Iic (e' n)).preimage he.injOn
  refine ⟨fun k ↦ 1 + ∑ n ∈ (hs k).toFinset, a n k,
    fun k ↦ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun n _ ↦ ha n k⟩,
    fun n ↦ ⟨1 + ∑ k ∈ (ht n).toFinset, a n k,
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun k _ ↦ ha n k⟩,
      fun k ↦ ?_⟩⟩
  rcases le_total (e' n) (e k) with h | h
  · have hn : a n k ≤ ∑ m ∈ (hs k).toFinset, a m k :=
      Finset.single_le_sum (f := fun m ↦ a m k) (fun _ _ ↦ zero_le) ((hs k).mem_toFinset.2 h)
    exact (hn.trans le_add_self).trans (le_mul_of_one_le_left zero_le le_self_add)
  · have hk : a n k ≤ ∑ j ∈ (ht n).toFinset, a n j :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) ((ht n).mem_toFinset.2 h)
    exact (hk.trans le_add_self).trans (le_mul_of_one_le_right zero_le le_self_add)

/-- **A common dominating measure.** If countably many functions `f n` are in `Lᵖ(ν k)` for
countably many finite measures `ν k`, `p < ∞`, then there is a finite measure `μ` such that every
`f n` is in `Lᵖ(μ)` and every `ν k` is at most a finite multiple of `μ`. -/
theorem exists_isFiniteMeasure_memLp_forall_le_smul (hp : p ≠ ∞) {ν : κ → Measure α}
    [∀ k, IsFiniteMeasure (ν k)] {f : κ' → α → ε} (hf : ∀ n k, MemLp (f n) p (ν k)) :
    ∃ μ : Measure α, IsFiniteMeasure μ ∧ (∀ n, MemLp (f n) p μ) ∧
      ∀ k, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ν k ≤ c • μ := by
  have h_int (n : κ') (k : κ) : ∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂ν k ≠ ∞ := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (hf n k).eLpNorm_lt_top).ne
  obtain ⟨w, hw, hw_le⟩ := exists_ne_top_forall_le_mul h_int
  -- The weights `δ k` make the masses and the integrals of `‖f n‖ᵖ` summable.
  obtain ⟨δ, hδ, hδ_sum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun k ↦ ν k Set.univ + w k) fun k ↦ ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hw k⟩
  have hδ_lt : ∑' k, (ν k Set.univ + w k) * δ k < ∞ := hδ_sum.trans ENNReal.one_lt_top
  set μ : Measure α := Measure.sum fun k ↦ (δ k : ℝ≥0∞) • ν k
  have hμ : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt ?_ hδ_lt⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_le_tsum fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  refine ⟨μ, hμ, fun n ↦ ?_, fun k ↦ ⟨(δ k : ℝ≥0∞)⁻¹,
    ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (hδ k).ne'), ?_⟩⟩
  · have hfm : AEStronglyMeasurable (f n) μ :=
      aestronglyMeasurable_sum_measure_iff.2 fun k ↦ (hf n k).aestronglyMeasurable.smul_measure _
    rcases eq_or_ne p 0 with rfl | hp0
    · exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 (by simp [eLpNorm_exponent_zero hfm])
    obtain ⟨C, hC, hCw⟩ := hw_le n
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hfm, lintegral_sum_measure]
    refine (tsum_le_tsum fun k ↦ ?_).trans_lt
      (ENNReal.tsum_mul_left.trans_lt (ENNReal.mul_lt_top hC.lt_top hδ_lt))
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm, ← mul_assoc]
    gcongr
    exact (hCw k).trans (mul_le_mul_right le_add_self C)
  · calc ν k = (δ k : ℝ≥0∞)⁻¹ • (δ k : ℝ≥0∞) • ν k := by
          rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hδ k).ne')
            ENNReal.coe_ne_top, one_smul]
      _ ≤ (δ k : ℝ≥0∞)⁻¹ • μ := by
          gcongr
          exact Measure.le_sum (fun k ↦ (δ k : ℝ≥0∞) • ν k) k

end TauCeti
