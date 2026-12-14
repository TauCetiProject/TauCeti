/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# `Lᵖ` bounds from a geometric tail recursion

Let `f` take values in `[0, ∞]`. Suppose that raising the level by a fixed step `a > 0` multiplies
the measure of the superlevel set by at most `η`:

`μ {t + a < f} ≤ η μ {t < f}` for every `t > 0`.

Iterating, `μ {j a < f} ≤ ηʲ μ {0 < f}` for every natural number `j`
(`TauCeti.measure_natCast_mul_lt_le_pow_mul`). Since `f ≤ a ∑ⱼ 1_{j a < f}`
(`ENNReal.le_tsum_ite_natCast_mul_lt`), Minkowski's inequality for series gives, for `1 ≤ p`,

`‖f‖_p ≤ a (1 - η^(1/p))⁻¹ μ {0 < f}^(1/p)`

(`TauCeti.eLpNorm_le_of_measure_lt_add_le`). All quantities are extended nonnegative numbers, so
the bound needs no assumption `η < 1`: for `η ≥ 1` the right side is infinite unless `f`
vanishes almost everywhere. Measurability of `f` is needed only because Mathlib's `Lᵖ` seminorm is
infinite on functions that are not almost everywhere strongly measurable.

This is the step that turns the recursive decay of the distribution function produced by a
stopping argument into a moment bound, as in the John–Nirenberg inequality for adapted sequences
(T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
pp. 187–191).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {a : ℝ≥0} {η : ℝ≥0∞}

/-- If each step of size `a` in the level multiplies the measure of the superlevel set by at
most `η`, then the superlevel set at `j a` has measure at most `ηʲ` times that of the support. -/
theorem measure_natCast_mul_lt_le_pow_mul
    (h : ∀ t : ℝ≥0∞, 0 < t → μ {x | t + a < f x} ≤ η * μ {x | t < f x}) (j : ℕ) :
    μ {x | (j : ℝ≥0∞) * a < f x} ≤ η ^ j * μ {x | 0 < f x} := by
  -- Above a positive offset `s`, the recursion iterates `j` times.
  have hstep : ∀ s : ℝ≥0∞, 0 < s →
      μ {x | (j : ℝ≥0∞) * a + s < f x} ≤ η ^ j * μ {x | 0 < f x} := by
    intro s hs
    refine le_trans ?_ (mul_le_mul_right
      (measure_mono (ofPred_subset_ofPred.2 fun x hx ↦ hs.trans hx)) _)
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : ((j + 1 : ℕ) : ℝ≥0∞) * a + s = ((j : ℝ≥0∞) * a + s) + a := by
        push_cast; ring
      rw [heq, pow_succ', mul_assoc]
      exact (h _ (hs.trans_le le_add_self)).trans (mul_le_mul_right ih _)
  -- Let the offset decrease to zero along `(n + 1)⁻¹`.
  set S : ℕ → Set α := fun n ↦ {x | (j : ℝ≥0∞) * a + ((n : ℝ≥0∞) + 1)⁻¹ < f x}
  have hS : Monotone S := fun n n' hnn' x (hx : _ < f x) ↦
    lt_of_le_of_lt (add_le_add_right (ENNReal.inv_le_inv.2 (by gcongr)) _) hx
  have hunion : ⋃ n, S n = {x | (j : ℝ≥0∞) * a < f x} := by
    ext x
    simp only [S, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt le_self_add hn
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne'
      refine ⟨n, ?_⟩
      have hle : ((n : ℝ≥0∞) + 1)⁻¹ < f x - (j : ℝ≥0∞) * a :=
        lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hn
      exact lt_tsub_iff_left.1 hle
  rw [← hunion]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop hS) fun n ↦
    hstep _ (ENNReal.inv_pos.2 (by finiteness))

/-- **`Lᵖ` bound from a geometric tail recursion.** Let `f` take values in `[0, ∞]`, and suppose
that `μ {t + a < f} ≤ η μ {t < f}` for every `t > 0`, where `a > 0`. Then for `1 ≤ p`,
`‖f‖_p ≤ a (1 - η^(1/p))⁻¹ μ {0 < f}^(1/p)`. The right side is infinite for `p = ∞`, and for
`η ≥ 1` unless `μ {0 < f} = 0`. -/
theorem eLpNorm_le_of_measure_lt_add_le (hf : AEMeasurable f μ) (ha : 0 < a)
    (h : ∀ t : ℝ≥0∞, 0 < t → μ {x | t + a < f x} ≤ η * μ {x | t < f x})
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p μ ≤ a * (1 - η ^ (1 / p.toReal))⁻¹ * μ {x | 0 < f x} ^ (1 / p.toReal) := by
  -- Measurable hulls of the superlevel sets at the levels `j a`.
  set T : ℕ → Set α := fun j ↦ toMeasurable μ {x | (j : ℝ≥0∞) * a < f x}
  have hpow : 0 ≤ 1 / p.toReal := by positivity
  calc eLpNorm f p μ
      ≤ eLpNorm (fun x ↦ ∑' j, (T j).indicator (fun _ ↦ (a : ℝ≥0∞)) x) p μ := by
        refine eLpNorm_mono_eNorm hf.aestronglyMeasurable fun x ↦ ?_
        simp only [eNorm_eq_self]
        refine (ENNReal.le_tsum_ite_natCast_mul_lt (ENNReal.coe_ne_zero.2 ha.ne') (f x)).trans
          (tsum_le_tsum fun j ↦ ?_)
        split_ifs with hj
        · exact (indicator_of_mem (subset_toMeasurable μ {y | (j : ℝ≥0∞) * a < f y} hj)
            fun _ ↦ (a : ℝ≥0∞)).ge
        · exact zero_le
    _ ≤ ∑' j, (a : ℝ≥0∞) * μ (T j) ^ (1 / p.toReal) :=
        MeasureTheory.eLpNorm_tsum_indicator_const_le
          (fun j ↦ (measurableSet_toMeasurable _ _).nullMeasurableSet) _ hp
    _ ≤ ∑' j : ℕ, (a : ℝ≥0∞) * ((η ^ (1 / p.toReal)) ^ j * μ {x | 0 < f x} ^ (1 / p.toReal)) := by
        refine tsum_le_tsum fun j ↦ mul_le_mul_right ?_ _
        have hcomm : (η ^ (1 / p.toReal)) ^ j = (η ^ j) ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul_natCast, mul_comm, ENNReal.rpow_natCast_mul]
        rw [measure_toMeasurable, hcomm, ← ENNReal.mul_rpow_of_nonneg _ _ hpow]
        exact ENNReal.rpow_le_rpow (measure_natCast_mul_lt_le_pow_mul h j) hpow
    _ = a * (1 - η ^ (1 / p.toReal))⁻¹ * μ {x | 0 < f x} ^ (1 / p.toReal) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_assoc]

end TauCeti
