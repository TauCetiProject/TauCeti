/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Exponential moments of bounded functions by slabs of the range

Let `f : X → ℝ` satisfy `m ≤ f ≤ M`, and let `δ > 0`. Splitting the range `[m, M]` of `f` into
finitely many superlevel slabs `{c k ≤ f}` with lower edges `c k = m + k δ` bounds the
exponential moment `∫⁻ exp (f / e) dν` by a finite sum of `exp ((c k + δ) / e) ν {c k ≤ f}`.
No measurability of `f` is needed: `ν` of a set is its outer measure. This is the step of the
upper bound of Varadhan's lemma that reduces an exponential moment to measures of closed sets.
The slabs form a weighted cover of `X`, so the bound is an instance of
`TauCeti.setLIntegral_le_tsum_of_ae_exists_mul_measure_le`.

## Main results

* `TauCeti.lintegral_ofReal_exp_div_le_sum_slabs`: the slab bound.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- **Slab bound.** Let `m ≤ f ≤ M` and `δ > 0`, and split the range `[m, M]` of `f` into the
slabs `{c k ≤ f}` with lower edges `c k = m + k δ`, `k < ⌊(M - m) / δ⌋₊ + 1`. Then the
exponential moment `∫⁻ exp (f / e) dν` is at most the sum over the slabs of
`exp ((c k + δ) / e) ν {c k ≤ f}`. No measurability is needed: `ν` of a set is its outer
measure. -/
theorem lintegral_ofReal_exp_div_le_sum_slabs {f : X → ℝ} {m M : ℝ} (hfm : ∀ x, m ≤ f x)
    (hfM : ∀ x, f x ≤ M) {δ : ℝ} (hδ : 0 < δ) (e : ℝ≥0) (ν : Measure X) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (f x / e)) ∂ν ≤
      ∑ k ∈ Finset.range (⌊(M - m) / δ⌋₊ + 1),
        ENNReal.ofReal (Real.exp ((m + k * δ + δ) / e)) * ν {x | m + k * δ ≤ f x} := by
  -- The slabs, indexed by `Finset.range`, form a weighted cover of `X`.
  rw [← setLIntegral_univ, ← Finset.tsum_subtype]
  refine setLIntegral_le_tsum_of_ae_exists_mul_measure_le
    (S := fun k : Finset.range (⌊(M - m) / δ⌋₊ + 1) ↦ {x | m + (k : ℕ) * δ ≤ f x})
    (.of_forall fun x _ ↦ ?_)
  -- The point `x` lies in the slab with index `⌊(f x - m) / δ⌋₊`.
  have h0 : 0 ≤ (f x - m) / δ := div_nonneg (by linarith [hfm x]) hδ.le
  have hk1 := (le_div_iff₀ hδ).1 (Nat.floor_le h0)
  have hk2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((f x - m) / δ))
  refine ⟨⟨⌊(f x - m) / δ⌋₊, Finset.mem_range.2 <| Nat.lt_succ_of_le <|
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hfM x]) hδ.le)⟩,
    Set.mem_ofPred.2 (by linarith), ?_⟩
  gcongr
  linarith

end TauCeti
