/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Balance of transition rates and Kelly's reversal lemma

Transition rates on a type `S` with decidable equality are functions `q : S → S → ℝ≥0∞`. The
diagonal of `q` is never read. Weights `π : S → ℝ≥0∞` are not normalised, and they may take the
values `0` and `⊤`. No finiteness, summability or regularity of `q` is assumed.

## Main definitions

* `TauCeti.Probability.outRate q i`: the total rate `∑_{j ≠ i} q i j` out of `i`.
* `TauCeti.Probability.IsBalanced q π`: for every state `j`, the flow `∑_{i ≠ j} π i * q i j`
  into `j` equals the flow `π j * outRate q j` out of `j` (Kelly's equilibrium equations).
* `TauCeti.Probability.reverseRate q π`: the reversed rates `π k * q k j / π j` from `j` to `k`.

## Main statements

* `TauCeti.Probability.isBalanced_of_reversed`: **Kelly's reversal lemma**. If rates `q'` have
  the out-rates of `q` and `π j * q j k = π k * q' k j` for all `j ≠ k`, then `π` is balanced for
  `q` and for `q'`. Detailed balance is the case `q' = q`.
* `TauCeti.Probability.IsBalanced.const_mul`: balance passes to a constant multiple of the
  weights.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Theorem 1.12, p. 28, and
  Theorem 1.13, p. 30.
-/

public section

open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*} [DecidableEq S]

/-- The **total rate out of** `i`: the sum of `q i j` over the states `j ≠ i`. -/
noncomputable def outRate (q : S → S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ∑' j, if j = i then 0 else q i j

/-- The defining formula of `outRate`. -/
theorem outRate_def (q : S → S → ℝ≥0∞) (i : S) :
    outRate q i = ∑' j, if j = i then 0 else q i j := (rfl)

/-- **Global balance**: for every state `j`, the flow `∑_{i ≠ j} π i * q i j` into `j` equals the
flow `π j * outRate q j` out of `j`. -/
def IsBalanced (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : Prop :=
  ∀ j, (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q j

/-- The equations defining `IsBalanced`. -/
theorem isBalanced_iff {q : S → S → ℝ≥0∞} {π : S → ℝ≥0∞} :
    IsBalanced q π ↔ ∀ j, (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q j :=
  Iff.rfl

omit [DecidableEq S] in
/-- The **reversed rates** of `q` with respect to the weights `π`:
`reverseRate q π j k = π k * q k j / π j`. The rates are the reversed jump rates only where
`π j ≠ 0` and `π j ≠ ⊤`: by the conventions of `ℝ≥0∞`, the rate is `0` when `π j = ⊤`, and
`⊤` when `π j = 0` and `π k * q k j ≠ 0`. -/
noncomputable def reverseRate (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : S → S → ℝ≥0∞ :=
  fun j k ↦ π k * q k j / π j

omit [DecidableEq S] in
/-- The defining formula of `reverseRate`. -/
theorem reverseRate_apply (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) (j k : S) :
    reverseRate q π j k = π k * q k j / π j := (rfl)

/-- Balance passes to a constant multiple of the weights. -/
theorem IsBalanced.const_mul {q : S → S → ℝ≥0∞} {π : S → ℝ≥0∞} (h : IsBalanced q π)
    (c : ℝ≥0∞) : IsBalanced q fun i ↦ c * π i := by
  refine isBalanced_iff.2 fun j ↦ ?_
  simp only [mul_assoc, ← isBalanced_iff.1 h j, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

/-- The inflow at `j` written through rates `q'` that satisfy `π i * q i j = π j * q' j i` for
`i ≠ j` is `π j * outRate q' j`. -/
private theorem tsum_inflow_eq_mul_outRate (q q' : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) (j : S)
    (h : ∀ i, i ≠ j → π i * q i j = π j * q' j i) :
    (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q' j := by
  rw [outRate_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  split_ifs with hij
  · exact (mul_zero _).symm
  · exact h i hij

/-- **Kelly's reversal lemma.** If rates `q'` have the same out-rates as `q` and
`π j * q j k = π k * q' k j` for all `j ≠ k`, then `π` is balanced for `q` and for `q'`. The
weights may take the values `0` and `⊤`. -/
theorem isBalanced_of_reversed {q q' : S → S → ℝ≥0∞} {π : S → ℝ≥0∞}
    (hout : ∀ j, outRate q' j = outRate q j)
    (hrev : ∀ j k, j ≠ k → π j * q j k = π k * q' k j) :
    IsBalanced q π ∧ IsBalanced q' π := by
  refine ⟨isBalanced_iff.2 fun j ↦ ?_, isBalanced_iff.2 fun j ↦ ?_⟩
  · rw [tsum_inflow_eq_mul_outRate q q' π j fun i hij ↦ hrev i j hij, hout]
  · rw [tsum_inflow_eq_mul_outRate q' q π j fun i hij ↦ (hrev j i (Ne.symm hij)).symm, hout]

end TauCeti.Probability
