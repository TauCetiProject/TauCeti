/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Metzler
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.Indicator

/-!
# Balance equations for jump rates

Jump rates on a type `S` are a function `q : S → S → ℝ≥0∞`; only the off-diagonal entries
`q i j` (`j ≠ i`) are rates of jumps from `i` to `j`, and `outRate` and `IsBalanced` ignore the
diagonal (`outRate_congr`, `isBalanced_congr`). Weights `π : S → ℝ≥0∞` are not normalised.
Nothing is assumed about summability or finiteness: zero and infinite rates and weights are
allowed, and sums are `tsum`s in `ℝ≥0∞`.

* `TauCeti.Probability.outRate q i` is the total rate `∑_{j ≠ i} q i j` of leaving `i`.
* `TauCeti.Probability.IsBalanced q π` says that the flow `∑_{i ≠ j} π i * q i j` into every
  state `j` equals the flow `π j * outRate q j` out of it (Kelly's equilibrium equations).
* `TauCeti.Probability.reverseRate q π j k = π k * q k j / π j` are the reversed rates.
* `TauCeti.Probability.truncate q A` keeps the rates between states of `A`.

These are the equilibrium equations of a continuous-time chain with jump rates `q`; no process
is constructed here, and for unbounded rates balance need not describe one.

## Main results

* `TauCeti.Probability.isBalanced_of_reversed`: **Kelly's reversal lemma.** If rates `q'` have
  the out-rates of `q` and `π j * q j k = π k * q' k j` for `j ≠ k`, then `π` is balanced for
  `q` and for `q'`. Detailed balance (`isBalanced_of_detailedBalance`) is the case `q' = q`.
* `TauCeti.Probability.isBalanced_iff_outRate_reverseRate_eq_outRate`: for weights that are
  neither `0` nor `⊤`, `π` is balanced exactly when the reversed rates have the out-rates of `q`
  (state by state: `outRate_reverseRate_eq_outRate_iff`); then `π` is balanced for the reversed
  rates (`isBalanced_reverseRate`, which needs only finite weights, because balance stops all flow
  into a state of weight `0`: `IsBalanced.mul_eq_zero_of_eq_zero`), and reversing twice gives
  back `q` (`reverseRate_reverseRate`).
* For balanced weights, reversal never increases the out-rate
  (`IsBalanced.outRate_reverseRate_le`). At a state of finite weight, even zero, the reversed
  flow out along each edge equals the original flow in (`IsBalanced.mul_reverseRate`).
* `TauCeti.Probability.IsBalanced.subtype`: balanced weights restrict to a set of states that no
  rate enters or leaves.
* `TauCeti.Probability.isBalanced_ofReal_iff_vecMul_eq_zero`: on a finite state space, for a
  Q-matrix `Q` and a nonnegative row vector `p`, balance of `p` for the rates `Q i j` (`i ≠ j`)
  is stationarity `p ᵥ* Q = 0`.
* `TauCeti.Probability.isBalanced_truncate_iff`: for balanced weights with finite outflows on
  `A`, the restriction of `π` to `A` is balanced for the truncated rates if and only if the
  partial balance equations across the boundary of `A` hold. Detailed balance gives them
  (`partialBalance_of_detailedBalance`), and in that case the truncation is balanced with no
  finiteness assumption (`isBalanced_truncate_of_detailedBalance`).

`Matrix.reversedRate` is the real-matrix counterpart of `reverseRate` for finite state spaces,
with the diagonal chosen to make the rows sum to zero.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979: the equilibrium equations,
  p. 29 and p. 41; Theorem 1.12, p. 28; Theorem 1.13 and (1.27)–(1.28), pp. 30–31;
  Exercise 1.6.2 and (1.24), p. 27.
-/

public section

open Finset Matrix
open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*}

section Rates

variable {q q' : S → S → ℝ≥0∞} {π : S → ℝ≥0∞}

/-- The **reversed rates** of `q` with respect to the weights `π`:
`reverseRate q π j k = π k * q k j / π j` (Kelly, Theorem 1.12). In `ℝ≥0∞`, cancellation
gives the flow identity `mul_reverseRate` when `π j` is nonzero and finite. Under balance,
the identity also holds when `π j = 0` (`IsBalanced.mul_reverseRate`), since every flow
into `j` then vanishes. -/
noncomputable def reverseRate (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : S → S → ℝ≥0∞ :=
  fun j k ↦ π k * q k j / π j

theorem reverseRate_apply (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) (j k : S) :
    reverseRate q π j k = π k * q k j / π j := by
  rw [reverseRate]

/-- The flow `π j * reverseRate q π j k` of the reversed rates is the flow `π k * q k j` of the
original rates in the opposite direction. -/
theorem mul_reverseRate {j : S} (h₀ : π j ≠ 0) (h : π j ≠ ⊤) (k : S) :
    π j * reverseRate q π j k = π k * q k j := by
  rw [reverseRate_apply, ENNReal.mul_div_cancel h₀ h]

/-- Reversing twice gives back the original rates at states of nonzero finite weight. -/
@[simp]
theorem reverseRate_reverseRate {j k : S} (hj₀ : π j ≠ 0) (hj : π j ≠ ⊤) (hk₀ : π k ≠ 0)
    (hk : π k ≠ ⊤) : reverseRate (reverseRate q π) π j k = q j k := by
  rw [reverseRate_apply, mul_reverseRate hk₀ hk, mul_comm, ENNReal.mul_div_cancel_right hj₀ hj]

variable [DecidableEq S]

/-- The **total rate out of** `i`: the sum of the rates `q i j` over the states `j ≠ i`. The
diagonal rate `q i i` is not read. -/
noncomputable def outRate (q : S → S → ℝ≥0∞) (i : S) : ℝ≥0∞ :=
  ∑' j, if j = i then 0 else q i j

theorem outRate_def (q : S → S → ℝ≥0∞) (i : S) :
    outRate q i = ∑' j, if j = i then 0 else q i j := by
  rw [outRate]

/-- The out-rate at `i` depends only on the rates `q i j` with `j ≠ i`. -/
theorem outRate_congr {i : S} (h : ∀ j, j ≠ i → q i j = q' i j) : outRate q i = outRate q' i := by
  rw [outRate_def, outRate_def]
  refine tsum_congr fun j ↦ ?_
  split_ifs with hj
  exacts [rfl, h j hj]

/-- **Global balance** of the weights `π` for the rates `q`: at every state `j`, the flow
`∑_{i ≠ j} π i * q i j` into `j` equals the flow `π j * outRate q j` out of `j`. The weights need
not be normalised, finite or positive. -/
def IsBalanced (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) : Prop :=
  ∀ j, (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q j

theorem isBalanced_iff :
    IsBalanced q π ↔ ∀ j, (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q j := by
  rw [IsBalanced]

/-- Balance depends only on the off-diagonal rates. -/
theorem isBalanced_congr (h : ∀ i j, i ≠ j → q i j = q' i j) :
    IsBalanced q π ↔ IsBalanced q' π := by
  rw [isBalanced_iff, isBalanced_iff]
  refine forall_congr' fun j ↦ ?_
  have hin : (∑' i, if i = j then 0 else π i * q i j) =
      ∑' i, if i = j then 0 else π i * q' i j := by
    refine tsum_congr fun i ↦ ?_
    split_ifs with hi
    exacts [rfl, by rw [h i j hi]]
  rw [hin, outRate_congr fun k hk ↦ h j k hk.symm]

/-- Balance is preserved by a constant multiple of the weights. -/
theorem IsBalanced.const_mul (hbal : IsBalanced q π) (c : ℝ≥0∞) :
    IsBalanced q fun i ↦ c * π i := by
  intro j
  simp_rw [mul_assoc, ← hbal j, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

/-- At a state `i` of weight `0`, balance forces every flow `π j * q j i` into `i` to vanish. -/
theorem IsBalanced.mul_eq_zero_of_eq_zero (hbal : IsBalanced q π) {i : S} (hi : π i = 0)
    (j : S) : π j * q j i = 0 := by
  obtain rfl | hji := eq_or_ne j i
  · rw [hi, zero_mul]
  · -- The flow into `i` is a sum of the flows `π j * q j i`, and it equals `π i * outRate q i = 0`.
    have hflow := tsum_eq_zero_iff.1 ((hbal i).trans (by rw [hi, zero_mul])) j
    simpa only [hji, ↓reduceIte] using hflow

/-- **Balance on a closed class.** If no rate of `q` leads into or out of the states satisfying
`p`, then weights balanced for `q` restrict to weights balanced for the rates between the states
satisfying `p`. -/
theorem IsBalanced.subtype (hbal : IsBalanced q π) {p : S → Prop}
    (hout : ∀ i j, p i → ¬p j → q i j = 0) (hin : ∀ i j, ¬p i → p j → q i j = 0) :
    IsBalanced (fun i j : Subtype p ↦ q i j) fun i ↦ π i := by
  intro j
  have hflowIn : (∑' i : Subtype p, if i = j then 0 else π i * q i j) =
      ∑' i, if i = j.val then 0 else π i * q i j := by
    have h := tsum_subtype_eq_of_support_subset (s := {i | p i})
      (f := fun i ↦ if i = j.val then 0 else π i * q i j) fun i hi ↦ by
        by_contra hpi
        exact hi (by simp [hin i j hpi j.property])
    exact (tsum_congr fun i ↦ by simp [Subtype.ext_iff]).trans h
  have hflowOut : outRate (fun i j : Subtype p ↦ q i j) j = outRate q j := by
    have h := tsum_subtype_eq_of_support_subset (s := {k | p k})
      (f := fun k ↦ if k = j.val then 0 else q j k) fun k hk ↦ by
        by_contra hpk
        exact hk (by simp [hout j k j.property hpk])
    rw [outRate_def, outRate_def]
    exact (tsum_congr fun k ↦ by simp [Subtype.ext_iff]).trans h
  rw [hflowIn, hflowOut, hbal j]

/-- **Kelly's reversal lemma.** If the rates `q'` have the out-rates of `q` and
`π j * q j k = π k * q' k j` for all `j ≠ k`, then `π` is balanced for both `q` and `q'`. No
positivity, finiteness or summability of the weights or the rates is needed. -/
theorem isBalanced_of_reversed (hout : ∀ j, outRate q' j = outRate q j)
    (hrev : ∀ j k, j ≠ k → π j * q j k = π k * q' k j) :
    IsBalanced q π ∧ IsBalanced q' π := by
  -- Balance for `q`; the hypotheses are symmetric in `q` and `q'`, which gives balance for `q'`.
  have key {r r' : S → S → ℝ≥0∞} (hout' : ∀ j, outRate r' j = outRate r j)
      (hrev' : ∀ j k, j ≠ k → π j * r j k = π k * r' k j) : IsBalanced r π := by
    intro j
    have : ∀ i, (if i = j then 0 else π i * r i j) = π j * if i = j then 0 else r' j i := by
      intro i
      split_ifs with hij
      · rw [mul_zero]
      · rw [hrev' i j hij]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ← hout', outRate_def]
  exact ⟨key hout hrev, key (fun j ↦ (hout j).symm) fun j k hjk ↦ (hrev k j hjk.symm).symm⟩

/-- Weights in **detailed balance**, `π j * q j k = π k * q k j` for `j ≠ k`, are balanced. -/
theorem isBalanced_of_detailedBalance (h : ∀ j k, j ≠ k → π j * q j k = π k * q k j) :
    IsBalanced q π :=
  (isBalanced_of_reversed (q' := q) (fun _ ↦ rfl) h).1

/-- The out-rate of the reversed rates at `j` is the flow into `j` divided by `π j`. -/
theorem outRate_reverseRate (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞) (j : S) :
    outRate (reverseRate q π) j = (∑' k, if k = j then 0 else π k * q k j) / π j := by
  rw [outRate_def]
  exact ENNReal.tsum_ite_eq_div j _ _ fun k _ ↦ reverseRate_apply q π j k

/-- Under balance, reversal cannot increase the out-rate, even at a state of weight
zero or infinity. -/
theorem IsBalanced.outRate_reverseRate_le (hbal : IsBalanced q π) (j : S) :
    outRate (reverseRate q π) j ≤ outRate q j := by
  rw [outRate_reverseRate, isBalanced_iff.mp hbal j]
  exact ENNReal.div_le_of_le_mul' le_rfl

/-- At a state of finite weight, balance gives the reversed flow identity even when
the weight is zero, since then every incoming flow vanishes. -/
theorem IsBalanced.mul_reverseRate (hbal : IsBalanced q π) {i : S} (hi : π i ≠ ⊤) (j : S) :
    π i * reverseRate q π i j = π j * q j i := by
  rw [reverseRate_apply]
  exact ENNReal.mul_div_cancel' (fun h ↦ hbal.mul_eq_zero_of_eq_zero h j) (fun h ↦ (hi h).elim)

/-- At a state `j` of weight neither `0` nor `⊤`, the reversed rates have the out-rate of `q` at
`j` if and only if `π` satisfies the balance equation of `q` at `j`. -/
theorem outRate_reverseRate_eq_outRate_iff {j : S} (h₀ : π j ≠ 0) (h : π j ≠ ⊤) :
    outRate (reverseRate q π) j = outRate q j ↔
      (∑' i, if i = j then 0 else π i * q i j) = π j * outRate q j := by
  rw [outRate_reverseRate, eq_comm, ENNReal.eq_div_iff h₀ h, eq_comm]

/-- **The converse of Kelly's lemma.** For weights that are neither `0` nor `⊤`, `π` is balanced
for `q` if and only if the reversed rates have the out-rates of `q`. -/
theorem isBalanced_iff_outRate_reverseRate_eq_outRate (h₀ : ∀ j, π j ≠ 0) (h : ∀ j, π j ≠ ⊤) :
    IsBalanced q π ↔ ∀ j, outRate (reverseRate q π) j = outRate q j :=
  isBalanced_iff.trans <| forall_congr' fun j ↦
    (outRate_reverseRate_eq_outRate_iff (h₀ j) (h j)).symm

/-- Finite weights balanced for `q` are balanced for the reversed rates. States of weight `0` are
allowed: balance forces the flow into them to vanish. -/
theorem isBalanced_reverseRate (h : ∀ j, π j ≠ ⊤) (hbal : IsBalanced q π) :
    IsBalanced (reverseRate q π) π := by
  intro j
  by_cases hj : π j = 0
  · rw [hj, zero_mul]
    refine tsum_eq_zero_iff.2 fun i ↦ ?_
    rw [reverseRate_apply, hj, zero_mul, ENNReal.zero_div, mul_zero, ite_self]
  · -- The reversed flow from `i` into `j` is the flow of `q` from `j` into `i`.
    have hterm (i : S) : (if i = j then 0 else π i * reverseRate q π i j) =
        π j * if i = j then 0 else q j i := by
      split_ifs with hij
      · rw [mul_zero]
      · exact hbal.mul_reverseRate (h i) j
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, outRate_reverseRate, hbal j,
      mul_comm (π j) (outRate q j), ENNReal.mul_div_cancel_right hj (h j), outRate_def]

end Rates

/-! ### Rates of a Q-matrix -/

section QMatrix

variable [Fintype S] [DecidableEq S]

/-- For a Metzler matrix `B`, the out-rate of the rates `ENNReal.ofReal (B i j)` at `i` is the
real sum `∑_{j ≠ i} B i j`. -/
theorem outRate_ofReal {B : Matrix S S ℝ} (hB : B.IsMetzler) (i : S) :
    outRate (fun i j ↦ ENNReal.ofReal (B i j)) i =
      ENNReal.ofReal (∑ j, if j = i then 0 else B i j) := by
  have hB' (j : S) : 0 ≤ if j = i then 0 else B i j := by
    split_ifs with hj
    exacts [le_rfl, hB.apply_nonneg (Ne.symm hj)]
  rw [outRate_def, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hB' j]
  simp_rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

/-- **Balance for a Q-matrix.** On a finite state space, for a Q-matrix `Q` and a nonnegative row
vector `p`, the weights `ENNReal.ofReal (p i)` are balanced for the rates
`ENNReal.ofReal (Q i j)` if and only if `p ᵥ* Q = 0`. -/
theorem isBalanced_ofReal_iff_vecMul_eq_zero {Q : Matrix S S ℝ} (hQ : Q.IsQMatrix)
    {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsBalanced (fun i j ↦ ENNReal.ofReal (Q i j)) (fun i ↦ ENNReal.ofReal (p i)) ↔
      p ᵥ* Q = 0 := by
  rw [isBalanced_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hin (i : S) : 0 ≤ if i = j then 0 else p i * Q i j := by
    split_ifs with hi
    exacts [le_rfl, mul_nonneg (hp i) (hQ.isMetzler.apply_nonneg hi)]
  -- The flow into `j` is `ENNReal.ofReal` of the real sum `∑_{i ≠ j} p i * Q i j`, and the flow
  -- out of `j` is `ENNReal.ofReal (p j * -Q j j)`, as the row `j` of `Q` sums to `0`.
  have hflowIn : (∑' i, if i = j then 0 else ENNReal.ofReal (p i) * ENNReal.ofReal (Q i j)) =
      ENNReal.ofReal (∑ i, if i = j then 0 else p i * Q i j) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hin i]
    simp_rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ENNReal.ofReal_mul (hp _)]
  have hflowOut : ENNReal.ofReal (p j) * outRate (fun i j ↦ ENNReal.ofReal (Q i j)) j =
      ENNReal.ofReal (p j * -Q j j) := by
    rw [outRate_ofReal hQ.isMetzler, Finset.sum_ite_eq_sum_erase,
      Finset.sum_erase_eq_sub (Finset.mem_univ j), hQ.sum_apply_eq_zero j, zero_sub,
      ENNReal.ofReal_mul (hp j)]
  rw [hflowIn, hflowOut, ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hin i)
    (mul_nonneg (hp j) (neg_nonneg.2 (hQ.apply_self_nonpos j)))]
  -- In `ℝ`, the flow in is `(p ᵥ* Q) j - p j * Q j j`, so balance at `j` is `(p ᵥ* Q) j = 0`.
  rw [Finset.sum_ite_eq_sum_erase, Finset.sum_erase_eq_sub (Finset.mem_univ j), mul_neg,
    sub_eq_neg_self, Pi.zero_apply, vecMul_apply_eq_sum]

end QMatrix

/-! ### Truncation and partial balance -/

section Truncate

variable {q : S → S → ℝ≥0∞} {π : S → ℝ≥0∞} {A : Set S}

/-- The **truncation** of the rates `q` to a set `A` of states: the rate `q i j` when both `i` and
`j` lie in `A`, and `0` otherwise. -/
noncomputable def truncate (q : S → S → ℝ≥0∞) (A : Set S) : S → S → ℝ≥0∞ :=
  fun i ↦ A.indicator (fun i ↦ A.indicator (q i)) i

@[simp]
theorem truncate_apply_of_mem {i j : S} (hi : i ∈ A) (hj : j ∈ A) :
    truncate q A i j = q i j := by
  rw [truncate, Set.indicator_of_mem hi, Set.indicator_of_mem hj]

@[simp]
theorem truncate_apply_of_left_notMem {i : S} (hi : i ∉ A) (j : S) : truncate q A i j = 0 := by
  rw [truncate, Set.indicator_of_notMem hi, Pi.zero_apply]

@[simp]
theorem truncate_apply_of_right_notMem (i : S) {j : S} (hj : j ∉ A) : truncate q A i j = 0 := by
  by_cases hi : i ∈ A
  · rw [truncate, Set.indicator_of_mem hi, Set.indicator_of_notMem hj]
  · exact truncate_apply_of_left_notMem hi j

/-- The truncated rates out of a state `i ∈ A` are the rates of `q` into `A`. -/
theorem truncate_apply_eq_indicator {i : S} (hi : i ∈ A) : truncate q A i = A.indicator (q i) := by
  rw [truncate, Set.indicator_of_mem hi]

/-- For `j ∈ A`, the flow of the truncated rates from the restricted weights into `j` is the flow
of `q` from the states of `A`. -/
private theorem indicator_mul_truncate {j : S} (hj : j ∈ A) (i : S) :
    A.indicator π i * truncate q A i j = A.indicator (fun i ↦ π i * q i j) i := by
  by_cases hi : i ∈ A
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, truncate_apply_of_mem hi hj]
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, zero_mul]

variable [DecidableEq S]

/-- **Truncation and partial balance.** Let `π` be balanced for `q`, and let the outflow
`π j * outRate q j` be finite at every `j ∈ A`. Then the restriction of `π` to `A` is balanced
for the rates truncated to `A` if and only if, at every `j ∈ A`, the flow from `j` out of `A`
equals the flow from outside `A` into `j` (the partial balance equations). -/
theorem isBalanced_truncate_iff (hbal : IsBalanced q π)
    (hfin : ∀ j ∈ A, π j * outRate q j ≠ ⊤) :
    IsBalanced (truncate q A) (A.indicator π) ↔
      ∀ j ∈ A, π j * ∑' k, Aᶜ.indicator (q j) k = ∑' k, Aᶜ.indicator (fun k ↦ π k * q k j) k := by
  rw [isBalanced_iff]
  refine forall_congr' fun j ↦ ?_
  by_cases hj : j ∈ A
  · rw [imp_iff_right hj]
    -- The balance equation of `q` at `j` reads `a + b = c + d`: `a` and `c` are the flows into
    -- and out of `j` inside `A`, `b` and `d` the flows across the boundary of `A`. Truncated
    -- balance is `a = c` and partial balance is `d = b`; all four terms are finite.
    have hsplit := hbal j
    rw [outRate_def, tsum_ite_eq_add_tsum_indicator_compl hj (fun i ↦ π i * q i j),
      tsum_ite_eq_add_tsum_indicator_compl hj (q j), mul_add] at hsplit
    have hcd := hfin j hj
    rw [outRate_def, tsum_ite_eq_add_tsum_indicator_compl hj (q j), mul_add] at hcd
    simp_rw [indicator_mul_truncate hj]
    rw [Set.indicator_of_mem hj, outRate_def, truncate_apply_eq_indicator hj]
    constructor
    · intro h
      rw [h] at hsplit
      exact ((ENNReal.add_right_inj (ENNReal.add_ne_top.1 hcd).1).1 hsplit).symm
    · intro h
      rw [← h] at hsplit
      exact (ENNReal.add_left_inj (ENNReal.add_ne_top.1 hcd).2).1 hsplit
  · refine iff_of_true ?_ fun h ↦ absurd h hj
    rw [Set.indicator_of_notMem hj, zero_mul]
    exact tsum_eq_zero_iff.2 fun i ↦ by
      rw [truncate_apply_of_right_notMem i hj, mul_zero, ite_self]

omit [DecidableEq S] in
/-- Weights in detailed balance satisfy the partial balance equations across the boundary of any
set `A` of states, term by term. They hold at every state `j`, not only at `j ∈ A`: the term
`k = j` is the same on both sides. -/
theorem partialBalance_of_detailedBalance (h : ∀ j k, j ≠ k → π j * q j k = π k * q k j)
    (A : Set S) (j : S) :
    π j * ∑' k, Aᶜ.indicator (q j) k = ∑' k, Aᶜ.indicator (fun k ↦ π k * q k j) k := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ Aᶜ
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    obtain rfl | hjk := eq_or_ne j k
    · rfl
    · rw [h j k hjk]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, mul_zero]

/-- The restriction of weights in detailed balance to a set `A` is balanced for the rates
truncated to `A`. Unlike `isBalanced_truncate_iff`, no finiteness is needed. -/
theorem isBalanced_truncate_of_detailedBalance
    (h : ∀ j k, j ≠ k → π j * q j k = π k * q k j) :
    IsBalanced (truncate q A) (A.indicator π) := by
  refine isBalanced_of_detailedBalance fun j k hjk ↦ ?_
  by_cases hj : j ∈ A
  · by_cases hk : k ∈ A
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hk, truncate_apply_of_mem hj hk,
        truncate_apply_of_mem hk hj, h j k hjk]
    · rw [truncate_apply_of_right_notMem j hk, Set.indicator_of_notMem hk, mul_zero, zero_mul]
  · rw [Set.indicator_of_notMem hj, zero_mul, truncate_apply_of_right_notMem k hj, mul_zero]

end Truncate

end TauCeti.Probability
