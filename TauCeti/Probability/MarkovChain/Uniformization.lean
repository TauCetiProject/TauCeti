/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Balance
public import TauCeti.Probability.MarkovChain.ChainPath
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Kernel.Composition.Swap
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Time reversal of a uniformized Markov chain

On a countable state space with measurable singletons, `uniformize q r` turns jump rates into
a discrete transition kernel by allowing the chain to stay put at each step. It is Markov
when `r` bounds all out-rates (`isMarkovKernel_uniformize`).

For balanced weights, the incoming jump mass at each state equals its weight times its
out-rate divided by `r` (`IsBalanced.tsum_ite_mul_uniformize`). Thus for invariance it
suffices that the point masses are balanced and `r` bounds the out-rates at states of
nonzero mass (`IsBalanced.invariant_uniformize`). Under the same bound, if `r` and the
point masses are finite, invariance is equivalent to balance
(`invariant_uniformize_iff_isBalanced`).

When `r` bounds all out-rates and the initial measure is σ-finite with balanced point masses,
`chainPath_map_reverseIndex_uniformize` identifies the stationary path law read backwards at
any finite horizon with the path law obtained by uniformizing the reversed rates at the same
bound. The one-step flow identity `IsBalanced.mul_uniformize_reverseRate` also covers states
of mass zero. It identifies the joint law of consecutive states needed for the general
reversal theorem `chainPath_map_reverseIndex`.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Theorem 1.12, p. 28.
  Here the reversal is stated for the uniformized chain.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  [DecidableEq S]

/-- The uniformization of `q` at rate `r`. Each off-diagonal rate is divided by `r` and
the remaining mass, truncated at zero, is placed at the starting state. The diagonal of
`q` is ignored. -/
noncomputable def uniformize (q : S → S → ℝ≥0∞) (r : ℝ≥0∞) : Kernel S S :=
  Kernel.ofFunOfCountable fun i ↦
    Measure.sum fun j ↦ (if j = i then 1 - outRate q i / r else q i j / r) • Measure.dirac j

/-- The row of the uniformized kernel at `i` as a sum of point masses. -/
theorem uniformize_apply (q : S → S → ℝ≥0∞) (r : ℝ≥0∞) (i : S) :
    uniformize q r i =
      Measure.sum fun j ↦ (if j = i then 1 - outRate q i / r else q i j / r) • Measure.dirac j := by
  rw [uniformize, Kernel.ofFunOfCountable, Kernel.coe_mk]

/-- The mass assigned to `j` in the row at `i`, including the holding term. -/
theorem uniformize_apply_singleton (q : S → S → ℝ≥0∞) (r : ℝ≥0∞) (i j : S) :
    uniformize q r i {j} = if j = i then 1 - outRate q i / r else q i j / r := by
  rw [uniformize_apply, Measure.sum_smul_dirac_singleton]

/-- The mass of staying at the starting state. -/
@[simp]
theorem uniformize_apply_singleton_self (q : S → S → ℝ≥0∞) (r : ℝ≥0∞) (i : S) :
    uniformize q r i {i} = 1 - outRate q i / r := by
  rw [uniformize_apply_singleton, ite_eq_left rfl]

/-- The mass of a jump to a different state. -/
@[simp]
theorem uniformize_apply_singleton_of_ne (q : S → S → ℝ≥0∞) (r : ℝ≥0∞) {i j : S} (h : j ≠ i) :
    uniformize q r i {j} = q i j / r := by
  rw [uniformize_apply_singleton, ite_eq_right h]

variable {q : S → S → ℝ≥0∞} {r : ℝ≥0∞}

/-- At a state whose out-rate is bounded by the clock rate, the holding mass and the
total jump mass sum to one. -/
theorem uniformize_apply_singleton_self_add_outRate_div_eq_one {i : S} (hi : outRate q i ≤ r) :
    uniformize q r i {i} + outRate q i / r = 1 := by
  rw [uniformize_apply_singleton_self]
  exact tsub_add_cancel_of_le (ENNReal.div_le_of_le_mul (by simpa using hi))

/-- Uniformization at an upper bound on the out-rates gives a Markov kernel.
At bound zero every state has holding probability one. -/
theorem isMarkovKernel_uniformize (hq : ∀ i, outRate q i ≤ r) :
    IsMarkovKernel (uniformize q r) := by
  constructor
  intro i
  rw [isProbabilityMeasure_iff, ← Measure.tsum_apply_singleton,
    Summable.tsum_eq_add_tsum_ite' i CompleteLattice.summable,
    ENNReal.tsum_ite_eq_div i (q i) r (fun _ h ↦ uniformize_apply_singleton_of_ne q r h),
    ← outRate_def, uniformize_apply_singleton_self_add_outRate_div_eq_one (hq i)]

/-- The total mass of jumps into `i` under uniformization is the incoming flow divided
by the clock rate. The holding mass at `i` is excluded. -/
theorem tsum_ite_mul_uniformize (q : S → S → ℝ≥0∞) (w : S → ℝ≥0∞)
    (r : ℝ≥0∞) (i : S) :
    (∑' j, if j = i then 0 else w j * uniformize q r j {i}) =
      (∑' j, if j = i then 0 else w j * q j i) / r := by
  exact ENNReal.tsum_ite_eq_div i _ _ fun j h ↦ by
    rw [uniformize_apply_singleton_of_ne _ _ h.symm, mul_div_assoc]

/-- For balanced weights, the total mass of jumps into `i` equals `w i * (outRate q i / r)`
for every clock rate `r`. -/
theorem IsBalanced.tsum_ite_mul_uniformize {w : S → ℝ≥0∞} (hb : IsBalanced q w)
    (r : ℝ≥0∞) (i : S) :
    (∑' j, if j = i then 0 else w j * uniformize q r j {i}) = w i * (outRate q i / r) := by
  rw [TauCeti.Probability.tsum_ite_mul_uniformize, isBalanced_iff.mp hb i, mul_div_assoc]

/-- A measure with balanced point masses is invariant if the clock rate bounds the
out-rates at states of nonzero mass. The measure may have infinite point masses. -/
theorem IsBalanced.invariant_uniformize {π : Measure S} (hb : IsBalanced q (fun i ↦ π {i}))
    (hq : ∀ i, π {i} ≠ 0 → outRate q i ≤ r) : (uniformize q r).Invariant π := by
  apply Kernel.invariant_iff_singleton.mpr
  intro i
  rw [Summable.tsum_eq_add_tsum_ite' i CompleteLattice.summable,
    hb.tsum_ite_mul_uniformize, ← mul_add]
  by_cases hi : π {i} = 0
  · rw [hi, zero_mul]
  · rw [uniformize_apply_singleton_self_add_outRate_div_eq_one (hq i hi), mul_one]

/-- If the finite clock rate bounds the out-rates at states of nonzero mass, a measure
with finite point masses is invariant if and only if its point masses are balanced. -/
theorem invariant_uniformize_iff_isBalanced (hr : r ≠ ⊤) {π : Measure S}
    (hq : ∀ i, π {i} ≠ 0 → outRate q i ≤ r) (hπ : ∀ i, π {i} ≠ ⊤) :
    (uniformize q r).Invariant π ↔ IsBalanced q (fun i ↦ π {i}) := by
  refine ⟨fun h ↦ isBalanced_iff.mpr fun i ↦ ?_, fun hb ↦ hb.invariant_uniformize hq⟩
  have hi := Kernel.invariant_iff_singleton.mp h i
  rw [Summable.tsum_eq_add_tsum_ite' i CompleteLattice.summable, tsum_ite_mul_uniformize] at hi
  by_cases hi₀ : π {i} = 0
  · simpa [hi₀, hr] using hi
  specialize hq i hi₀
  have hhold := (ENNReal.add_ne_top.mp (ne_of_eq_of_ne hi (hπ i))).1
  have hdiv : (∑' j, if j = i then 0 else π {j} * q j i) / r = π {i} * outRate q i / r := by
    apply (ENNReal.add_right_inj hhold).mp
    rw [hi, mul_div_assoc, ← mul_add, uniformize_apply_singleton_self_add_outRate_div_eq_one hq,
      mul_one]
  obtain rfl | hr₀ := eq_or_ne r 0
  · rw [nonpos_iff_eq_zero.mp hq, mul_zero] at hdiv ⊢
    simpa using hdiv
  simpa only [ENNReal.div_mul_cancel hr₀ hr] using congrArg (· * r) hdiv

/-- Under balance, the flow from `i` to `j` after uniformizing the reversed rates is
the original uniformized flow from `j` to `i`. Only the mass at `i` needs to be finite. -/
theorem IsBalanced.mul_uniformize_reverseRate {w : S → ℝ≥0∞} (hb : IsBalanced q w)
    (r : ℝ≥0∞) {i : S} (hi : w i ≠ ⊤) (j : S) :
    w i * uniformize (reverseRate q w) r i {j} = w j * uniformize q r j {i} := by
  obtain rfl | hij := eq_or_ne i j
  · by_cases h : w i = 0
    · simp [h]
    · simp [(outRate_reverseRate_eq_outRate_iff h hi).2 (isBalanced_iff.mp hb i)]
  simp only [uniformize_apply_singleton_of_ne _ _ hij,
    uniformize_apply_singleton_of_ne _ _ hij.symm, ← mul_div_assoc, hb.mul_reverseRate hi]

/-- **Reversal of the uniformized chain.** If `r` bounds every out-rate and the point
masses of a σ-finite measure `π` are balanced for `q`, the path from `π` through time `T`
read backwards has the law of the chain from `π` with the reversed rates uniformized at `r`. -/
theorem chainPath_map_reverseIndex_uniformize (q : S → S → ℝ≥0∞) {r : ℝ≥0∞}
    (hq : ∀ i, outRate q i ≤ r) (π : Measure S) [SigmaFinite π]
    (hb : IsBalanced q (fun i ↦ π {i})) (T : ℕ) :
    (chainPath π (fun _ ↦ uniformize q r) T).map (reverseIndex T) =
      chainPath π (fun _ ↦ uniformize (reverseRate q (fun i ↦ π {i})) r) T := by
  let R := uniformize (reverseRate q (fun i ↦ π {i})) r
  have hK := isMarkovKernel_uniformize hq
  have hR : IsMarkovKernel R := isMarkovKernel_uniformize fun i ↦
    (hb.outRate_reverseRate_le i).trans (hq i)
  have hinv := hb.invariant_uniformize fun i _ ↦ hq i
  rw [chainPath_map_reverseIndex π _ (fun _ ↦ R) fun _ _ ↦ ?_, hinv.chainMarginal_eq]
  simp only [hinv.chainMarginal_eq]
  apply Measure.ext_of_singleton
  rintro ⟨i, j⟩
  rw [← Measure.swapCompProd_def, ← Set.singleton_prod_singleton,
    Measure.swapCompProd_prod _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
  simpa only [lintegral_singleton, R, mul_comm] using (hb.mul_uniformize_reverseRate r
    (i := i) measure_singleton_lt_top.ne j).symm

end TauCeti.Probability
