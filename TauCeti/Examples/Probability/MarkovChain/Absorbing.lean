/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Absorbing

/-!
# Examples: visits of the absorbing two-state chain

Worked values of the visit law of `TauCeti.Probability.absorbingChain p`, started at `false`,
where `ρ = p` is the return probability, `V` the number of positive-time visits to `false` and
`G = ∑ n, p ^ n` the Green function at `false`.

* With `p = 1/2`: `ρ = 1/2`, `ℙ(V ≥ k) = 2⁻ᵏ`, `𝔼 V = 1` and `G = 2`. The mean number of visits
  counting time zero is `2`, the value of `G` and not of `𝔼 V`.
* With `p = 0` the chain is absorbed at once: `false` is transient with `ρ = 0`, `V = 0` almost
  surely, and the mean return time is infinite, so the extended mean records nonreturn.
* On a state space with one point, every Markov kernel is positive recurrent with mean return
  time one.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.5.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.AbsorbingChain

/-! ### The chain with `p = 1/2` -/

section Half

variable {p : unitInterval} (hp : (p : ℝ) = 1 / 2)

include hp in
/-- The value `1/2` of the staying probability, in `ℝ≥0∞`. -/
theorem coe_toNNReal_eq_inv_two : (unitInterval.toNNReal p : ℝ≥0∞) = 2⁻¹ := by
  have h : unitInterval.toNNReal p = 2⁻¹ := NNReal.eq (by simp [hp])
  simp [h]

include hp

-- The return probability to `false` is `1/2`, so `false` is transient.
example : markovChainLaw (Measure.dirac false) (absorbingChain p)
    {ω | hittingAfter (fun n ω => ω n) {false} 1 ω ≠ ⊤} = 2⁻¹ ∧
    (absorbingChain p).IsTransient false := by
  refine ⟨by rw [absorbingChain_return_probability, coe_toNNReal_eq_inv_two hp],
    (absorbingChain_isTransient_false_iff p).mpr fun h => ?_⟩
  norm_num [h] at hp

-- At least `k` positive-time visits to `false` have probability `2⁻ᵏ`.
example (k : ℕ) : markovChainLaw (Measure.dirac false) (absorbingChain p)
    {x | (k : ℕ∞) ≤ {n | x (n + 1) = false}.encard} = 2⁻¹ ^ k := by
  rw [absorbingChain_measure_setOf_le_encard_setOf_succ_eq_false, coe_toNNReal_eq_inv_two hp]

-- The mean number of positive-time visits to `false` is `1`.
example : ∫⁻ x, ({n | x (n + 1) = false}.encard : ℝ≥0∞)
    ∂markovChainLaw (Measure.dirac false) (absorbingChain p) = 1 := by
  rw [absorbingChain_lintegral_encard_setOf_succ_eq_false, coe_toNNReal_eq_inv_two hp,
    ENNReal.one_sub_inv_two, ENNReal.div_self (by simp) (by simp)]

-- The Green function at `false` is `2`.
example : ∑' n : ℕ, (absorbingChain p ^ n) false {false} = 2 := by
  rw [absorbingChain_tsum_pow_apply_false_false, coe_toNNReal_eq_inv_two hp,
    ENNReal.one_sub_inv_two, inv_inv]

-- Counting time zero as a visit gives mean `2`, the Green function, instead of `1`.
example : ∫⁻ x, ({n | x n = false}.encard : ℝ≥0∞)
    ∂markovChainLaw (Measure.dirac false) (absorbingChain p) = 2 := by
  rw [absorbingChain_lintegral_encard_setOf_eq_false, coe_toNNReal_eq_inv_two hp,
    ENNReal.one_sub_inv_two, inv_inv]

end Half

/-! ### The chain with `p = 0` -/

-- The state `false` is transient with return probability `0`.
example : (absorbingChain 0).IsTransient false ∧
    markovChainLaw (Measure.dirac false) (absorbingChain 0)
      {ω | hittingAfter (fun n ω => ω n) {false} 1 ω ≠ ⊤} = 0 := by
  refine ⟨(absorbingChain_isTransient_false_iff 0).mpr zero_ne_one, ?_⟩
  simp [absorbingChain_return_probability]

-- Almost surely there is no positive-time visit to `false`.
example : ∀ᵐ x ∂markovChainLaw (Measure.dirac false) (absorbingChain 0),
    {n | x (n + 1) = false}.encard = 0 := by
  have h := absorbingChain_measure_setOf_le_encard_setOf_succ_eq_false 0 1
  rw [unitInterval.toNNReal_zero, ENNReal.coe_zero, pow_one] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  simpa [Set.not_nonempty_iff_eq_empty] using hx

-- The mean return time to `false` is infinite.
example : (absorbingChain 0).meanReturnTime false = ∞ := by
  simp

/-! ### The chain with one state -/

-- Every Markov kernel on a one-point space is positive recurrent with mean return time one.
example (κ : Kernel Unit Unit) [IsMarkovKernel κ] :
    κ.IsPositiveRecurrent () ∧ κ.meanReturnTime () = 1 := by
  -- The singleton of the only state is the whole space, which has mass one.
  have hu : ({()} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  have h : κ.meanReturnTime () = 1 :=
    Kernel.meanReturnTime_eq_one_of_apply_singleton_self (by rw [hu, measure_univ])
  exact ⟨(Kernel.isPositiveRecurrent_iff κ ()).mpr (by simp [h]), h⟩

end TauCeti.Examples.AbsorbingChain
