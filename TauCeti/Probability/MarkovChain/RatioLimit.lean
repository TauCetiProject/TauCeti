/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
import TauCeti.Probability.MarkovChain.Returns
import TauCeti.Probability.Process.Excursion.Limit
import TauCeti.Probability.Process.Occupation

/-!
# The ratio limit theorem for Markov chains

Let `κ` be a Markov kernel on a countable state space, `x` a recurrent state, and write
`N_n(w) = visitCount w x n` for the number of visits of a path `w` to `x` at the times `k < n`.
Cutting the path at its visits to `x`, the partial sums `∑_{k < n} h (w k)` of an observable are,
up to the sum before the first visit and a part of one return cycle, the sums of `h` over the
first `N_n` return cycles. These cycle sums are independent copies of the cycle sum of `h` under
the chain started at `x`, so by the strong law their averages converge to the integral of `h`
against the cycle occupation measure `λ_x = κ.cycleOccupation x`. This gives, for every
`λ_x`-integrable `h` with values in a Banach space, from every initial measure, almost surely on
the paths that enter `x`,

```text
(1 / N_n) ∑_{k < n} h (X_k)  →  ∫ h ∂λ_x.
```

The exceptional null set depends on `h`. On an irreducible chain every invariant measure `μ`,
finite or not, is a multiple of `λ_x`, and dividing two such limits gives the **ratio limit
theorem**: for `μ`-integrable `f` and `g` with `∫ g ∂μ ≠ 0`, from every initial measure, almost
surely

```text
(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k))  →  (∫ f ∂μ) / (∫ g ∂μ).
```

No aperiodicity is assumed, and `μ` may be infinite, so the theorem covers null recurrent chains.
For an invariant probability and `g = 1` it is the strong law of large numbers for the chain.

The pathwise steps live below the Markov-chain layer: the splitting of a path at its visits is
`TauCeti.sum_range_visitTime_eq_add_sum_excursion`, the passage from cycle averages to partial
sums is `TauCeti.Probability.tendsto_inv_visitCount_smul_sum_of_tendsto`, and the deletion of the
path before its first entrance is `TauCeti.Probability.tendsto_inv_visitCount_smul_sum_of_shift`.
The passage from the chain started at `x` to an arbitrary initial measure is the first-entrance
reduction `MeasureTheory.Measure.ae_shift_iterate_hittingAfter_of_ae_dirac`, shared with the
occupation-frequency transfer `MeasureTheory.Measure.ae_tendsto_visitCount_div_of_ae_tendsto_dirac`.

## Main statements

* `ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_visitCount_smul_sum`: from every initial
  measure, almost surely on entering `x`, `(1 / N_n) ∑_{k < n} h (X_k) → ∫ h ∂λ_x`.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_sum_div_sum`: the ratio limit theorem.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercises 5.6.5 and 5.6.7.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.10.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

open scoped ENNReal Topology

namespace ProbabilityTheory.Kernel

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The chain started at a recurrent state `x` visits `x` infinitely often and has
`(1 / N_n) ∑_{k < n} h (X_k) → ∫ h ∂λ_x`. -/
private theorem IsRecurrent.ae_tendsto_inv_visitCount_smul_sum_dirac [Countable α]
    (hx : κ.IsRecurrent x) {h : α → E} (hh : Integrable h (κ.cycleOccupation x)) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ, {n | w n = x}.Infinite ∧
      Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop
        (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  filter_upwards [(κ.ae_infinite_setOf_eq_markovChainLaw_dirac_iff x).mpr (isRecurrent_iff.mp hx),
    hx.ae_tendsto_inv_smul_sum_excursion hh, hx.ae_tendsto_inv_smul_sum_excursion hh.norm]
    with w hw hL hL'
  exact ⟨hw, tendsto_inv_visitCount_smul_sum_of_tendsto hw hL hL'⟩

/-- **The ratio limit theorem against the number of visits.** Let `x` be a recurrent state of a
chain on a countable state space, and let `h`, with values in a Banach space, be integrable for
the cycle occupation measure `λ_x` at `x`. From every initial measure, almost every path that
enters `x` has `(1 / N_n) ∑_{k < n} h (X_k) → ∫ h ∂λ_x`, where `N_n` is the number of visits to
`x` at the times `k < n`. -/
theorem IsRecurrent.ae_tendsto_inv_visitCount_smul_sum [Countable α] (hx : κ.IsRecurrent x)
    {h : α → E} (hh : Integrable h (κ.cycleOccupation x)) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤ →
      Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop
        (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  -- After its first entrance to `x`, the path is a chain started at `x`.
  filter_upwards [Measure.ae_shift_iterate_hittingAfter_of_ae_dirac ν κ
    (measurableSet_singleton x) (hx.ae_tendsto_inv_visitCount_smul_sum_dirac hh)] with w hw hhit
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hhit
  obtain ⟨hinf, hlim⟩ := hw m hm.symm
  -- No visit to `x` happens before the first entrance.
  have h0 : visitCount w x m = 0 :=
    (successiveVisit_eq_coe_iff (X := fun n (v : ℕ → α) => v n)).mp
      (by rw [successiveVisit_zero]; exact hm.symm) |>.2
  exact tendsto_inv_visitCount_smul_sum_of_shift h0 hinf hlim

/-- **The ratio limit theorem.** Let `κ` be an irreducible kernel, recurrent at a state `x`, and
let `μ` be an invariant measure, finite or not. For `μ`-integrable real functions `f` and `g` with
`∫ g ∂μ ≠ 0`, from every initial measure, almost surely
`(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k)) → (∫ f ∂μ) / (∫ g ∂μ)`. -/
theorem Invariant.ae_tendsto_sum_div_sum [IsIrreducible Measure.count κ] {μ : Measure α}
    (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x) {f g : α → ℝ} (hf : Integrable f μ)
    (hg0 : ∫ y, g y ∂μ ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n => (∑ k ∈ range n, f (w k)) / ∑ k ∈ range n, g (w k)) atTop
        (𝓝 ((∫ y, f y ∂μ) / ∫ y, g y ∂μ)) := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hg := Integrable.of_integral_ne_zero hg0
  have hμx₀ := hμ.apply_singleton_ne_zero_of_integral_ne_zero hg0 x
  have hμx := hμ.apply_singleton_ne_top_of_integral_ne_zero hg hg0 x
  -- Integrals against `μ` are `μ {x}` times integrals against the cycle occupation measure.
  have hint (u : α → ℝ) : ∫ y, u y ∂μ = μ.real {x} * ∫ y, u y ∂κ.cycleOccupation x := by
    conv_lhs => rw [hμ.eq_smul_cycleOccupation hx hμx]
    rw [integral_smul_measure, smul_eq_mul, measureReal_def]
  have hc : μ.real {x} ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hμx₀, hμx⟩
  have hg0' : ∫ y, g y ∂κ.cycleOccupation x ≠ 0 := by
    rw [hint g] at hg0
    exact right_ne_zero_of_mul hg0
  rw [hint f, hint g, mul_div_mul_left _ _ hc]
  filter_upwards [hx.ae_tendsto_inv_visitCount_smul_sum
      (hμ.integrable_cycleOccupation hx hμx₀ hμx hf) ν,
    hx.ae_tendsto_inv_visitCount_smul_sum (hμ.integrable_cycleOccupation hx hμx₀ hμx hg) ν,
    hx.ae_forall_infinite_setOf_eq ν] with w hfw hgw hinf
  have hhit : Function.hittingAfter w {x} 0 ≠ ⊤ := by
    obtain ⟨n, hn⟩ := (hinf x).nonempty
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (Function.hittingAfter_le_of_mem (Nat.zero_le n) hn)
  -- Dividing both sums by the number of visits to `x`, eventually nonzero, changes nothing.
  refine ((hfw hhit).div (hgw hhit) hg0').congr' ?_
  filter_upwards [(tendsto_visitCount_atTop_of_infinite (hinf x)).eventually_ne_atTop 0] with n hn
  rw [Pi.div_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.2 hn))]

end ProbabilityTheory.Kernel
