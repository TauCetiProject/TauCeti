/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
public import TauCeti.Probability.Process.Occupation
import TauCeti.Data.List.Intervals
import TauCeti.Probability.MarkovChain.Returns
import TauCeti.Probability.MarkovChain.Visits

/-!
# The ratio limit theorem for Markov chains

Let `κ` be a Markov kernel on a countable state space, `x` a recurrent state, and write
`N_n(w) = visitCount w x n` for the number of visits of a path `w` to `x` at the times `k < n`.
Cutting the path at its visits to `x`, the partial sums `∑_{k < n} h (w k)` of an observable are,
up to the sum before the first visit and a part of one return cycle, the sums of `h` over the
first `N_n` return cycles. These cycle sums are independent copies of the cycle sum of `h` under
the chain started at `x`, so by the strong law their averages converge to the integral of `h`
against the cycle occupation measure `λ_x = κ.cycleOccupation x`. This gives, from every initial
measure, almost surely on the paths that enter `x`,

```text
(1 / N_n) ∑_{k < n} h (X_k)  →  ∫ h ∂λ_x,
```

for every `λ_x`-integrable `h` with values in a Banach space. On an irreducible chain every
invariant measure `μ`, finite or not, is a multiple of `λ_x`, and dividing two such limits gives
the **ratio limit theorem**: for `μ`-integrable `f` and `g` with `∫ g ∂μ ≠ 0`, from every initial
measure, almost surely

```text
(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k))  →  (∫ f ∂μ) / (∫ g ∂μ).
```

No aperiodicity is assumed, and `μ` may be infinite, so the theorem covers null recurrent chains.
For an invariant probability and `g = 1` it is the strong law of large numbers for the chain.

## Main statements

* `TauCeti.Probability.sum_range_visitTime_eq_add_sum_excursion`: the sum of an observable up to
  a visit to `x` splits into the sum before the first visit and the sums over the return cycles.
* `TauCeti.Probability.tendsto_inv_visitCount_smul_sum_of_tendsto`: along one path, convergent
  averages of the cycle sums of `h` and of `‖h‖` give the convergence of
  `(1 / N_n) ∑_{k < n} h (w k)`.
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

namespace TauCeti.Probability

variable {α E : Type*} {x : α} {w : ℕ → α}

/-- **Splitting a path at its visits.** On a path visiting `x` infinitely often, the sum of `h`
over the times before the visit to `x` indexed by `j` (the first visit has index `0`) is the sum
before the first visit plus the sums of `h` over the first `j` return cycles, each made of a visit
to `x` and the excursion following it. -/
theorem sum_range_visitTime_eq_add_sum_excursion {M : Type*} [AddCommMonoid M]
    (hw : {n | w n = x}.Infinite) (h : α → M) (j : ℕ) :
    ∑ k ∈ range (visitTime w x j), h (w k) =
      ∑ k ∈ range (visitTime w x 0), h (w k) +
        ∑ i ∈ range j, (h x + ((excursion w x i).map h).sum) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt := visitTime_strictMono_of_infinite hw (Nat.lt_succ_self j)
    rw [sum_range_succ, ← add_assoc, ← ih, ← sum_range_add_sum_Ico _ hlt.le,
      sum_eq_sum_Ico_succ_bot hlt, apply_visitTime_of_infinite hw, excursion_def, List.map_map,
      List.sum_map_Ico, Function.comp_def]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the averages `j⁻¹ T j` converge, the increments of `T` are negligible against the index. -/
private theorem tendsto_inv_mul_sub_pred {T : ℕ → ℝ} {L : ℝ}
    (hT : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * T j) atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * (T j - T (j - 1))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := (tendsto_add_atTop_iff_nat 1).2 hT
  have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul hT
  rw [one_mul] at h2
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **The ratio limit along one path.** Let a path visit `x` infinitely often, and let the
averages of the sums of `h` and of `‖h‖` over its successive return cycles converge, to `L` and to
some real number. Then the sum of `h` over the times before `n`, divided by the number of visits
to `x` before `n`, tends to `L`. The path need not start at `x`. -/
theorem tendsto_inv_visitCount_smul_sum_of_tendsto (hw : {n | w n = x}.Infinite) {h : α → E}
    {L : E} {L' : ℝ}
    (hL : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ i ∈ range j, (h x + ((excursion w x i).map h).sum))
      atTop (𝓝 L))
    (hL' : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ •
      ∑ i ∈ range j, (‖h x‖ + ((excursion w x i).map fun y => ‖h y‖).sum)) atTop (𝓝 L')) :
    Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop (𝓝 L) := by
  set N := visitCount w x
  have hN : Tendsto N atTop atTop := tendsto_visitCount_atTop_of_infinite hw
  have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- The sums up to the successive visits, divided by the index, converge: the sum before the
  -- first visit is a constant and disappears in the limit.
  have hA := (hinv.smul_const (∑ k ∈ range (visitTime w x 0), h (w k))).add hL
  have hT := (hinv.smul_const (∑ k ∈ range (visitTime w x 0), ‖h (w k)‖)).add hL'
  rw [zero_smul, zero_add] at hA hT
  replace hA : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ • ∑ k ∈ range (visitTime w x j), h (w k)) atTop
      (𝓝 L) := hA.congr fun j => by rw [sum_range_visitTime_eq_add_sum_excursion hw h j, smul_add]
  replace hT : Tendsto (fun j : ℕ => (j : ℝ)⁻¹ * ∑ k ∈ range (visitTime w x j), ‖h (w k)‖) atTop
      (𝓝 L') := hT.congr fun j => by
    rw [sum_range_visitTime_eq_add_sum_excursion hw (fun y => ‖h y‖) j, mul_add, smul_eq_mul,
      smul_eq_mul]
  -- Between the visits indexed `N n - 1` and `N n`, the partial sum at time `n` differs from the
  -- sum up to the visit indexed `N n` by at most the sum of `‖h‖` over that cycle.
  have hle : ∀ᶠ n in atTop, ‖∑ k ∈ range (visitTime w x (N n)), h (w k) - ∑ k ∈ range n, h (w k)‖
      ≤ ∑ k ∈ range (visitTime w x (N n)), ‖h (w k)‖ -
        ∑ k ∈ range (visitTime w x (N n - 1)), ‖h (w k)‖ := by
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have h1 : visitTime w x (N n - 1) < n :=
      visitTime_lt_of_lt_visitCount (show N n - 1 < N n by omega)
    have h2 : n ≤ visitTime w x (N n) := by
      classical
      simpa only [N, visitTime_def, visitCount_eq_count] using Nat.le_nth_count hw n
    rw [← sum_range_add_sum_Ico _ h2, add_sub_cancel_left,
      ← sum_range_add_sum_Ico _ (h1.le.trans h2), add_sub_cancel_left]
    exact (norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h1.le) fun _ _ _ => norm_nonneg _)
  have herr : Tendsto (fun n => (N n : ℝ)⁻¹ • (∑ k ∈ range (visitTime w x (N n)), h (w k) -
      ∑ k ∈ range n, h (w k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_inv_mul_sub_pred hT).comp hN)
    filter_upwards [hle] with n hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  simpa only [Function.comp_apply, smul_sub, sub_sub_cancel, sub_zero] using (hA.comp hN).sub herr

/-- A convergence of the normalized partial sums along the path after its first entrance to `x`
holds along the whole path. -/
private theorem tendsto_inv_visitCount_smul_sum_of_shift {m : ℕ}
    (hm : Function.hittingAfter w {x} 0 = m) {h : α → E} {L : E}
    (hw : {n | (shift α)^[m] w n = x}.Infinite)
    (hL : Tendsto (fun n => (visitCount ((shift α)^[m] w) x n : ℝ)⁻¹ •
      ∑ k ∈ range n, h ((shift α)^[m] w k)) atTop (𝓝 L)) :
    Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop (𝓝 L) := by
  have hv : (shift α)^[m] w = fun i => w (m + i) :=
    funext fun i => by rw [shift_iterate_apply, add_comm]
  rw [hv] at hw hL
  -- No visit to `x` happens before the first entrance.
  have h0 : visitCount w x m = 0 := visitCount_eq_zero_of_forall_ne fun i hi =>
    Function.notMem_of_lt_hittingAfter (Nat.zero_le i)
      (by rw [hm]; exact WithTop.coe_lt_coe.mpr hi)
  have hinv : Tendsto (fun n => (visitCount (fun i => w (m + i)) x n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_visitCount_atTop_of_infinite hw))
  have hlim := (hinv.smul_const (∑ k ∈ range m, h (w k))).add hL
  rw [zero_smul, zero_add] at hlim
  rw [← tendsto_add_atTop_iff_nat m]
  refine hlim.congr fun n => ?_
  rw [add_comm n m, visitCount_add, h0, zero_add, sum_range_add, smul_add]

end TauCeti.Probability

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
  set σ := successiveVisit (fun n (w : ℕ → α) => w n) x 0
  set θ := stoppedValue (fun n => (shift α)^[n]) σ
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) σ :=
    Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton x) 0
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hσ.measurable'
  have hS : MeasurableSet {w | σ w ≠ ⊤} :=
    measurableSet_setOf_successiveVisit_ne_top (fun n => measurable_pi_apply n)
      (measurableSet_singleton x) 0
  -- After its first entrance to `x`, the path is a chain started at `x`.
  set G : (ℕ → α) → Prop := fun v => {n | v n = x}.Infinite ∧
    Tendsto (fun n => (visitCount v x n : ℝ)⁻¹ • ∑ k ∈ range n, h (v k)) atTop
      (𝓝 (∫ y, h y ∂κ.cycleOccupation x))
  have hfuture : ∀ᵐ w ∂(markovChainLaw ν κ).restrict {w | σ w ≠ ⊤}, G (θ w) := by
    refine ae_of_ae_map (p := G) hθ.aemeasurable ?_
    rw [Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul ν κ
      (measurableSet_singleton x) 0]
    exact Measure.ae_smul_measure (hx.ae_tendsto_inv_visitCount_smul_sum_dirac hh) _
  filter_upwards [(ae_restrict_iff' hS).1 hfuture] with w hw hhit
  have hfin : σ w ≠ ⊤ := by simpa only [σ, successiveVisit_zero] using hhit
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hθw : θ w = (shift α)^[m] w := by simp only [θ, stoppedValue, ← hm, WithTop.untopD_coe]
  obtain ⟨hinf, hlim⟩ := hw hfin
  rw [hθw] at hinf hlim
  have hH : Function.hittingAfter w {x} 0 = m := by
    rw [show (m : WithTop ℕ) = σ w from hm]
    simp only [σ, successiveVisit_zero]
  exact tendsto_inv_visitCount_smul_sum_of_shift hH hinf hlim

/-- **The ratio limit theorem.** Let `κ` be an irreducible kernel, recurrent at a state `x`, and
let `μ` be an invariant measure, finite or not. For `μ`-integrable real functions `f` and `g` with
`∫ g ∂μ ≠ 0`, from every initial measure, almost surely
`(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k)) → (∫ f ∂μ) / (∫ g ∂μ)`. -/
theorem Invariant.ae_tendsto_sum_div_sum [IsIrreducible Measure.count κ] {μ : Measure α}
    (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x) {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hg0 : ∫ y, g y ∂μ ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n => (∑ k ∈ range n, f (w k)) / ∑ k ∈ range n, g (w k)) atTop
        (𝓝 ((∫ y, f y ∂μ) / ∫ y, g y ∂μ)) := by
  have := countable_of_isIrreducible_count (κ := κ)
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
