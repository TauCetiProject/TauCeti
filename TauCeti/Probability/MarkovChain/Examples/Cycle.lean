/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Kernel.Posterior
public import TauCeti.Probability.MarkovChain.ChainPath
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import TauCeti.Algebra.BigOperators.Field

/-!
# A deterministic finite-cycle chain

`cycleKernel n` moves from `x : Fin n` to `x + 1`, with addition modulo the positive
integer `n`. Its transition powers are point masses at `x + k`, every state reaches every
other state, its period is exactly `n`, and the uniform probability is invariant.
Under this law, the reversed chain steps to the predecessor (`posterior_cycleKernel_apply`).
The worst-case mixing distances are computed by `cycleKernel_tvToStationary_uniformOn`
and `cycleKernel_tvBetweenStarts`.
From a fixed start, for `n > 1`, separation distances stay at `1` (`cycleKernel_sepDist`) and strong
stationary times are almost surely infinite (`IsStrongStationaryTime.ae_eq_top_cycleKernel`).

A measure is invariant exactly when all states have the same mass. Detailed balance is stronger:
for `n ≤ 2` it holds exactly for the invariant measures, but for `n ≥ 3` it holds only for the zero
measure, because the flux from `x` to `x + 1` is never returned in one step. So for `n ≥ 3` the
uniform law is stationary without being reversible.

Started at `x`, the path law is the point mass on the periodic trajectory `k ↦ x + k`, both
on infinite paths and up to any finite horizon (`chainPath_dirac_cycleKernel`).
Consequently the first entrance time to `y` is almost surely `(y - x).val` (in particular `0`
when `y = x`), while the first positive return time to `x` is almost surely `n` (and the first
positive passage time to `y ≠ x` is `(y - x).val`). At `n = 1`, the recurrent one-state chain
therefore has entrance time `0` and first positive return time `1`. More generally, almost surely
the visit to `y` indexed by `j` occurs at time `(y - x).val + n * j`, every return gap to `y` is
`n`, and every excursion from `y` is the word `y + 1, …, y + (n - 1)`: the return gap is the
excursion length plus one, not the excursion length. Every state has mean return
time `n`, is positive recurrent (hence recurrent and not transient), and has infinite Green
function. From the uniform law, the mean hitting time of every state is `(n - 1) / 2`
(`meanHittingTime_uniformOn_cycleKernel`). The cycle occupation measure of a state is counting
measure on `Fin n`, whose normalization by `1 / n` recovers the uniform invariant probability.
Every function has regenerative variance `0` (`regenerativeVariance_cycleKernel`), since the only
excursion is the whole cycle.

Despite this invariant probability, starting from a point mass does not approach equilibrium in
total variation unless `n = 1`: at every time the total variation distance is `2 * (1 - 1 / n)`.
In contrast, the empirical positive-time occupation frequency of every state converges almost
surely (for every initial measure) and in expectation (for every initial probability measure) to
`1 / n`. The point-started trajectory, first entrance, and positive-time hitting evaluations, as
well as the empirical occupation limits, also transfer to realizations on arbitrary measurable
sample spaces via `ProbabilityTheory.HasLaw`.

Two independent copies of the cycle, the chain of `cycleKernel n ∥ₖ cycleKernel n`, move in
lockstep: the product kernel is deterministic, the difference `y - x` of the two coordinates is
conserved, and `(x, y)` reaches `(x', y')` exactly when `y' - x' = y - x`. So for `n ≥ 2` the
product of the irreducible cycle with itself is not irreducible; aperiodicity cannot be dropped
from `ProbabilityTheory.Kernel.IsAperiodic.isIrreducible_parallelComp`. Two copies started apart
never meet: from any initial measure `ρ`, the probability of not having met by time `m` is the
mass `ρ {p | p.1 ≠ p.2}` of the off-diagonal, for every `m`. More strongly, any two realizations
on a common sample space started at distinct states, independent or not, almost surely never
meet.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.5 and 1.7–1.10.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Fin.NatCast

namespace TauCeti.Probability

variable (n : ℕ) [NeZero n]

/-- The deterministic chain on `Fin n` that advances by one modulo `n`. -/
def cycleKernel : Kernel (Fin n) (Fin n) :=
  Kernel.deterministic (fun x => x + 1) (measurable_of_countable _)

/-- Every row of the finite-cycle transition kernel is a probability measure. -/
instance : IsMarkovKernel (cycleKernel n) := by
  unfold cycleKernel
  infer_instance

/-- The one-step law is the point mass at the next state. -/
@[simp] theorem cycleKernel_apply (x : Fin n) :
    cycleKernel n x = Measure.dirac (x + 1) :=
  Kernel.deterministic_apply _ _

/-- After `k` steps the cycle is at `x + k`, with addition modulo `n`. -/
@[simp] theorem cycleKernel_pow_apply (k : ℕ) (x : Fin n) :
    (cycleKernel n ^ k) x = Measure.dirac (x + (k : Fin n)) := by
  simp [cycleKernel, Kernel.deterministic_pow, Kernel.deterministic_apply,
    add_right_iterate, nsmul_one]

/-- The elementary transition probabilities of the finite cycle. -/
theorem cycleKernel_pow_apply_singleton (k : ℕ) (x y : Fin n) :
    (cycleKernel n ^ k) x {y} = if x + (k : Fin n) = y then 1 else 0 := by
  rw [cycleKernel_pow_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [Set.indicator, eq_comm]

-- The row formula already supplies the simp normal form of this left-hand side.
/-- The return probability is one at multiples of the cycle length, and zero otherwise. -/
theorem cycleKernel_pow_apply_singleton_self (k : ℕ) (x : Fin n) :
    (cycleKernel n ^ k) x {x} = if n ∣ k then 1 else 0 := by
  rw [cycleKernel_pow_apply_singleton]
  simp [Fin.natCast_eq_zero]

/-- From a point mass, the time-`k` distribution is again a point mass. -/
@[simp] theorem cycleKernel_pow_comp_dirac (k : ℕ) (x : Fin n) :
    (cycleKernel n ^ k) ∘ₘ Measure.dirac x = Measure.dirac (x + (k : Fin n)) := by
  rw [Measure.dirac_bind (Kernel.measurable _)]
  exact cycleKernel_pow_apply n k x

/-- Any state can be reached in fewer than `n` steps. -/
theorem cycleKernel_exists_pos_pow_apply_singleton (x y : Fin n) :
    ∃ k < n, 0 < (cycleKernel n ^ k) x {y} := by
  refine ⟨(y - x).val, (y - x).isLt, ?_⟩
  rw [cycleKernel_pow_apply_singleton]
  simp

/-- The finite-cycle chain is irreducible with respect to counting measure. -/
instance : Kernel.IsIrreducible Measure.count (cycleKernel n) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨k, _, hk⟩ := cycleKernel_exists_pos_pow_apply_singleton n x y
  exact (Kernel.reaches_def x y).mpr ⟨k, hk⟩

/-- The positive return lengths are exactly the positive multiples of `n`. -/
@[simp] theorem cycleKernel_returnLengths (x : Fin n) :
    (cycleKernel n).returnLengths x = {k | 0 < k ∧ n ∣ k} := by
  ext k
  simp only [Kernel.mem_returnLengths, Set.mem_ofPred_eq,
    cycleKernel_pow_apply_singleton_self]
  by_cases h : n ∣ k <;> simp [h]

/-- Every state of the finite cycle has period exactly the cycle length. -/
@[simp] theorem cycleKernel_period (x : Fin n) : (cycleKernel n).period x = n := by
  apply Nat.dvd_antisymm
  · exact Kernel.period_dvd_of_mem_returnLengths (by simp [NeZero.pos n])
  · exact Kernel.dvd_period_iff.mpr fun k hk => by
      simpa using ((cycleKernel_returnLengths n x) ▸ hk).2

/-- The finite cycle is aperiodic exactly in the one-state case. -/
@[simp] theorem cycleKernel_isAperiodic_iff : (cycleKernel n).IsAperiodic ↔ n = 1 := by
  simp [Kernel.isAperiodic_iff]

/-- A measure is invariant for the finite cycle exactly when every state has the mass of the
previous one, that is when all states have the same mass. -/
@[simp] theorem cycleKernel_invariant_iff (π : Measure (Fin n)) :
    (cycleKernel n).Invariant π ↔ ∀ x, π {x + 1} = π {x} := by
  -- The step `x ↦ x + 1` of the cycle is the bijection `Equiv.addRight 1`.
  have h := Kernel.invariant_deterministic_equiv_iff (π := π) (Equiv.addRight (1 : Fin n))
    (measurable_of_countable _)
  simp only [Equiv.coe_addRight] at h
  rwa [cycleKernel]

/-- The uniform law is stationary for the deterministic finite cycle. -/
theorem cycleKernel_invariant_uniformOn :
    (cycleKernel n).Invariant (uniformOn (Set.univ : Set (Fin n))) :=
  (cycleKernel_invariant_iff n _).2 fun x => by simp [uniformOn_univ]

/-- Under the uniform law the reversed cycle steps from each state to its predecessor. -/
@[simp] theorem posterior_cycleKernel_apply (x : Fin n) :
    ((cycleKernel n)†(uniformOn Set.univ)) x = Measure.dirac (x - 1) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [(cycleKernel_invariant_uniformOn n).posterior_uniformOn_apply_singleton]
  simp [Pi.single_apply, sub_eq_iff_eq_add.trans eq_comm]

/-- **Detailed balance for the finite cycle.** For `n ≤ 2` the step `x ↦ x + 1` is an
involution and a measure is reversible exactly when every state has the mass of the next one; for
`n ≥ 3` a measure is reversible exactly when every state has mass zero. -/
@[simp] theorem cycleKernel_isReversible_iff (π : Measure (Fin n)) :
    (cycleKernel n).IsReversible π ↔ ∀ x, π {x} = if n ≤ 2 then π {x + 1} else 0 := by
  have h2 (x : Fin n) : x + 1 + 1 = x ↔ n ≤ 2 := by
    -- Two steps return `x` to itself exactly when `2 = 0` in `Fin n`, that is when `n ∣ 2`.
    have hdvd : x + 1 + 1 = x ↔ n ∣ 2 := by
      rw [← Fin.natCast_eq_zero, add_assoc, add_eq_left]
      norm_num
    have hn := NeZero.pos n
    rw [hdvd, Nat.dvd_prime Nat.prime_two]
    omega
  simp only [cycleKernel, Kernel.isReversible_deterministic_iff, h2]

/-- For `n ≤ 2` the finite cycle satisfies detailed balance for exactly its invariant measures. -/
theorem cycleKernel_isReversible_iff_invariant (hn : n ≤ 2) (π : Measure (Fin n)) :
    (cycleKernel n).IsReversible π ↔ (cycleKernel n).Invariant π := by
  simp only [cycleKernel_isReversible_iff, cycleKernel_invariant_iff, hn, ↓reduceIte]
  exact forall_congr' fun x => eq_comm

/-- For `n ≥ 3` the zero measure is the only measure for which the finite cycle satisfies
detailed balance, although the cycle has invariant probabilities. -/
theorem cycleKernel_isReversible_iff_eq_zero (hn : 2 < n) (π : Measure (Fin n)) :
    (cycleKernel n).IsReversible π ↔ π = 0 := by
  simp [cycleKernel_isReversible_iff, Measure.ext_iff_singleton (μ := π), not_le.2 hn]

/-- **Stationarity without detailed balance.** The uniform invariant law of the finite cycle is
reversible exactly when `n ≤ 2`. The priority lets `simp` use this closed form before expanding
the general characterization `cycleKernel_isReversible_iff`. -/
@[simp high] theorem cycleKernel_isReversible_uniformOn_iff :
    (cycleKernel n).IsReversible (uniformOn (Set.univ : Set (Fin n))) ↔ n ≤ 2 := by
  refine ⟨fun h => not_lt.1 fun hn => ?_, fun hn =>
    (cycleKernel_isReversible_iff_invariant n hn _).2 (cycleKernel_invariant_uniformOn n)⟩
  exact IsProbabilityMeasure.ne_zero _ ((cycleKernel_isReversible_iff_eq_zero n hn _).1 h)

/-- At every time, the distance from a point-started cycle to its invariant uniform law is
`2 * (1 - 1 / n)`, with Mathlib's total variation normalization. -/
theorem cycleKernel_tvDist_uniformOn (k : ℕ) (x : Fin n) :
    tvDist ((cycleKernel n ^ k) ∘ₘ Measure.dirac x)
        (uniformOn (Set.univ : Set (Fin n))) = 2 * (1 - (n : ℝ)⁻¹) := by
  rw [cycleKernel_pow_comp_dirac, tvDist_dirac_left]
  simp [Measure.real, uniformOn_univ]

/-- At every time, the cycle's normalized worst-case distance to its uniform law is
`1 - (n : ℝ)⁻¹`. -/
theorem cycleKernel_tvToStationary_uniformOn (t : ℕ) :
    (cycleKernel n).tvToStationary (uniformOn (Set.univ : Set (Fin n))) t =
      1 - (n : ℝ)⁻¹ := by
  have distance (x : Fin n) :
      tvDist ((cycleKernel n ^ t) x) (uniformOn (Set.univ : Set (Fin n))) / 2 =
        1 - (n : ℝ)⁻¹ := by
    have h := cycleKernel_tvDist_uniformOn n t x
    rw [Measure.dirac_bind (Kernel.measurable _)] at h
    rw [h]
    ring
  refine le_antisymm (Kernel.tvToStationary_le_iff.mpr fun x => (distance x).le) ?_
  rw [← distance 0]
  exact (cycleKernel n).tvDist_pow_apply_div_two_le_tvToStationary (t := t) 0

/-- At every time, the cycle's starts have maximal normalized distance if it has more than one
state. -/
theorem cycleKernel_tvBetweenStarts (hn : 1 < n) (t : ℕ) :
    (cycleKernel n).tvBetweenStarts t = 1 := by
  have distance : tvDist ((cycleKernel n ^ t) 0) ((cycleKernel n ^ t) 1) / 2 = 1 := by
    simp [Measure.real, hn.ne']
  refine le_antisymm (Kernel.tvBetweenStarts_le_one (κ := cycleKernel n)) ?_
  rw [← distance]
  exact (cycleKernel n).tvDist_pow_apply_div_two_le_tvBetweenStarts (t := t) 0 1

/-- If `1 < n`, the cycle has separation distance `1` from any measure, at all times and starts. -/
theorem cycleKernel_sepDist (hn : 1 < n) (π : Measure (Fin n)) (x : Fin n) (t : ℕ) :
    (cycleKernel n).sepDist π x t = 1 :=
  Kernel.sepDist_eq_one_of_measureReal_pow_apply_eq_zero (y := x + (t : Fin n) + 1) <| by
    simp [measureReal_def, hn.ne']

variable {n} in
/-- If the cycle has more than one state and starts at a fixed state, then a strong stationary time
for the uniform law is almost surely infinite. -/
theorem IsStrongStationaryTime.ae_eq_top_cycleKernel (hn : 1 < n) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → Fin n} {τ : Ω → WithTop ℕ} {x : Fin n}
    (h : IsStrongStationaryTime ℱ X (uniformOn Set.univ) τ μ)
    (hX : IsMarkovChain ℱ X (cycleKernel n) μ) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) : ∀ᵐ ω ∂μ, τ ω = ⊤ :=
  h.ae_eq_top_of_forall_sepDist_eq_one hX (by simp [uniformOn_univ]) h₀
    (cycleKernel_sepDist n hn _ x)

/-- Convergence to the invariant uniform probability from a point mass occurs exactly for
the one-state cycle. In particular, stationarity alone does not imply convergence. -/
theorem cycleKernel_tendsto_tvDist_uniformOn_iff (x : Fin n) :
    Tendsto (fun k : ℕ => tvDist ((cycleKernel n ^ k) ∘ₘ Measure.dirac x)
      (uniformOn (Set.univ : Set (Fin n)))) atTop (nhds 0) ↔ n = 1 := by
  simp only [cycleKernel_tvDist_uniformOn]
  rw [tendsto_const_nhds_iff]
  constructor
  · intro h
    have hi : (n : ℝ)⁻¹ = 1 := by linarith
    have : (n : ℝ) = 1 := (inv_eq_one).mp hi
    exact_mod_cast this
  · rintro rfl
    norm_num

/-! ### Path laws, entrance times, and positive return times -/

/-- Started at `x`, the path law of the finite cycle is the point mass on the periodic trajectory
`k ↦ x + k`. -/
@[simp] theorem markovChainLaw_dirac_cycleKernel (x : Fin n) :
    markovChainLaw (Measure.dirac x) (cycleKernel n) =
      Measure.dirac (fun k : ℕ => x + (k : Fin n)) := by
  have hlaw : markovChainLaw (Measure.dirac x) (cycleKernel n) =
      markovChainLaw (Measure.dirac x)
        (Kernel.deterministic (fun y : Fin n => y + 1) (measurable_of_countable _)) := by
    unfold cycleKernel
    congr!
  rw [hlaw, markovChainLaw_dirac_deterministic]
  simp [add_right_iterate, nsmul_one]

/-- Starting from `x`, the cycle follows the path `i ↦ x + i` up to any horizon `T`. -/
@[simp] theorem chainPath_dirac_cycleKernel (x : Fin n) (T : ℕ) :
    chainPath (Measure.dirac x) (fun _ ↦ cycleKernel n) T =
      Measure.dirac (fun i ↦ x + (i.val : Fin n)) := by
  simp [chainPath_const, dirac_eq_dirac_iff, funext_iff, Preorder.frestrictLe_apply]

/-- The path-law kernel of `cycleKernel n` sends each initial state `x` deterministically to its
periodic trajectory `k ↦ x + k`. -/
@[simp] theorem markovChainKernel_cycleKernel :
    (cycleKernel n).markovChainKernel =
      Kernel.deterministic (fun (x : Fin n) (k : ℕ) => x + (k : Fin n))
        (measurable_pi_iff.2 fun _ => measurable_of_countable _) := by
  ext1 x
  rw [Kernel.markovChainKernel_apply, markovChainLaw_dirac_cycleKernel,
    Kernel.deterministic_apply]

/-- For any initial measure `ν`, the path law of `cycleKernel n` is the pushforward of `ν` along
the trajectory map `x ↦ (k ↦ x + k)`. -/
theorem markovChainLaw_cycleKernel (ν : Measure (Fin n)) :
    markovChainLaw ν (cycleKernel n) = ν.map (fun (x : Fin n) (k : ℕ) => x + (k : Fin n)) := by
  rw [Measure.markovChainLaw_eq_comp, markovChainKernel_cycleKernel,
    Measure.deterministic_comp_eq_map]

/-- Started at `x`, almost every trajectory of `cycleKernel n` follows `k ↦ x + k` at every time
simultaneously. -/
theorem ae_forall_eq_add_cycleKernel (x : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ∀ k : ℕ, ω k = x + (k : Fin n) := by
  simp

/-- Started at `x`, the first entrance time to `y` (allowing time zero) is almost surely
`(y - x).val`. In particular, at `y = x` the entrance time is `0`. -/
theorem ae_hittingAfter_zero_cycleKernel (x y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      Function.hittingAfter ω {y} 0 = ((y - x).val : WithTop ℕ) := by
  simp

/-- Under `cycleKernel n` started at `x`, the first entrance time to `y` has point-mass law at
`(y - x).val`. -/
theorem hasLaw_hittingAfter_zero_cycleKernel (x y : Fin n) :
    HasLaw (fun ω : ℕ → Fin n ↦ Function.hittingAfter ω {y} 0)
      (Measure.dirac ((y - x).val : WithTop ℕ))
      (markovChainLaw (Measure.dirac x) (cycleKernel n)) :=
  hasLaw_dirac_of_ae_eq (ae_hittingAfter_zero_cycleKernel n x y)

/-- Started at `x`, the first positive-time visit to `y` occurs almost surely at time `n` when
`y = x`, and at time `(y - x).val` when `y ≠ x`. In particular, at `n = 1` the recurrent
one-state chain enters `{x}` at time `0` (`ae_hittingAfter_zero_cycleKernel`) and first returns at
positive time `1`. -/
theorem ae_hittingAfter_one_cycleKernel (x y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      Function.hittingAfter ω {y} 1 =
        if y = x then (n : WithTop ℕ) else ((y - x).val : WithTop ℕ) := by
  simp

/-- Under `cycleKernel n` started at `x`, the first positive-time visit to `y` has point-mass law
at `n` when `y = x` and at `(y - x).val` when `y ≠ x`. -/
theorem hasLaw_hittingAfter_one_cycleKernel (x y : Fin n) :
    HasLaw (fun ω : ℕ → Fin n ↦ Function.hittingAfter ω {y} 1)
      (Measure.dirac (if y = x then (n : WithTop ℕ) else ((y - x).val : WithTop ℕ)))
      (markovChainLaw (Measure.dirac x) (cycleKernel n)) :=
  hasLaw_dirac_of_ae_eq (ae_hittingAfter_one_cycleKernel n x y)

/-! ### Successive visits, return gaps, and excursions -/

/-- Started at `x`, almost surely every visit to `y` occurs on schedule: the visit indexed by `j`
(visit zero being the first entrance) occurs at time `(y - x).val + n * j`. -/
theorem ae_successiveVisit_cycleKernel (x y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ∀ j : ℕ, successiveVisit (fun k ω => ω k) y j ω =
        (((y - x).val + n * j : ℕ) : WithTop ℕ) := by
  simp

/-- Started at `x`, almost surely every return gap to `y` is the cycle length `n`. -/
theorem ae_returnGap_cycleKernel (x y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ∀ j : ℕ, returnGap (fun k ω => ω k) y j ω = n := by
  simp

/-- Started at `x`, each return gap to `y` has the point-mass law at `n`. For `y = x` this is the
law of the first positive return time (`hasLaw_hittingAfter_one_cycleKernel`). -/
theorem hasLaw_returnGap_cycleKernel (x y : Fin n) (j : ℕ) :
    HasLaw (returnGap (fun k (ω : ℕ → Fin n) => ω k) y j) (Measure.dirac n)
      (markovChainLaw (Measure.dirac x) (cycleKernel n)) :=
  hasLaw_dirac_of_ae_eq ((ae_returnGap_cycleKernel n x y).mono fun _ h => h j)

/-- Started at `x`, almost surely every excursion from `y` is the word `y + 1, …, y + (n - 1)`,
of length `n - 1`. -/
theorem ae_excursion_cycleKernel (x y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (cycleKernel n),
      ∀ j : ℕ, excursion ω y j = (List.Ico 1 n).map fun i : ℕ => y + (i : Fin n) := by
  simp

/-! ### Positive recurrence, cycle occupation, and empirical occupation limits -/

/-- Every state of `cycleKernel n` has mean return time `n`. -/
@[simp] theorem cycleKernel_meanReturnTime (x : Fin n) :
    (cycleKernel n).meanReturnTime x = n := by
  rw [Kernel.meanReturnTime_def, markovChainLaw_dirac_cycleKernel, lintegral_dirac,
    hittingAfter_one_add_natCast, ite_eq_left rfl]
  exact ENat.toENNReal_coe n

/-- The finite cycle hits `y` from `x` after exactly `(y - x).val` steps. -/
theorem meanHittingTime_dirac_cycleKernel (x y : Fin n) :
    (cycleKernel n).meanHittingTime (Measure.dirac x) {y} = (y - x).val := by
  rw [Kernel.meanHittingTime_def, markovChainLaw_dirac_cycleKernel, lintegral_dirac,
    hittingAfter_zero_add_natCast]
  exact ENat.toENNReal_coe _

/-- From the uniform law, the finite cycle has mean hitting time `(n - 1) / 2` to every state. -/
theorem meanHittingTime_uniformOn_cycleKernel (y : Fin n) :
    (cycleKernel n).meanHittingTime (uniformOn Set.univ) {y} = ENNReal.ofReal ((n - 1) / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsum : ((n : ℝ) - 1) / 2 = ((∑ x : Fin n, (y - x).val : ℕ) : ℝ) / n := by
    rw [show ∑ x : Fin n, (y - x).val = ∑ k : Fin n, k.val from
      (Equiv.subLeft y).sum_comp fun k : Fin n => k.val,
      Fin.sum_univ_eq_sum_range fun k => k, Nat.cast_sum, Finset.sum_range_natCast,
      eq_div_iff hn.ne']
    ring
  rw [Kernel.meanHittingTime_uniformOn_univ, hsum, ENNReal.ofReal_div_of_pos hn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, Nat.cast_sum,
    Fintype.card_fin]
  simp only [meanHittingTime_dirac_cycleKernel]

/-- Every state of the finite cycle is positive recurrent. -/
@[simp] theorem cycleKernel_isPositiveRecurrent (x : Fin n) :
    (cycleKernel n).IsPositiveRecurrent x := by
  rw [Kernel.isPositiveRecurrent_iff, cycleKernel_meanReturnTime]
  exact ENNReal.natCast_lt_top n

/-- Every state of the finite cycle is recurrent. -/
@[simp] theorem cycleKernel_isRecurrent (x : Fin n) :
    (cycleKernel n).IsRecurrent x :=
  (cycleKernel_isPositiveRecurrent n x).isRecurrent

/-- No state of the finite cycle is transient. -/
@[simp] theorem not_cycleKernel_isTransient (x : Fin n) :
    ¬ (cycleKernel n).IsTransient x := by
  simp [Kernel.isTransient_iff]

/-- From any initial measure, almost every trajectory of `cycleKernel n` enters `y` in finite
time. -/
theorem ae_hittingAfter_zero_ne_top_cycleKernel (ν : Measure (Fin n)) (y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw ν (cycleKernel n),
      Function.hittingAfter ω {y} 0 ≠ ⊤ :=
  (cycleKernel_isRecurrent n y).ae_hittingAfter_ne_top_of_isIrreducible ν y

-- `cycleKernel_pow_apply` already reduces the summand on the left-hand side.
/-- The Green function of `cycleKernel n` is infinite between every pair of states. -/
theorem cycleKernel_tsum_pow_apply_singleton (x y : Fin n) :
    ∑' k : ℕ, (cycleKernel n ^ k) x {y} = ∞ := by
  have hdiag : ∑' k : ℕ, (cycleKernel n ^ k) y {y} = ∞ :=
    (cycleKernel_isPositiveRecurrent n y).tsum_pow_apply_singleton_self_eq_top
  have hhit : markovChainLaw (Measure.dirac x) (cycleKernel n)
      {ω | Function.hittingAfter ω {y} 0 ≠ ⊤} = 1 :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton y) 0)).mp
      (ae_hittingAfter_zero_ne_top_cycleKernel n (Measure.dirac x) y)
  have hcomp := (cycleKernel n).tsum_pow_comp_apply_singleton (Measure.dirac x) y
  simp_rw [Measure.dirac_bind (Kernel.measurable _)] at hcomp
  rw [hcomp, hhit, hdiag, one_mul]

/-- Normalizing the cycle occupation measure of `cycleKernel n` by the reciprocal mean return time
recovers the uniform invariant probability on `Fin n`. -/
theorem cycleKernel_inv_meanReturnTime_smul_cycleOccupation (x : Fin n) :
    ((cycleKernel n).meanReturnTime x)⁻¹ • (cycleKernel n).cycleOccupation x =
      uniformOn (Set.univ : Set (Fin n)) :=
  ((cycleKernel_invariant_uniformOn n).eq_inv_meanReturnTime_smul_cycleOccupation x).symm

/-- The cycle occupation measure of `cycleKernel n` around any state `x` is counting measure on
`Fin n`: every state is visited exactly once during one return cycle of length `n`. -/
@[simp] theorem cycleKernel_cycleOccupation (x : Fin n) :
    (cycleKernel n).cycleOccupation x = Measure.count := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := congrArg ((n : ℝ≥0∞) • ·)
    (cycleKernel_inv_meanReturnTime_smul_cycleOccupation n x)
  rw [cycleKernel_meanReturnTime, smul_smul,
    ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n), one_smul] at h
  rw [h]
  apply Measure.ext_iff_singleton.mpr
  intro y
  simp [uniformOn_univ, ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)]

/-- **Almost-sure empirical occupation limit of the finite cycle.** From any initial measure, the
fraction of positive times `1, …, m` spent at `y` converges almost surely to `1 / n`, even when
`n > 1` prevents total-variation convergence of the marginal laws. -/
theorem ae_tendsto_visitCount_div_cycleKernel (ν : Measure (Fin n)) (y : Fin n) :
    ∀ᵐ ω ∂markovChainLaw ν (cycleKernel n),
      Tendsto (fun m : ℕ => (visitCount (fun k => ω (k + 1)) y m : ℝ) / m)
        atTop (𝓝 (n : ℝ)⁻¹) := by
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν (cycleKernel n) y,
    ae_hittingAfter_zero_ne_top_cycleKernel n ν y] with ω hlim hhit
  simpa [hhit, cycleKernel_meanReturnTime, ENNReal.toReal_inv] using hlim

/-- **Expected empirical occupation limit of the finite cycle.** From any initial probability
measure, the expected fraction of positive times `1, …, m` spent at `y` converges to `1 / n`. -/
theorem tendsto_integral_visitCount_div_cycleKernel (ν : Measure (Fin n))
    [IsProbabilityMeasure ν] (y : Fin n) :
    Tendsto (fun m : ℕ => ∫ ω, (visitCount (fun k => ω (k + 1)) y m : ℝ) / m
        ∂markovChainLaw ν (cycleKernel n))
      atTop (𝓝 (n : ℝ)⁻¹) := by
  have h1 : markovChainLaw ν (cycleKernel n)
      {ω | Function.hittingAfter ω {y} 0 ≠ ⊤} = 1 :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton y) 0)).mp
      (ae_hittingAfter_zero_ne_top_cycleKernel n ν y)
  have hprob : (markovChainLaw ν (cycleKernel n)).real
      {ω | Function.hittingAfter ω {y} 0 ≠ ⊤} = 1 := by
    simp [Measure.real, h1]
  simpa [hprob, cycleKernel_meanReturnTime, ENNReal.toReal_inv] using
    Measure.tendsto_integral_visitCount_div_markovChainLaw ν (cycleKernel n) y

/-- **On the finite cycle every regenerative variance vanishes.** For every `f` and every reference
state, the only excursion is the whole cycle, over which the centred function has sum zero. -/
theorem regenerativeVariance_cycleKernel (f : Fin n → ℝ) (x : Fin n) :
    (cycleKernel n).regenerativeVariance (uniformOn Set.univ) f x = 0 := by
  have hπ := cycleKernel_invariant_uniformOn n
  rw [hπ.regenerativeVariance_eq_integral_sq_sub_sq
    ((cycleKernel_isRecurrent n x).memLp_two_cycleSum_of_finite_support (Set.toFinite _)),
    integral_sub .of_finite .of_finite, sub_eq_zero]
  -- Averaging over a row is evaluation at the next state, so it commutes with squaring.
  rw [← hπ.integral_integral .of_finite]
  simp

/-! ### Two independent copies of the cycle -/

/-- Two independent copies of the finite cycle move in lockstep: the product kernel
`cycleKernel n ∥ₖ cycleKernel n` is the deterministic kernel advancing both coordinates by one. -/
theorem cycleKernel_parallelComp_self :
    cycleKernel n ∥ₖ cycleKernel n =
      Kernel.deterministic (Prod.map (· + 1) (· + 1)) (measurable_of_countable _) := by
  ext1 p
  simp [Kernel.parallelComp_apply, Kernel.deterministic_apply, Measure.dirac_prod_dirac, Prod.map]

/-- Started at `p = (x, y)`, the path law of two independent copies of the finite cycle is the
point mass on the trajectory `k ↦ (x + k, y + k)`. -/
@[simp] theorem markovChainLaw_dirac_cycleKernel_parallelComp_self (p : Fin n × Fin n) :
    markovChainLaw (Measure.dirac p) (cycleKernel n ∥ₖ cycleKernel n) =
      Measure.dirac (fun k : ℕ => (p.1 + (k : Fin n), p.2 + (k : Fin n))) := by
  simp only [cycleKernel_parallelComp_self, markovChainLaw_dirac_deterministic, Prod.map_iterate,
    add_right_iterate, nsmul_one, Prod.map]

/-- For any initial measure `ρ`, the path law of two independent copies of the finite cycle is the
pushforward of `ρ` along the trajectory map `(x, y) ↦ (k ↦ (x + k, y + k))`. -/
theorem markovChainLaw_cycleKernel_parallelComp_self (ρ : Measure (Fin n × Fin n)) :
    markovChainLaw ρ (cycleKernel n ∥ₖ cycleKernel n) =
      ρ.map fun (p : Fin n × Fin n) (k : ℕ) => (p.1 + (k : Fin n), p.2 + (k : Fin n)) := by
  simp only [cycleKernel_parallelComp_self, Measure.markovChainLaw_deterministic, Prod.map_iterate,
    add_right_iterate, nsmul_one, Prod.map]

/-- In the product of two copies of the finite cycle, `p = (x, y)` reaches `q = (x', y')` exactly
when the two pairs have the same difference, `y - x = y' - x'`. -/
@[simp] theorem cycleKernel_parallelComp_self_reaches_iff (p q : Fin n × Fin n) :
    (cycleKernel n ∥ₖ cycleKernel n).Reaches p q ↔ p.2 - p.1 = q.2 - q.1 := by
  rw [cycleKernel_parallelComp_self, Kernel.reaches_deterministic]
  simp only [Prod.map_iterate, add_right_iterate, nsmul_one, Prod.map, Prod.ext_iff]
  constructor
  · rintro ⟨k, h₁, h₂⟩
    grind
  · intro h
    -- Advance by the gap `x' - x` between the first coordinates.
    refine ⟨(q.1 - p.1).val, by simp, ?_⟩
    simp only [Fin.cast_val_eq_self]
    grind

/-- The communicating classes of the product of two copies of the finite cycle are the `n`
diagonals `{q | q.2 - q.1 = d}`, one for each difference `d : Fin n`. -/
@[simp] theorem cycleKernel_parallelComp_self_communicatingClass (p : Fin n × Fin n) :
    (cycleKernel n ∥ₖ cycleKernel n).communicatingClass p = {q | q.2 - q.1 = p.2 - p.1} := by
  ext q
  simp [Kernel.communicates_def, eq_comm]

/-- The product of two copies of the finite cycle is irreducible only in the one-state case.
For `n ≥ 2` the cycle is irreducible with period `n`, and the aperiodicity hypothesis of
`ProbabilityTheory.Kernel.IsAperiodic.isIrreducible_parallelComp` cannot be dropped. -/
@[simp] theorem isIrreducible_count_cycleKernel_parallelComp_self_iff :
    Kernel.IsIrreducible Measure.count (cycleKernel n ∥ₖ cycleKernel n) ↔ n = 1 := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  constructor
  · intro h
    -- The pair `(0, 0)` reaches `(0, 1)` only if `0 = 1` in `Fin n`.
    simpa using (cycleKernel_parallelComp_self_reaches_iff n (0, 0) (0, 1)).mp (h _ _)
  · rintro rfl p q
    simp [Subsingleton.elim (p.2 - p.1) (q.2 - q.1)]

/-- **Two copies of the finite cycle meet only if they start together.** Run the product chain
`cycleKernel n ∥ₖ cycleKernel n` from any initial measure `ρ`. Whatever `m`, the event that its two
coordinates have not met by time `m` has the mass `ρ {p | p.1 ≠ p.2}` of the off-diagonal. -/
theorem markovChainLaw_cycleKernel_parallelComp_self_setOf_forall_ne
    (ρ : Measure (Fin n × Fin n)) (m : ℕ) :
    markovChainLaw ρ (cycleKernel n ∥ₖ cycleKernel n) {ω | ∀ k ≤ m, (ω k).1 ≠ (ω k).2} =
      ρ {p | p.1 ≠ p.2} := by
  rw [markovChainLaw_cycleKernel_parallelComp_self,
    Measure.map_apply (measurable_pi_iff.2 fun _ => measurable_of_countable _) (by measurability)]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, add_left_inj]
  exact ⟨fun h => h 0 m.zero_le, fun h _ _ => h⟩

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n]
  {X : Ω → ℕ → Fin n} {x : Fin n}

/-- Every realization of the finite cycle started at `x` follows `k ↦ x + k` at every time almost
surely. -/
theorem ae_forall_eq_add_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, X ω k = x + (k : Fin n) := by
  have h := TauCeti.Probability.ae_forall_eq_add_cycleKernel n x
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

/-- Two realizations of the finite cycle on a common sample space, started at distinct states `x`
and `y`, almost surely never meet, whatever their joint law. -/
theorem ae_forall_ne_cycleKernel {Y : Ω → ℕ → Fin n} {y : Fin n}
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P)
    (hY : HasLaw Y (markovChainLaw (Measure.dirac y) (cycleKernel n)) P) (hxy : x ≠ y) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, X ω k ≠ Y ω k := by
  filter_upwards [hX.ae_forall_eq_add_cycleKernel, hY.ae_forall_eq_add_cycleKernel]
    with ω hXω hYω k
  rw [hXω, hYω]
  simpa using hxy

/-- Every realization of the finite cycle started at `x` enters `y` at time `(y - x).val` almost
surely. -/
theorem ae_hittingAfter_zero_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P, Function.hittingAfter (X ω) {y} 0 = ((y - x).val : WithTop ℕ) := by
  have h := TauCeti.Probability.ae_hittingAfter_zero_cycleKernel n x y
  rw [← hX.map_eq] at h
  simpa only [Function.hittingAfter_def] using ae_of_ae_map hX.aemeasurable h

/-- Transfer the point-mass first-entrance law of `cycleKernel n` to any realization of its path
law. -/
theorem hittingAfter_zero_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    HasLaw (fun ω ↦ Function.hittingAfter (X ω) {y} 0)
      (Measure.dirac ((y - x).val : WithTop ℕ)) P :=
  (hasLaw_hittingAfter_zero_cycleKernel n x y).fun_comp hX

/-- Every realization of the finite cycle started at `x` has extended mean first entrance time
`(y - x).val` to `y`. -/
theorem lintegral_hittingAfter_zero_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (X ω) {y} 0) ∂P) =
      ((y - x).val : ℝ≥0∞) := by
  rw [← meanHittingTime_dirac_cycleKernel, Kernel.meanHittingTime_def]
  exact hX.lintegral_comp ((measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
    (measurable_hittingAfter_coord (measurableSet_singleton y) 0)).aemeasurable

/-- Every realization of the finite cycle started at `x` first visits `y` at positive time `n` when
`y = x`, and at positive time `(y - x).val` when `y ≠ x`, almost surely. -/
theorem ae_hittingAfter_one_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P, Function.hittingAfter (X ω) {y} 1 =
      if y = x then (n : WithTop ℕ) else ((y - x).val : WithTop ℕ) := by
  have h := TauCeti.Probability.ae_hittingAfter_one_cycleKernel n x y
  rw [← hX.map_eq] at h
  simpa only [Function.hittingAfter_def] using ae_of_ae_map hX.aemeasurable h

/-- Transfer the point-mass positive hitting-time law of `cycleKernel n` to any realization of its
path law. -/
theorem hittingAfter_one_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    HasLaw (fun ω ↦ Function.hittingAfter (X ω) {y} 1)
      (Measure.dirac (if y = x then (n : WithTop ℕ) else ((y - x).val : WithTop ℕ))) P :=
  (hasLaw_hittingAfter_one_cycleKernel n x y).fun_comp hX

/-- Every realization of the finite cycle started at `x` has extended mean first positive-time
visit `n` when `y = x`, and `(y - x).val` when `y ≠ x`. -/
theorem lintegral_hittingAfter_one_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (X ω) {y} 1) ∂P) =
      if y = x then (n : ℝ≥0∞) else ((y - x).val : ℝ≥0∞) := by
  rw [(hX.hittingAfter_one_cycleKernel y).lintegral_comp
    (f := fun t : WithTop ℕ => ENat.toENNReal t) aemeasurable_dirac,
    lintegral_dirac (f := fun t : WithTop ℕ => ENat.toENNReal t)]
  split_ifs <;> exact ENat.toENNReal_coe _

/-- Every realization of the finite cycle started at `x` visits `y` on schedule almost surely: the
visit indexed by `j` occurs at time `(y - x).val + n * j`. -/
theorem ae_successiveVisit_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, successiveVisit (fun k ω => X ω k) y j ω =
      (((y - x).val + n * j : ℕ) : WithTop ℕ) := by
  have h := TauCeti.Probability.ae_successiveVisit_cycleKernel n x y
  rw [← hX.map_eq] at h
  simpa only [successiveVisit_def, Function.hittingAfter_def] using ae_of_ae_map hX.aemeasurable h

/-- Every realization of the finite cycle started at `x` has all return gaps to `y` equal to `n`
almost surely. -/
theorem ae_returnGap_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, returnGap (fun k ω => X ω k) y j ω = n := by
  have h := TauCeti.Probability.ae_returnGap_cycleKernel n x y
  rw [← hX.map_eq] at h
  simpa only [returnGap_def] using ae_of_ae_map hX.aemeasurable h

/-- Transfer the point-mass law at `n` of each return gap of `cycleKernel n` to any realization of
its path law. -/
theorem returnGap_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) (j : ℕ) :
    HasLaw (returnGap (fun k ω => X ω k) y j) (Measure.dirac n) P :=
  ((hasLaw_returnGap_cycleKernel n x y j).fun_comp hX).congr
    (ae_of_all P fun ω => by simp only [returnGap_def])

/-- Every realization of the finite cycle started at `x` has, almost surely, every excursion from
`y` equal to the word `y + 1, …, y + (n - 1)`. -/
theorem ae_excursion_cycleKernel
    (hX : HasLaw X (markovChainLaw (Measure.dirac x) (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, excursion (X ω) y j = (List.Ico 1 n).map fun i : ℕ => y + (i : Fin n) := by
  have h := TauCeti.Probability.ae_excursion_cycleKernel n x y
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

/-- Almost-sure empirical occupation convergence to `1 / n` transfers to any realization of
`cycleKernel n` on an arbitrary measurable sample space. -/
theorem ae_tendsto_visitCount_div_cycleKernel {ν : Measure (Fin n)}
    (hX : HasLaw X (markovChainLaw ν (cycleKernel n)) P) (y : Fin n) :
    ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ => (visitCount (fun k => X ω (k + 1)) y m : ℝ) / m)
        atTop (𝓝 (n : ℝ)⁻¹) := by
  have h := TauCeti.Probability.ae_tendsto_visitCount_div_cycleKernel n ν y
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

/-- Expected empirical occupation convergence to `1 / n` transfers to any realization of
`cycleKernel n` from an initial probability measure. -/
theorem tendsto_integral_visitCount_div_cycleKernel {ν : Measure (Fin n)}
    [IsProbabilityMeasure ν]
    (hX : HasLaw X (markovChainLaw ν (cycleKernel n)) P) (y : Fin n) :
    Tendsto (fun m : ℕ => ∫ ω, (visitCount (fun k => X ω (k + 1)) y m : ℝ) / m ∂P)
      atTop (𝓝 (n : ℝ)⁻¹) := by
  have hm (m : ℕ) : Measurable (fun w : ℕ → Fin n =>
      (visitCount (fun k => w (k + 1)) y m : ℝ) / m) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_visitCount_comp y m (measurableSet_singleton y)
        (fun i _ => measurable_pi_apply (i + 1)))).div_const m
  have hint (m : ℕ) : (∫ ω, (visitCount (fun k => X ω (k + 1)) y m : ℝ) / m ∂P) =
      ∫ w, (visitCount (fun k => w (k + 1)) y m : ℝ) / m
        ∂markovChainLaw ν (cycleKernel n) :=
    hX.integral_comp (hm m).aestronglyMeasurable
  simp_rw [hint]
  exact TauCeti.Probability.tendsto_integral_visitCount_div_cycleKernel n ν y

end ProbabilityTheory.HasLaw
