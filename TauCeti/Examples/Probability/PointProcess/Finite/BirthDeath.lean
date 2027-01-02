/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.PointProcess.Finite.BirthDeath.Irreducibility
public import TauCeti.Probability.PointProcess.Finite.BirthDeath.Reversibility
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Birth–death Metropolis–Hastings chains on the unit interval

In the first examples the window is the whole unit interval with Lebesgue measure, the birth density
is the constant `β`, so that `∫_W φ dμ = β`, and the target has the unnormalised density `β ^ n(x)`
or its restriction to at most `n₀` points. The last two examples have settings of their own.

* For the target `β ^ n(x)` without a bound on the number of points (`n₀ = ⊤`), the acceptance
  probability of a birth at a configuration of `n` points is `min 1 ((1 - p) β / (p (n + 1)))` and
  that of a death is `min 1 (p n / ((1 - p) β))`.
* The birth and death probabilities `p · min 1 (…)` and `(1 - p) · min 1 (…)` are in detailed
  balance with the weights `β ^ n / n!` of a Poisson law. It is not shown here that the number of
  points is a Markov chain with these transition probabilities.
* For `β = 2` and `p = 1 / 2`, with at most `n₀` points, the chain is at `∅` after `m ≥ n(x)` steps
  with probability at least `(1 / 4) ^ m`, and the normalised target is invariant.
* Outside the support of the target, for an arbitrary birth–death setting on `ℝ`: from a point
  `u ∉ W` the move to `∅` has probability `1 - p`.
* A non-example: the Metropolis–Hastings kernel for an acceptance function that is not jointly
  measurable is the identity. It is reversible for every measure, but it is not irreducible, so
  the measurability of the acceptance probability cannot be left out.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal unitInterval TauCeti.FiniteConfiguration

namespace TauCeti.Examples.BirthDeath

noncomputable section

/-- Classical equality of points of the unit interval, for insertion into a configuration. -/
local instance decidableEqUnitInterval : DecidableEq I := Classical.decEq _

/-- Classical equality of real numbers. -/
local instance decidableEqReal : DecidableEq ℝ := Classical.decEq _

/-- The unnormalised density `β ^ n(x)` of the target, restricted to at most `n₀` points. -/
def density (β : ℝ≥0) (n₀ : ℕ∞) (x : Finset I) : ℝ≥0 := if x.card ≤ n₀ then β ^ x.card else 0

/-- The standing hypotheses hold for `β ≠ 0` and `0 < p < 1`, with and without the bound on the
number of points. -/
theorem isBirthDeathSetting {β p : ℝ≥0} (hβ : β ≠ 0) (hp : 0 < p) (hp' : p < 1) (n₀ : ℕ∞) :
    IsBirthDeathSetting (volume : Measure I) Set.univ (fun _ ↦ β) p (density β n₀) where
  measurableSet := .univ
  measure_ne_top := by simp
  measurable_φ := measurable_const
  lintegral_ne_zero := by simpa using hβ
  lintegral_ne_top := by simp
  measurable_h := (measurable_from_top (f := fun n : ℕ ↦ if (n : ℕ∞) ≤ n₀ then β ^ n else 0)).comp
    measurable_card
  isLocallyStable := Probability.isLocallyStable_def.2 fun x _ ξ _ hξ ↦ by
    have hle : (x.card : ℕ∞) ≤ (x.card + 1 : ℕ) := by exact_mod_cast x.card.le_succ
    simp only [density, Finset.card_insert_of_notMem hξ]
    split_ifs with h1 h2
    · rw [pow_succ']
    · exact absurd (hle.trans h1) h2
    all_goals exact zero_le
  empty_ne_zero := by simp [density]
  subset_of_ne_zero _ _ := Set.subset_univ _
  pos := hp
  lt_one := hp'

/-- For the target `β ^ n(x)` without a bound on the number of points, a birth at a configuration of
`n` points is accepted with probability
`min 1 ((1 - p) β / (p (n + 1)))`. -/
example {β p : ℝ≥0} (hβ : β ≠ 0) {x : Finset I} {ξ : I} (hξ : ξ ∉ x) :
    birthDeathAcceptance volume Set.univ (fun _ ↦ β) p (density β ⊤) x (insert ξ x) =
      min 1 (((1 - p : ℝ≥0) : ℝ≥0∞) * β / (p * (x.card + 1))) := by
  have hβ' : (β : ℝ≥0∞) ^ (x.card + 1) ≠ 0 := pow_ne_zero _ (by simpa using hβ)
  rw [birthDeathAcceptance_insert (by simp [density, hβ]) hξ,
    show ∫⁻ _ in (Set.univ : Set I), (β : ℝ≥0∞) = β by simp,
    ← ENNReal.mul_div_mul_left (((1 - p : ℝ≥0) : ℝ≥0∞) * β) _ hβ' (by finiteness)]
  simp only [density, le_top, ↓reduceIte, Finset.card_insert_of_notMem hξ, ENNReal.coe_pow]
  congr 2 <;> ring

/-- For the target `β ^ n(x)` without a bound on the number of points, a death at a configuration of
`n` points is accepted with probability
`min 1 (p n / ((1 - p) β))`. -/
example {β p : ℝ≥0} (hβ : β ≠ 0) {x : Finset I} {η : I} (hη : η ∈ x) :
    birthDeathAcceptance volume Set.univ (fun _ ↦ β) p (density β ⊤) x (x.erase η) =
      min 1 (p * x.card / (((1 - p : ℝ≥0) : ℝ≥0∞) * β)) := by
  have hβ' : (β : ℝ≥0∞) ^ x.card ≠ 0 := pow_ne_zero _ (by simpa using hβ)
  have hpow : (β : ℝ≥0∞) ^ (x.erase η).card * β = β ^ x.card := by
    rw [← pow_succ, Finset.card_erase_add_one hη]
  rw [birthDeathAcceptance_erase (by simp [density, hβ]) hη,
    show ∫⁻ _ in (Set.univ : Set I), (β : ℝ≥0∞) = β by simp,
    ← ENNReal.mul_div_mul_left (p * x.card : ℝ≥0∞) (((1 - p : ℝ≥0) : ℝ≥0∞) * β) hβ' (by finiteness)]
  simp only [density, le_top, ↓reduceIte, ENNReal.coe_pow, hpow, mul_assoc]

/-- **Detailed balance of the birth and death probabilities.** With the two acceptance probabilities
above, the probabilities `p · min 1 ((1 - p) β / (p (n + 1)))` of a birth at `n` points and `(1 - p)
· min 1 (p (n + 1) / ((1 - p) β))` of a death at `n + 1` points are in detailed balance with the
Poisson weights `β ^ n / n!`. -/
example {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    β ^ n / n.factorial * (p * min 1 ((1 - p) * β / (p * (n + 1)))) =
      β ^ (n + 1) / (n + 1).factorial *
        ((1 - p) * min 1 (p * (n + 1) / ((1 - p) * β))) := by
  have := sub_pos.2 hp'
  -- Both sides are `β ^ n / (n + 1)! · min (p (n + 1)) ((1 - p) β)`.
  have h1 : p * (n + 1) * min 1 ((1 - p) * β / (p * (n + 1))) =
      min (p * (n + 1)) ((1 - p) * β) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one, mul_div_cancel₀ _ (by positivity)]
  have h2 : (1 - p) * β * min 1 (p * (n + 1) / ((1 - p) * β)) =
      min (p * (n + 1)) ((1 - p) * β) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one, mul_div_cancel₀ _ (by positivity),
      min_comm]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp
  linear_combination h1 - h2

/-- The birth–death proposal kernel with `p = 1 / 2` and constant birth density `2`. -/
def proposal : Kernel (Finset I) (Finset I) :=
  birthDeathProposalKernel volume Set.univ (fun _ ↦ 2) (1 / 2)

/-- The proposal kernel is a Markov kernel. -/
instance : IsMarkovKernel proposal :=
  isMarkovKernel_birthDeathProposalKernel (by simp) (by simp) (by
    rw [← NNReal.coe_le_coe]; norm_num)

/-- The proposal kernel has the birth–death proposal at every configuration. -/
theorem proposal_apply (x : Finset I) :
    proposal x = birthDeathProposal volume Set.univ (fun _ ↦ 2) (1 / 2) x :=
  birthDeathProposalKernel_apply _ _ _ _ x

/-- The target with at most `n₀` points is invariant for `β = 2` and `p = 1 / 2`. -/
example (n₀ : ℕ) :
    (birthDeathKernel volume Set.univ (fun _ ↦ 2) (1 / 2) (density 2 n₀) proposal).Invariant
      (configLaw volume Set.univ (density 2 n₀)) :=
  (birthDeathKernel_isReversible
    (isBirthDeathSetting two_ne_zero (by norm_num) (by norm_num) n₀) proposal_apply).2.2

/-- For `β = 2` and `p = 1 / 2` the chain is at `∅` after `m ≥ n(x)` steps with probability at
least `(1 / 4) ^ m`. -/
example (n₀ : ℕ) {x : Finset I} {m : ℕ} (hm : x.card ≤ m) :
    (1 / 4 : ℝ≥0∞) ^ m ≤
      (birthDeathKernel volume Set.univ (fun _ ↦ 2) (1 / 2) (density 2 n₀) proposal ^ m) x {∅} := by
  have hconst : birthDeathConst (volume : Measure I) Set.univ (fun _ ↦ 2) (1 / 2) = 1 / 4 := by
    have h1 : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := by
      rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    have h2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) / (2 : ℝ≥0) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_div two_ne_zero]
      norm_num
    have hint : ∫⁻ _ in (Set.univ : Set I), ((2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0) := by simp
    rw [birthDeathConst_def, hint, h1, h2, ← ENNReal.coe_min, min_eq_right]
    · simp
    · rw [← NNReal.coe_le_coe]
      norm_num
  rw [← hconst]
  exact (birthDeathKernel_isIrreducible
    (isBirthDeathSetting two_ne_zero (by norm_num) (by norm_num) n₀) proposal_apply).2 x m hm

/-- **A start outside the support.** From a single point `u` outside the window, where `h {u} = 0`,
the kernel moves to `∅` with probability `1 - p`. -/
example {μ : Measure ℝ} {W : Set ℝ} {φ : ℝ → ℝ≥0} {p : ℝ≥0} {h : Finset ℝ → ℝ≥0}
    (hs : IsBirthDeathSetting μ W φ p h) {Q : Kernel (Finset ℝ) (Finset ℝ)} [IsMarkovKernel Q]
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) {u : ℝ} (hu : u ∉ W) :
    birthDeathKernel μ W φ p h Q {u} {∅} = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  have hu0 : h {u} = 0 := by
    by_contra h0
    exact hu (hs.subset_of_ne_zero _ h0 (by simp))
  rw [birthDeathKernel_apply_of_eq_zero hs.measurable_φ hs.measurable_h Q hu0, hQ,
    ← lintegral_indicator_one measurableSet_singleton_empty,
    lintegral_birthDeathProposal hs.measurable_φ.aemeasurable p {u}
      (measurable_one.indicator measurableSet_singleton_empty)]
  simp

/-- **Measurability of the acceptance probability is needed.** For an acceptance function that is
not jointly measurable the Metropolis–Hastings kernel is the identity, which is reversible for
every measure but not irreducible with respect to the Dirac measure at `∅`. -/
example {Q : Kernel (Finset I) (Finset I)} [IsSFiniteKernel Q] {a : Finset I → Finset I → ℝ≥0∞}
    (ha : ¬ Measurable (Function.uncurry a)) :
    (∀ π, (Q.metropolisHastings a).IsReversible π) ∧
      ¬ Kernel.IsIrreducible (Measure.dirac ∅) (Q.metropolisHastings a) := by
  rw [Kernel.metropolisHastings_of_not_measurable Q ha]
  refine ⟨Kernel.isReversible_id, fun hirr ↦ ?_⟩
  obtain ⟨n, hn⟩ := hirr.irreducible measurableSet_singleton_empty
    (by simp [Measure.dirac_apply' _ measurableSet_singleton_empty]) {0}
  have hid : (Kernel.id : Kernel (Finset I) (Finset I)) ^ n = Kernel.id := by
    rw [← Kernel.one_def, one_pow]
  rw [hid, Kernel.id_apply, Measure.dirac_apply' _ measurableSet_singleton_empty] at hn
  simp at hn

end

end TauCeti.Examples.BirthDeath
