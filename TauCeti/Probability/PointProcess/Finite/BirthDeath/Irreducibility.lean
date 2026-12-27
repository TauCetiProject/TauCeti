/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.PointProcess.Finite.BirthDeath.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Irreducibility of the birth–death Metropolis–Hastings kernel

Let `κ` be the birth–death Metropolis–Hastings kernel for an unnormalised density `h` that is
locally stable on `W` with bound `φ` and zero off the configurations in `W`. Let `φ` and `h` be
measurable, let `p < 1`, and let `c = ∫_W φ dμ`. From a configuration `x ≠ ∅`, local stability
bounds every acceptance ratio of a death below by `p n(x) / ((1 - p) c)` if `h x ≠ 0`, and every
death is accepted if `h x = 0`. So some death is proposed and accepted with probability at
least `min (1 - p) (p / c)`; and `κ` stays at `∅` with probability at least `1 - p`. Hence `∅` is
reached from `x` in any number `m ≥ n(x)` of steps with probability at least
`min (1 - p) (p / c) ^ m`.

If moreover `0 < p` and `c < ∞`, this bound is positive. Then the chain is irreducible with respect
to the Dirac measure at `∅`, from every starting point. Reaching `∅` in all numbers `m ≥ n(x)` of
steps also excludes periodicity.

The point space may have atoms here; they matter only for reversibility
(`TauCeti.birthDeathKernel_isReversible`).

## Main definitions

* `TauCeti.birthDeathConst μ W φ p`: the constant `min (1 - p) (p / ∫_W φ dμ)`.

## Main results

* `TauCeti.min_le_birthDeathAcceptance_erase`: the lower bound for accepting a death.
* `TauCeti.birthDeathConst_pow_le_birthDeathKernel_pow`: the lower bound for reaching `∅`.
* `TauCeti.birthDeathKernel_pow_singleton_empty_pos`: `∅` is reached from every `x` in every
  number `m ≥ n(x)` of steps with positive probability.
* `TauCeti.birthDeathKernel_isIrreducible`: irreducibility, and the lower bound.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, Propositions 7.13 and 7.14.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, Theorem 4.5.

Counterparts for a real-valued transition operator, `birthDeath_irreducible` and
`birthDeath_aperiodic`, are proved in `MSSS/GibbsPointProcesses/BirthDeath.lean` of B. Braams,
`lean-MSSS` (https://github.com/bjbraams/lean-MSSS).
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {W : Set S}
  {φ : S → ℝ≥0} {p : ℝ≥0} {h : Finset S → ℝ≥0}

/-- The constant `min (1 - p) (p / ∫_W φ dμ)` of the birth–death algorithm: it bounds below
the probability that a point is removed, or that the chain stays at `∅`. -/
noncomputable def birthDeathConst (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0) : ℝ≥0∞ :=
  min ((1 - p : ℝ≥0) : ℝ≥0∞) (p / ∫⁻ u in W, φ u ∂μ)

/-- Unfolds `TauCeti.birthDeathConst`. -/
theorem birthDeathConst_def (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0) :
    birthDeathConst μ W φ p = min ((1 - p : ℝ≥0) : ℝ≥0∞) (p / ∫⁻ u in W, φ u ∂μ) :=
  (rfl)

/-- For `0 < p < 1` and a birth density with a finite integral over the window, the constant of
the birth–death algorithm is positive. -/
theorem birthDeathConst_pos (hc : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞) (hp : 0 < p) (hp' : p < 1) :
    0 < birthDeathConst μ W φ p := by
  rw [birthDeathConst_def, lt_min_iff]
  exact ⟨ENNReal.coe_pos.2 (tsub_pos_of_lt hp'), ENNReal.div_pos (by simpa using hp.ne') hc⟩

/-- **Local stability bounds the acceptance probability of a death from below.** Let `h` be locally
stable on `W` with bound `φ`, and zero off the configurations in `W`. Then the death of any point of
any configuration `x` is accepted with probability at least
`min 1 (p n(x) / ((1 - p) ∫_W φ dμ))`. -/
theorem min_le_birthDeathAcceptance_erase [DecidableEq S]
    (hls : Probability.IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set S) ⊆ W) {x : Finset S} {η : S} (hη : η ∈ x) :
    min 1 (p * x.card / (((1 - p : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in W, φ u ∂μ)) ≤
      birthDeathAcceptance μ W φ p h x (x.erase η) := by
  rcases eq_or_ne (h x) 0 with hx | hx
  · rw [birthDeathAcceptance_of_eq_zero hx]
    exact min_le_left _ _
  have hxW := hW x hx
  have hstab : (h x : ℝ≥0∞) ≤ h (x.erase η) * φ η := by
    have := Probability.isLocallyStable_def.1 hls (x.erase η)
      ((Finset.coe_subset.2 (Finset.erase_subset η x)).trans hxW) η (hxW hη)
      (Finset.notMem_erase η x)
    rw [Finset.insert_erase hη, mul_comm] at this
    exact_mod_cast this
  rw [birthDeathAcceptance_erase hx hη, mul_assoc (h x : ℝ≥0∞), mul_assoc _ (p : ℝ≥0∞),
    ← ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.2 hx) ENNReal.coe_ne_top]
  gcongr

variable [DecidableEq S] [MeasurableSpace.CountablySeparated S]
  {Q : Kernel (Finset S) (Finset S)} [IsSFiniteKernel Q]

/-- The part of the kernel that comes from accepted deaths and from staying at `∅`. -/
private theorem death_le_lintegral_birthDeathKernel (hφ : Measurable φ) (hh : Measurable h)
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) (x : Finset S) {F : Finset S → ℝ≥0∞}
    (hF : Measurable F) :
    (((1 - p : ℝ≥0) : ℝ≥0∞) * if x = ∅ then F ∅ else (x.card : ℝ≥0∞)⁻¹ *
        ∑ η ∈ x, birthDeathAcceptance μ W φ p h x (x.erase η) * F (x.erase η)) ≤
      ∫⁻ y, F y ∂birthDeathKernel μ W φ p h Q x := by
  have ha := measurable_birthDeathAcceptance μ W hφ p hh
  rw [birthDeathKernel_def, Kernel.lintegral_metropolisHastings _ ha _ hF, hQ,
    lintegral_birthDeathProposal hφ.aemeasurable p x
      (F := fun y ↦ birthDeathAcceptance μ W φ p h x y * F y) (ha.of_uncurry_left.mul hF)]
  refine le_trans (le_of_eq ?_) (le_add_right le_add_self)
  split_ifs with hx
  · simp [hx]
  · rfl

/-- The kernel removes a point, or stays at `∅`, with probability at least
`birthDeathConst μ W φ p`. -/
private theorem birthDeathConst_mul_le_lintegral (hφ : Measurable φ) (hh : Measurable h)
    (hls : Probability.IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set S) ⊆ W) (hp' : p < 1)
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) {x : Finset S}
    {F : Finset S → ℝ≥0∞} (hF : Measurable F) {b : ℝ≥0∞} (h0 : x = ∅ → b ≤ F ∅)
    (h1 : ∀ η ∈ x, b ≤ F (x.erase η)) :
    birthDeathConst μ W φ p * b ≤ ∫⁻ y, F y ∂birthDeathKernel μ W φ p h Q x := by
  refine le_trans ?_
    (death_le_lintegral_birthDeathKernel hφ hh hQ x hF)
  rw [birthDeathConst_def]
  split_ifs with hx0
  · exact mul_le_mul' (min_le_left _ _) (h0 hx0)
  have hn : (x.card : ℝ≥0∞) ≠ 0 := by simpa using hx0
  have hx1 : 1 ≤ (x.card : ℝ≥0∞) := Nat.one_le_cast.2
    (Finset.one_le_card.2 (Finset.ne_empty_iff_nonempty.1 hx0))
  have hq : ((1 - p : ℝ≥0) : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (tsub_pos_of_lt hp')).ne'
  set c := ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ
  have hsum : (x.card : ℝ≥0∞) * (min 1 (p * x.card / (((1 - p : ℝ≥0) : ℝ≥0∞) * c)) * b) ≤
      ∑ η ∈ x, birthDeathAcceptance μ W φ p h x (x.erase η) * F (x.erase η) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun η hη ↦
      mul_le_mul' (min_le_birthDeathAcceptance_erase hls hW hη) (h1 η hη)
  calc min ((1 - p : ℝ≥0) : ℝ≥0∞) (p / c) * b
      ≤ ((1 - p : ℝ≥0) : ℝ≥0∞) * min 1 (p * x.card / (((1 - p : ℝ≥0) : ℝ≥0∞) * c)) * b := by
        gcongr
        rw [mul_min, mul_one, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hq (by finiteness)]
        gcongr
        exact le_mul_of_one_le_right' hx1
    _ = ((1 - p : ℝ≥0) : ℝ≥0∞) * ((x.card : ℝ≥0∞)⁻¹ * ((x.card : ℝ≥0∞) *
          (min 1 (p * x.card / (((1 - p : ℝ≥0) : ℝ≥0∞) * c)) * b))) := by
        rw [← mul_assoc (x.card : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hn (by finiteness), one_mul,
          mul_assoc]
    _ ≤ _ := by gcongr

/-- **Reaching the empty configuration.** Let `φ` and `h` be measurable, let `h` be locally stable
on `W` with bound `φ` and zero off the configurations in `W`, and let `p < 1`. From every
configuration `x`, also one of density zero, the birth–death chain is at `∅` after `m ≥ n(x)`
steps with probability at least `birthDeathConst μ W φ p ^ m`. -/
theorem birthDeathConst_pow_le_birthDeathKernel_pow (hφ : Measurable φ) (hh : Measurable h)
    (hls : Probability.IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set S) ⊆ W) (hp' : p < 1)
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) {x : Finset S} {m : ℕ} (hm : x.card ≤ m) :
    birthDeathConst μ W φ p ^ m ≤ (birthDeathKernel μ W φ p h Q ^ m) x {∅} := by
  induction m generalizing x with
  | zero =>
    obtain rfl : x = ∅ := by simpa using hm
    simp
  | succ m ih =>
    rw [add_comm m 1, Kernel.pow_add_apply_eq_lintegral _ _ _ _ measurableSet_singleton_empty,
      pow_add, pow_one, pow_one]
    refine birthDeathConst_mul_le_lintegral hφ hh hls hW hp' hQ
      (Kernel.measurable_coe _ measurableSet_singleton_empty) (fun _ ↦ ih (by simp))
      fun η hη ↦ ih ?_
    rw [Finset.card_erase_of_mem hη]
    lia

/-- Let `φ` and `h` be measurable, let `h` be locally stable on `W` with bound `φ` and zero off the
configurations in `W`, and let `0 < p < 1` and `∫_W φ dμ < ∞`. Then from every configuration `x` the
birth–death chain is at `∅` after `m ≥ n(x)` steps with positive probability. -/
theorem birthDeathKernel_pow_singleton_empty_pos (hφ : Measurable φ) (hh : Measurable h)
    (hls : Probability.IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set S) ⊆ W) (hc : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞)
    (hp : 0 < p) (hp' : p < 1) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) {x : Finset S}
    {m : ℕ} (hm : x.card ≤ m) :
    0 < (birthDeathKernel μ W φ p h Q ^ m) x {∅} := by
  exact (ENNReal.pow_pos (birthDeathConst_pos hc hp hp') _).trans_le
    (birthDeathConst_pow_le_birthDeathKernel_pow hφ hh hls hW hp' hQ hm)

/-- **Irreducibility of the birth–death algorithm.** Under the standing hypotheses the chain is
irreducible with respect to the Dirac measure at `∅`, and from a configuration `x` it is at `∅`
after `m ≥ n(x)` steps with probability at least `birthDeathConst μ W φ p ^ m`. -/
theorem birthDeathKernel_isIrreducible (hs : IsBirthDeathSetting μ W φ p h)
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) :
    Kernel.IsIrreducible (Measure.dirac ∅) (birthDeathKernel μ W φ p h Q) ∧
      ∀ x, ∀ m : ℕ, x.card ≤ m →
        birthDeathConst μ W φ p ^ m ≤ (birthDeathKernel μ W φ p h Q ^ m) x {∅} := by
  refine ⟨⟨fun A hA hpos x ↦ ⟨x.card, ?_⟩⟩,
    fun _ _ ↦ birthDeathConst_pow_le_birthDeathKernel_pow hs.measurable_φ hs.measurable_h
      hs.isLocallyStable hs.subset_of_ne_zero hs.lt_one hQ⟩
  have hmem : ∅ ∈ A := by
    by_contra hn
    simp [Measure.dirac_apply' _ hA, hn] at hpos
  exact (birthDeathKernel_pow_singleton_empty_pos hs.measurable_φ hs.measurable_h
    hs.isLocallyStable hs.subset_of_ne_zero hs.lintegral_ne_top hs.pos hs.lt_one hQ le_rfl).trans_le
    (measure_mono (singleton_subset_iff.2 hmem))

end TauCeti
