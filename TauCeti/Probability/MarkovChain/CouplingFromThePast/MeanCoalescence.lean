/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mean coalescence time for monotone coupling from the past

Let `S` be a finite partial order with least element `⊥` and greatest element `⊤`, and let
`f : S → ξ → S` be a monotone random mapping representation of a Markov kernel `κ`, driven by
independent noise `U` with a common law `ρ`. By monotonicity, the backward composition `F_t` is
constant if and only if its extreme trajectories `F_t ⊥` and `F_t ⊤` agree, so the tail of the
backward coalescence time `T` satisfies `P (t < T) ≤ ℓ · κ.tvBetweenStarts t`, where
`ℓ = (Order.height (⊤ : S)).toNat` is the length of the longest strict chain in `S`.

Whenever `κ.tvBetweenStarts t ≤ r` with `r < 1`, submultiplicativity and monotonicity of the
distance between starts give `P (i < T) ≤ min 1 (ℓ · r ^ (i / t))` for every `i`. Grouping the
tail sum `E T = ∑' i, P (i < T)` into blocks of length `t` and bounding the capped geometric
series `∑' k, min 1 (ℓ · r ^ k)` by `log ℓ / log r⁻¹ + 1 / (1 - r)` yields

```text
E T ≤ t · (log ℓ / log r⁻¹ + 1 / (1 - r)).
```

At `r = exp (-1)` this is Propp and Wilson's mean coalescence time bound

```text
E T ≤ t · (log ℓ + e / (e - 1)) ≤ 2 t (1 + log ℓ).
```

At `r = 1 / 2`, which holds whenever `t` is at least the mixing time `κ.mixingTime π (1 / 4)`,
it yields `E T ≤ t · (logb 2 ℓ + 2)`. Because the backward and forward coalescence times have the
same law on a countable state space, the same bounds hold for the forward coalescence time.

## Main statements

* `TauCeti.Probability.backwardCoalescenceTime_le_iff_bot_eq_top`,
  `TauCeti.Probability.forwardCoalescenceTime_le_iff_bot_eq_top`: for a monotone update on an
  order with `⊥` and `⊤`, the coalescence time is at most `t` iff the extreme trajectories agree
  at time `t`.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime`:
  the forward and backward coalescence times have the same lower Lebesgue integral on a countable
  state space.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le`: the general
  contraction-factor bound `E T ≤ t · (log ℓ / log r⁻¹ + 1 / (1 - r))` under
  `κ.tvBetweenStarts t ≤ r < 1`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le`: Propp and Wilson's sharp bound
  `E T ≤ t · (log ℓ + e / (e - 1))` under `κ.tvBetweenStarts t ≤ exp (-1)`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_two_mul`: Propp and Wilson's bound
  `E T ≤ 2 t (1 + log ℓ)` under `κ.tvBetweenStarts t ≤ exp (-1)`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_of_mixingTime_le`: the bound
  `E T ≤ t · (logb 2 ℓ + 2)` under `κ.mixingTime π (1 / 4) ≤ t`.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_le`,
  `TauCeti.Probability.lintegral_forwardCoalescenceTime_le_two_mul`: the corresponding bounds
  for the forward coalescence time.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223-252, Section 5.1, Lemma 7 and
  the estimates following it.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 25.
-/

public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Analytic helpers for capped geometric series and block sums -/

section Helpers

/-- By convexity of `Real.exp`, for `0 < a` and `θ ∈ [0, 1]`,
`exp (θ * log a) ≤ 1 + θ * (a - 1)`. -/
private theorem exp_mul_log_le_one_add_mul_sub {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : Real.exp (θ * Real.log a) ≤ 1 + θ * (a - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log a))
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log ha] at hconv
  linarith

/-- Summability of the capped geometric sequence `k ↦ min 1 (c * r ^ k)` for `0 ≤ c` and
`0 ≤ r < 1`. -/
private theorem summable_min_one_mul_pow {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ => min 1 (c * r ^ k) :=
  ((summable_geometric_of_lt_one hr0 hr1).mul_left c).of_nonneg_of_le
    (fun k => le_min zero_le_one (mul_nonneg hc (pow_nonneg hr0 k)))
    (fun _ => min_le_right _ _)

/-- Rewriting the tail coefficient `c * r ^ (m + 1)` in terms of the fractional part
`θ = log c / log r⁻¹ - m`. -/
private theorem mul_pow_succ_eq_mul_exp {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1)
    (m : ℕ) :
    c * r ^ (m + 1) = r * Real.exp ((Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹) := by
  have ha1 : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩
  have ha0 : 0 < r⁻¹ := zero_lt_one.trans ha1
  have hloga : 0 < Real.log r⁻¹ := Real.log_pos ha1
  have hc_eq : c = Real.exp (Real.log c / Real.log r⁻¹ * Real.log r⁻¹) := by
    rw [div_mul_cancel₀ _ hloga.ne', Real.exp_log hc]
  have hsplit : Real.log c / Real.log r⁻¹ * Real.log r⁻¹ =
      (m : ℝ) * Real.log r⁻¹ + (Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹ := by ring
  have har : (r⁻¹) ^ m * r ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]
  calc c * r ^ (m + 1)
      = Real.exp ((m : ℝ) * Real.log r⁻¹ +
          (Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹) * (r * r ^ m) := by
        rw [← hsplit, ← hc_eq, pow_succ']
    _ = ((r⁻¹) ^ m * r ^ m) *
          (r * Real.exp ((Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹)) := by
        rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log ha0]
        ring
    _ = r * Real.exp ((Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹) := by rw [har, one_mul]

/-- **Capped geometric series bound** in the core regime `1 < c` and `0 < r < 1`:
`∑' k, min 1 (c * r ^ k) ≤ log c / log r⁻¹ + 1 / (1 - r)`. -/
private theorem tsum_min_one_mul_pow_le_of_one_lt {c r : ℝ} (hc : 1 < c) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∑' k : ℕ, min 1 (c * r ^ k) ≤ Real.log c / Real.log r⁻¹ + 1 / (1 - r) := by
  set a : ℝ := r⁻¹
  have ha1 : 1 < a := one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hloga : 0 < Real.log a := Real.log_pos ha1
  set L : ℝ := Real.log c / Real.log a
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hc.le) hloga.le
  set m : ℕ := ⌊L⌋₊
  set θ : ℝ := L - m
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hL0)
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one L]
  have hs := summable_min_one_mul_pow (zero_le_one.trans hc.le) hr0.le hr1
  have hhead : ∑ k ∈ range (m + 1), min 1 (c * r ^ k) ≤ (m : ℝ) + 1 :=
    (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (by simp)
  have htail : ∑' k : ℕ, min 1 (c * r ^ (k + (m + 1))) ≤
      Real.exp (θ * Real.log a) / (a - 1) := by
    have hgeom := (summable_geometric_of_lt_one hr0.le hr1).mul_left (c * r ^ (m + 1))
    calc ∑' k : ℕ, min 1 (c * r ^ (k + (m + 1)))
        ≤ ∑' k : ℕ, (c * r ^ (m + 1)) * r ^ k :=
          (hs.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
            (fun k => (min_le_right _ _).trans_eq (by rw [pow_add]; ring)) hgeom
      _ = c * r ^ (m + 1) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
      _ = Real.exp (θ * Real.log a) / (a - 1) := by
          rw [mul_pow_succ_eq_mul_exp (zero_lt_one.trans hc) hr0 hr1 m]
          have h1r : 1 - r ≠ 0 := by linarith
          have ha1' : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr ha1.ne'
          simp only [a, θ, L]
          field_simp [hr0.ne', h1r, ha1']
  have hexp : Real.exp (θ * Real.log a) / (a - 1) ≤ 1 / (a - 1) + θ := by
    have hpos : 0 < a - 1 := sub_pos.mpr ha1
    rw [div_le_iff₀ hpos, add_mul, one_div_mul_cancel hpos.ne']
    exact exp_mul_log_le_one_add_mul_sub ha0 hθ0 hθ1
  have hfrac : (1 : ℝ) + 1 / (a - 1) = 1 / (1 - r) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have ha1' : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr ha1.ne'
    simp only [a]
    field_simp [hr0.ne', h1r, ha1']
    ring
  rw [← hs.sum_add_tsum_nat_add (m + 1)]
  linarith

/-- **Capped geometric series bound** for any `c ≥ 0` and `0 ≤ r < 1`:
`∑' k, min 1 (c * r ^ k) ≤ max 0 (log c / log r⁻¹) + 1 / (1 - r)`. -/
private theorem tsum_min_one_mul_pow_le {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, min 1 (c * r ^ k) ≤ max 0 (Real.log c / Real.log r⁻¹) + 1 / (1 - r) := by
  by_cases hc1 : c ≤ 1
  · have hle : ∑' k : ℕ, min 1 (c * r ^ k) ≤ 1 / (1 - r) := by
      calc ∑' k : ℕ, min 1 (c * r ^ k)
          ≤ ∑' k : ℕ, r ^ k :=
            (summable_min_one_mul_pow hc hr0 hr1).tsum_le_tsum
              (fun k => (min_le_right _ _).trans (mul_le_of_le_one_left (pow_nonneg hr0 k) hc1))
              (summable_geometric_of_lt_one hr0 hr1)
        _ = 1 / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1, one_div]
    linarith [le_max_left (0 : ℝ) (Real.log c / Real.log r⁻¹)]
  · push Not at hc1
    rcases hr0.eq_or_lt with rfl | hr0'
    · have hzero : ∑' k : ℕ, min (1 : ℝ) (c * (0 : ℝ) ^ k) = 1 := by
        rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
        simp [hc1.le]
      rw [hzero]
      linarith [le_max_left (0 : ℝ) (Real.log c / Real.log (0 : ℝ)⁻¹)]
    · linarith [tsum_min_one_mul_pow_le_of_one_lt hc1 hr0' hr1,
        le_max_right (0 : ℝ) (Real.log c / Real.log r⁻¹)]

/-- For a natural number `ℓ` and `0 ≤ r < 1`, `log ℓ / log r⁻¹` is nonnegative. -/
private theorem div_log_natCast_nonneg (ℓ : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ Real.log (ℓ : ℝ) / Real.log r⁻¹ := by
  have hnum : 0 ≤ Real.log (ℓ : ℝ) := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hℓ)
  have hden : 0 ≤ Real.log r⁻¹ := by
    rcases hr0.eq_or_lt with rfl | hr0'
    · simp
    · exact (Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr0', hr1⟩)).le
  exact div_nonneg hnum hden

/-- Grouping an `ℝ≥0∞`-valued sum `∑' i, a (i / t)` into blocks of length `t > 0` yields
`t * ∑' k, a k`. -/
private theorem tsum_div_eq_mul_tsum {t : ℕ} (ht : 0 < t) (a : ℕ → ℝ≥0∞) :
    ∑' i : ℕ, a (i / t) = (t : ℝ≥0∞) * ∑' k : ℕ, a k := by
  let e : ℕ × Fin t ≃ ℕ :=
    { toFun := fun p => p.fst * t + p.snd.val
      invFun := fun i => (i / t, ⟨i % t, Nat.mod_lt i ht⟩)
      left_inv := fun ⟨k, j⟩ => by
        ext
        · dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt j.isLt, zero_add]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun i => by
        dsimp only
        rw [mul_comm, Nat.div_add_mod] }
  rw [← e.tsum_eq, tsum_prod (f := fun k j => a (e (k, j) / t))]
  have hstep (k : ℕ) : ∑' j : Fin t, a (e (k, j) / t) = (t : ℝ≥0∞) * a k := by
    have hdiv (j : Fin t) : e (k, j) / t = k := by
      change (k * t + j.val) / t = k
      rw [add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt j.isLt, zero_add]
    simp only [hdiv, tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hstep, ENNReal.tsum_mul_left]

end Helpers

/-! ### Extreme-trajectory characterization and tail bound for monotone updates -/

section MonotoneTail

variable {S ξ Ω : Type*} {f : S → ξ → S}

/-- For a monotone update on a partial order with `⊥` and `⊤`, the backward coalescence time is at
most `t` exactly when the extreme trajectories `F_t ⊥` and `F_t ⊤` agree. -/
theorem backwardCoalescenceTime_le_iff_bot_eq_top [PartialOrder S] [OrderBot S] [OrderTop S]
    (hmono : ∀ v : ξ, Monotone fun x => f x v) (u : ℕ → ξ) (t : ℕ) :
    backwardCoalescenceTime f u ≤ t ↔ backwardMap f u t ⊥ = backwardMap f u t ⊤ :=
  backwardCoalescenceTime_le_iff.trans (forall_backwardMap_eq_iff_bot_eq_top hmono u t)

/-- For a monotone update on a partial order with `⊥` and `⊤`, the forward coalescence time is at
most `t` exactly when the extreme trajectories `G_t ⊥` and `G_t ⊤` agree. -/
theorem forwardCoalescenceTime_le_iff_bot_eq_top [PartialOrder S] [OrderBot S] [OrderTop S]
    (hmono : ∀ v : ξ, Monotone fun x => f x v) (u : ℕ → ξ) (t : ℕ) :
    forwardCoalescenceTime f u ≤ t ↔ forwardMap f u t ⊥ = forwardMap f u t ⊤ :=
  forwardCoalescenceTime_le_iff.trans (forall_forwardMap_eq_iff_bot_eq_top hmono u t)

/-- On a countable state space with measurable singletons, the forward and backward coalescence
times of a jointly measurable update driven by i.i.d. noise have the same lower Lebesgue
integral. -/
theorem lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace ξ]
    [MeasurableSpace Ω] {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hTf : AEMeasurable (fun ω => forwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_forwardCoalescenceTime hf).comp_aemeasurable hU
  have hTb : AEMeasurable (fun ω => backwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_backwardCoalescenceTime hf).comp_aemeasurable hU
  have hcast : AEMeasurable (fun a : ℕ∞ => (a : ℝ≥0∞))
      (P.map fun ω => forwardCoalescenceTime f (fun i => U i ω)) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).aemeasurable
  rw [← lintegral_map' hcast hTf,
    ← map_backwardCoalescenceTime_eq_map_forwardCoalescenceTime hf hindep hlaw,
    lintegral_map' (Measurable.of_discrete (f := ENat.toENNReal)).aemeasurable hTb]

end MonotoneTail

/-! ### Mean coalescence time bounds -/

section MeanBound

variable {S ξ Ω : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
  [PartialOrder S] [OrderBot S] [OrderTop S] [MeasurableSpace ξ] [MeasurableSpace Ω]
  {f : S → ξ → S} {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ} {κ : Kernel S S}

/-- For `t > 0` and `κ.tvBetweenStarts t ≤ r`, the tail probability at time `i` is at most
`min 1 (ℓ * r ^ (i / t))`. -/
private theorem measure_lt_backwardCoalescenceTime_le_ofReal_min
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} {r : ℝ} (ht : κ.tvBetweenStarts t ≤ r) (i : ℕ) :
    P {ω | (i : ℕ∞) < backwardCoalescenceTime f (fun k => U k ω)} ≤
      ENNReal.ofReal (min 1 ((Order.height (⊤ : S)).toNat * r ^ (i / t))) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (le_min measureReal_le_one ?_)
  calc P.real {ω | (i : ℕ∞) < backwardCoalescenceTime f (fun k => U k ω)}
      ≤ (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts i := by
        have heq : {ω | (i : ℕ∞) < backwardCoalescenceTime f (fun k => U k ω)} =
            {ω | backwardMap f (fun k => U k ω) i ⊥ ≠ backwardMap f (fun k => U k ω) i ⊤} := by
          ext ω
          simp only [Set.mem_ofPred_eq, ← not_le, backwardCoalescenceTime_le_iff_bot_eq_top hmono]
        rw [heq]
        exact measureReal_backwardMap_bot_ne_top_le_height_mul hmono hf hindep hlaw hrep i
    _ ≤ (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts ((i / t) * t) := by
        gcongr
        exact Kernel.tvBetweenStarts_antitone (Nat.div_mul_le_self i t)
    _ ≤ (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts t ^ (i / t) := by
        gcongr
        exact Kernel.tvBetweenStarts_mul_le (i / t)
    _ ≤ (Order.height (⊤ : S)).toNat * r ^ (i / t) := by
        gcongr
        exact Kernel.tvBetweenStarts_nonneg

/-- **Mean coalescence time bound for a general contraction factor.** For a monotone random
mapping representation `f` of `κ` on a finite partial order with `⊥` and `⊤`, driven by i.i.d.
noise, and any time `t` and contraction factor `r < 1` with `κ.tvBetweenStarts t ≤ r`,

```text
E T ≤ t · (log ℓ / log r⁻¹ + 1 / (1 - r)),
```

where `ℓ = (Order.height (⊤ : S)).toNat`. -/
theorem lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} {r : ℝ} (hr1 : r < 1) (ht : κ.tvBetweenStarts t ≤ r) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) / Real.log r⁻¹ +
        1 / (1 - r)) := by
  have hr0 : 0 ≤ r := Kernel.tvBetweenStarts_nonneg.trans ht
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- When `t = 0`, `κ.tvBetweenStarts 0 ≤ r < 1` forces `S` to be a subsingleton, so `T = 0`.
    have hsub : Subsingleton S := by
      refine not_nontrivial_iff_subsingleton.mp fun _ => ?_
      rw [Kernel.tvBetweenStarts_zero] at ht
      linarith
    simp [backwardCoalescenceTime_eq_zero_iff.mpr hsub]
  · set ℓ : ℕ := (Order.height (⊤ : S)).toNat
    have hs : Summable fun k : ℕ => min (1 : ℝ) ((ℓ : ℝ) * r ^ k) :=
      summable_min_one_mul_pow (Nat.cast_nonneg ℓ) hr0 hr1
    have hnonneg (k : ℕ) : 0 ≤ min (1 : ℝ) ((ℓ : ℝ) * r ^ k) :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hr0 k))
    calc ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P
        ≤ ∑' i : ℕ, P {ω | (i : ℕ∞) < backwardCoalescenceTime f (fun k => U k ω)} :=
          lintegral_enat_le_tsum P _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ (i / t))) :=
          tsum_le_tsum fun i =>
            measure_lt_backwardCoalescenceTime_le_ofReal_min hf hmono hindep hlaw hrep ht i
      _ = (t : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ k)) :=
          tsum_div_eq_mul_tsum htpos fun k => ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ k))
      _ = (t : ℝ≥0∞) * ENNReal.ofReal (∑' k : ℕ, min 1 ((ℓ : ℝ) * r ^ k)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
      _ ≤ (t : ℝ≥0∞) * ENNReal.ofReal (Real.log (ℓ : ℝ) / Real.log r⁻¹ + 1 / (1 - r)) := by
          gcongr
          have hmax := tsum_min_one_mul_pow_le (Nat.cast_nonneg ℓ) hr0 hr1
          rwa [max_eq_right (div_log_natCast_nonneg ℓ hr0 hr1)] at hmax

/-- **Propp and Wilson's mean coalescence time bound.** For a monotone random mapping
representation `f` of `κ` on a finite partial order with `⊥` and `⊤`, driven by i.i.d. noise, and
every `t` with `κ.tvBetweenStarts t ≤ exp (-1)`,

```text
E T ≤ t · (log ℓ + e / (e - 1)),
```

where `ℓ = (Order.height (⊤ : S)).toNat`. -/
theorem lintegral_backwardCoalescenceTime_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} (ht : κ.tvBetweenStarts t ≤ Real.exp (-1)) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1)) := by
  have hr1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have h := lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le hf hmono hindep hlaw hrep
    hr1 ht
  have hlog : Real.log (Real.exp (-1))⁻¹ = 1 := by
    rw [← Real.exp_neg, neg_neg, Real.log_exp]
  have hfrac : 1 / (1 - Real.exp (-1)) = Real.exp 1 / (Real.exp 1 - 1) := by
    have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have he1 : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [Real.exp_one_gt_two])
    rw [Real.exp_neg]
    field_simp [he0, he1]
  simpa only [hlog, div_one, hfrac] using h

/-- **Propp and Wilson's `2 t (1 + log ℓ)` bound.** Since `e / (e - 1) < 2`, under
`κ.tvBetweenStarts t ≤ exp (-1)` the mean backward coalescence time satisfies
`E T ≤ 2 t (1 + log ℓ)`. -/
theorem lintegral_backwardCoalescenceTime_le_two_mul
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} (ht : κ.tvBetweenStarts t ≤ Real.exp (-1)) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      2 * t * ENNReal.ofReal (1 + Real.log ((Order.height (⊤ : S)).toNat : ℝ)) := by
  set ℓ : ℕ := (Order.height (⊤ : S)).toNat
  have hlog : 0 ≤ Real.log (ℓ : ℝ) := by
    rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
    · simp [hℓ]
    · exact Real.log_nonneg (by exact_mod_cast hℓ)
  have he : Real.exp 1 / (Real.exp 1 - 1) ≤ 2 := by
    have hgt : 2 < Real.exp 1 := Real.exp_one_gt_two
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hle : Real.log (ℓ : ℝ) + Real.exp 1 / (Real.exp 1 - 1) ≤ 2 * (1 + Real.log (ℓ : ℝ)) := by
    linarith
  calc ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P
      ≤ t * ENNReal.ofReal (Real.log (ℓ : ℝ) + Real.exp 1 / (Real.exp 1 - 1)) :=
        lintegral_backwardCoalescenceTime_le hf hmono hindep hlaw hrep ht
    _ ≤ t * ENNReal.ofReal (2 * (1 + Real.log (ℓ : ℝ))) := by gcongr
    _ = 2 * t * ENNReal.ofReal (1 + Real.log (ℓ : ℝ)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- **Mean coalescence time bound from the mixing time `t_mix(1 / 4)`.** For a monotone random
mapping representation `f` of `κ` on a finite partial order with `⊥` and `⊤`, and any finite
reference measure `π`, if `κ.mixingTime π (1 / 4) ≤ t`, then `E T ≤ t · (logb 2 ℓ + 2)`. -/
theorem lintegral_backwardCoalescenceTime_le_of_mixingTime_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {t : ℕ} (ht : κ.mixingTime π (1 / 4) ≤ t) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.logb 2 ((Order.height (⊤ : S)).toNat : ℝ) + 2) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  have htv : κ.tvBetweenStarts t ≤ 1 / 2 := by
    have h1 := Kernel.tvBetweenStarts_le_two_mul_tvToStationary (κ := κ) (π := π) (t := t)
    have h2 : κ.tvToStationary π t ≤ 1 / 4 := Kernel.mixingTime_le_iff.mp ht
    linarith
  have h := lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le hf hmono hindep hlaw hrep
    (by norm_num : (1 / 2 : ℝ) < 1) htv
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hfrac : 1 / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  rw [Real.logb]
  simpa only [hinv, hfrac] using h

/-- **Propp and Wilson's mean coalescence time bound** for the forward coalescence time: under
`κ.tvBetweenStarts t ≤ exp (-1)`, `E T_fwd ≤ t · (log ℓ + e / (e - 1))`. -/
theorem lintegral_forwardCoalescenceTime_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} (ht : κ.tvBetweenStarts t ≤ Real.exp (-1)) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1)) := by
  rw [lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime hf hindep hlaw]
  exact lintegral_backwardCoalescenceTime_le hf hmono hindep hlaw hrep ht

/-- **Propp and Wilson's `2 t (1 + log ℓ)` bound** for the forward coalescence time. -/
theorem lintegral_forwardCoalescenceTime_le_two_mul
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} (ht : κ.tvBetweenStarts t ≤ Real.exp (-1)) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      2 * t * ENNReal.ofReal (1 + Real.log ((Order.height (⊤ : S)).toNat : ℝ)) := by
  rw [lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime hf hindep hlaw]
  exact lintegral_backwardCoalescenceTime_le_two_mul hf hmono hindep hlaw hrep ht

end MeanBound

/-! ### Sharpness checks and concrete examples -/

section Examples

/-- The monotone update for the walk on `Fin 3` (`{0, 1, 2}`): `true` moves up by `1` (clamped at
`2`) and `false` moves down by `1` (clamped at `0`). -/
private def threeStateMono (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then ⟨min (x.val + 1) 2, by omega⟩ else ⟨x.val - 1, by omega⟩

/-- A permutation update for the same kernel on `Fin 3`: `true` swaps `0` and `1`, while `false`
swaps `1` and `2`. -/
private def threeStatePerm (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then ![1, 0, 2] x else ![0, 2, 1] x

/-- The fair-coin probability measure on `Bool`. -/
private noncomputable def fairCoin : Measure Bool :=
  Measure.uniformOfFinset (univ : Finset Bool)

/-- The Markov kernel on `Fin 3` represented by both `threeStateMono` and `threeStatePerm`. -/
private noncomputable def threeStateKernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x => fairCoin.map (threeStateMono x)

private theorem threeStateKernel_apply (x : Fin 3) :
    threeStateKernel x = fairCoin.map (threeStateMono x) := rfl

private theorem fairCoin_singleton (b : Bool) : fairCoin {b} = (1 / 2 : ℝ≥0∞) := by
  rw [fairCoin, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ b)]
  simp

private theorem fairCoin_isProbability : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  rw [fairCoin, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top

private theorem threeStateKernel_isMarkov : IsMarkovKernel threeStateKernel := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  exact ⟨fun x => by
    rw [threeStateKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance⟩

private theorem monotone_threeStateMono (b : Bool) : Monotone fun x => threeStateMono x b := by
  intro x y hxy
  cases b <;> fin_cases x <;> fin_cases y <;> simp [threeStateMono] at hxy ⊢

private theorem threeStatePerm_injective (b : Bool) :
    Function.Injective fun x => threeStatePerm x b := by
  intro x y hxy
  cases b <;> fin_cases x <;> fin_cases y <;> simp [threeStatePerm] at hxy ⊢

private theorem map_threeStatePerm_eq_kernel (x : Fin 3) :
    fairCoin.map (threeStatePerm x) = threeStateKernel x := by
  rw [threeStateKernel_apply]
  have hnot : fairCoin.map Bool.not = fairCoin := by
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b)]
    have hpre : Bool.not ⁻¹' {b} = {!b} := by
      ext c
      cases b <;> cases c <;> simp
    rw [hpre, fairCoin_singleton, fairCoin_singleton]
  fin_cases x
  · rfl
  · have heq : threeStatePerm 1 = threeStateMono 1 ∘ Bool.not := by
      funext b
      cases b <;> rfl
    rw [Fin.mk_one, heq, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hnot]
  · rfl

private theorem height_top_fin3 : (Order.height (⊤ : Fin 3)).toNat = 2 := by
  have hle : Order.height (⊤ : Fin 3) ≤ 2 :=
    Order.height_le fun p _ => by
      have hlt : p.length < Fintype.card (Fin 3) := p.length_lt_card
      rw [Fintype.card_fin] at hlt
      exact_mod_cast Nat.le_of_lt_succ hlt
  let p : LTSeries (Fin 3) :=
    { length := 2
      toFun := id
      step := fun i => Nat.lt_succ_self i.val }
  have hge : (2 : ℕ∞) ≤ Order.height (⊤ : Fin 3) := by
    have hlast : p.last = (⊤ : Fin 3) := rfl
    simpa [p, hlast] using Order.length_le_height_last (p := p)
  rw [le_antisymm hle hge]
  rfl

private theorem threeStateKernel_real_apply (x : Fin 3) (A : Set (Fin 3)) :
    (threeStateKernel x).real A =
      (have := Classical.propDecidable; if threeStateMono x false ∈ A then (1 / 2 : ℝ) else 0) +
      (have := Classical.propDecidable; if threeStateMono x true ∈ A then (1 / 2 : ℝ) else 0) := by
  classical
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  rw [threeStateKernel_apply, measureReal_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hset : threeStateMono x ⁻¹' A =
      (if threeStateMono x false ∈ A then ({false} : Set Bool) else ∅) ∪
      (if threeStateMono x true ∈ A then ({true} : Set Bool) else ∅) := by
    ext b
    cases b <;> simp
  rw [hset, measure_union (by split_ifs <;> simp) MeasurableSet.of_discrete,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  split_ifs <;> simp [fairCoin_singleton]

private theorem threeStateKernel_tvBetweenStarts_one :
    threeStateKernel.tvBetweenStarts 1 = 1 / 2 := by
  classical
  have : IsMarkovKernel threeStateKernel := threeStateKernel_isMarkov
  refine le_antisymm ?_ ?_
  · rw [Kernel.tvBetweenStarts_le_iff]
    intro x y
    rw [pow_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    refine (tvDist_le_two_mul_iff (by simp)).mpr fun A _ => ?_
    rw [threeStateKernel_real_apply x A, threeStateKernel_real_apply y A]
    have h0f : threeStateMono 0 false = 0 := rfl
    have h0t : threeStateMono 0 true = 1 := rfl
    have h1f : threeStateMono 1 false = 0 := rfl
    have h1t : threeStateMono 1 true = 2 := rfl
    have h2f : threeStateMono 2 false = 1 := rfl
    have h2t : threeStateMono 2 true = 2 := rfl
    fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0f, h0t, h1f, h1t, h2f, h2t] <;>
      split_ifs <;> linarith
  · have hpair := threeStateKernel.tvDist_pow_apply_div_two_le_tvBetweenStarts (t := 1) 0 2
    rw [pow_one] at hpair
    have habs := abs_measureReal_sub_le_tvDist_div_two
      (μ := threeStateKernel 0) (ν := threeStateKernel 2) (by simp) ({0} : Set (Fin 3))
    have h0 : (threeStateKernel 0).real {0} = 1 / 2 := by
      rw [threeStateKernel_real_apply]
      norm_num [threeStateMono]
    have h2 : (threeStateKernel 2).real {0} = 0 := by
      rw [threeStateKernel_real_apply]
      norm_num [threeStateMono]
    rw [h0, h2] at habs
    norm_num at habs
    exact habs.trans hpair

private theorem forwardMap_threeStateMono_alt (u : ℕ → Bool) :
    ∀ m : ℕ, (∀ k < m, u (k + 1) = !(u k)) →
      forwardMap threeStateMono u (m + 1) 0 = (if u m then 1 else 0) ∧
      forwardMap threeStateMono u (m + 1) 2 = (if u m then 2 else 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [forwardMap_one, forwardMap_one]
    cases u 0 <;> simp [threeStateMono]
  | succ m ih =>
    intro h
    obtain ⟨h0, h2⟩ := ih fun k hk => h k (hk.trans m.lt_succ_self)
    have hstep : u (m + 1) = !(u m) := h m m.lt_succ_self
    rw [forwardMap_succ _ _ (m + 1), forwardMap_succ _ _ (m + 1), h0, h2, hstep]
    cases u m <;> simp [threeStateMono]

private theorem forwardMap_threeStateMono_eq_of_repeat (u : ℕ → Bool) :
    ∀ m : ℕ, (∃ k < m, u (k + 1) = u k) →
      forwardMap threeStateMono u (m + 1) 0 = forwardMap threeStateMono u (m + 1) 2 := by
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, _⟩
    exact (Nat.not_lt_zero k hk).elim
  | succ m ih =>
    rintro ⟨k, hk, hku⟩
    rw [forwardMap_succ _ _ (m + 1), forwardMap_succ _ _ (m + 1)]
    by_cases hlt : k < m
    · rw [ih ⟨k, hlt, hku⟩]
    · have hkm : k = m := by omega
      rw [hkm] at hku
      by_cases halt : ∀ j < m, u (j + 1) = !(u j)
      · obtain ⟨h0, h2⟩ := forwardMap_threeStateMono_alt u m halt
        rw [h0, h2, hku]
        cases u m <;> rfl
      · push Not at halt
        obtain ⟨j, hj, hju⟩ := halt
        have heq : u (j + 1) = u j := by
          cases h1 : u (j + 1) <;> cases h2 : u j <;> simp_all
        rw [ih ⟨j, hj, heq⟩]

private theorem lt_forwardCoalescenceTime_threeStateMono_iff (u : ℕ → Bool) (m : ℕ) :
    ((m + 1 : ℕ) : ℕ∞) < forwardCoalescenceTime threeStateMono u ↔
      ∀ k < m, u (k + 1) = !(u k) := by
  rw [← not_le, forwardCoalescenceTime_le_iff_bot_eq_top monotone_threeStateMono]
  constructor
  · intro hne k hk
    by_contra h
    have heq : u (k + 1) = u k := by cases h1 : u (k + 1) <;> cases h2 : u k <;> simp_all
    exact hne (forwardMap_threeStateMono_eq_of_repeat u m ⟨k, hk, heq⟩)
  · intro halt heq
    obtain ⟨h0, h2⟩ := forwardMap_threeStateMono_alt u m halt
    change forwardMap threeStateMono u (m + 1) 0 = forwardMap threeStateMono u (m + 1) 2 at heq
    rw [h0, h2] at heq
    cases h : u m <;> simp [h] at heq

private theorem infinitePi_fairCoin_alt (m : ℕ) :
    Measure.infinitePi (fun _ : ℕ => fairCoin) {u : ℕ → Bool | ∀ k < m, u (k + 1) = !(u k)} =
      (1 / 2 : ℝ≥0∞) ^ m := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  let pat (b : Bool) (k : ℕ) : Bool := if k % 2 = 0 then b else !b
  let cyl (b : Bool) : Set (ℕ → Bool) :=
    Set.pi (range (m + 1) : Set ℕ) fun k => {pat b k}
  have hpat_step (b : Bool) (k : ℕ) : pat b (k + 1) = !(pat b k) := by
    have hpar : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
    by_cases h : k % 2 = 0 <;> simp [pat, h, hpar]
  have hmem (u : ℕ → Bool) (b : Bool) :
      u ∈ cyl b ↔ u 0 = b ∧ ∀ k < m, u (k + 1) = !(u k) := by
    simp only [cyl, Set.mem_pi, mem_coe, mem_range, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨by simpa [pat] using h 0 m.zero_lt_succ, fun k hk => ?_⟩
      rw [h (k + 1) (by omega), h k (by omega), hpat_step]
    · rintro ⟨h0, halt⟩ k hk
      induction k with
      | zero => simpa [pat] using h0
      | succ k ih => rw [halt k (by omega), ih (by omega), hpat_step]
  have hunion : {u : ℕ → Bool | ∀ k < m, u (k + 1) = !(u k)} = cyl false ∪ cyl true := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, hmem]
    cases u 0 <;> simp
  have hdisj : Disjoint (cyl false) (cyl true) := Set.disjoint_left.mpr fun u h0 h1 => by
    obtain ⟨hf, _⟩ := (hmem u false).mp h0
    obtain ⟨ht, _⟩ := (hmem u true).mp h1
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hcyl (b : Bool) : Measure.infinitePi (fun _ : ℕ => fairCoin) (cyl b) =
      (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp [fairCoin_singleton]
  have hm_true : MeasurableSet (cyl true) :=
    MeasurableSet.pi (range (m + 1)).countable_toSet fun _ _ => MeasurableSet.of_discrete
  rw [hunion, measure_union hdisj hm_true, hcyl false, hcyl true, pow_succ, ← mul_two,
    mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private theorem lintegral_threeStateMono_eq_three :
    ∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) = 3 := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  let P := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have hlaw (i : ℕ) : HasLaw (fun u : ℕ → Bool => u i) fairCoin P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  rw [← lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime
    Measurable.of_discrete (iIndepFun_eval_infinitePi _) hlaw,
    lintegral_enat_eq_tsum P fun t =>
      (measurable_forwardCoalescenceTime Measurable.of_discrete)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞)))]
  let g (t : ℕ) : ℝ≥0∞ := P {u | (t : ℕ∞) < forwardCoalescenceTime threeStateMono u}
  have h0 : g 0 = 1 := by
    have hset : {u | (0 : ℕ∞) < forwardCoalescenceTime threeStateMono u} = Set.univ := by
      ext u
      simp [pos_iff_ne_zero, not_subsingleton (Fin 3)]
    simp only [g, Nat.cast_zero, hset, measure_univ]
  have htail : ∑' m : ℕ, g (m + 1) = 2 := by
    have hterm (m : ℕ) : g (m + 1) = (1 / 2 : ℝ≥0∞) ^ m := by
      simpa only [g, lt_forwardCoalescenceTime_threeStateMono_iff] using infinitePi_fairCoin_alt m
    simp_rw [hterm, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
      ENNReal.sub_eq_of_eq_add (by simp) (ENNReal.add_halves 1).symm
    rw [hsub, one_div, inv_inv]
  have hsum : HasSum g (g 0 + ∑' m : ℕ, g (m + 1)) :=
    (CompleteLattice.summable (α := ℝ≥0∞) (f := fun m => g (m + 1))).hasSum.zero_add
  change ∑' t : ℕ, g t = 3
  rw [hsum.tsum_eq, h0, htail]
  norm_num

private theorem threeStateKernel_tvBetweenStarts_two_le :
    threeStateKernel.tvBetweenStarts 2 ≤ Real.exp (-1) := by
  have : IsMarkovKernel threeStateKernel := threeStateKernel_isMarkov
  have h2 : threeStateKernel.tvBetweenStarts 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [mul_one, threeStateKernel_tvBetweenStarts_one] using
      Kernel.tvBetweenStarts_mul_le (κ := threeStateKernel) (t := 1) 2
  have hinv : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr
      (by linarith [Real.exp_one_lt_three])
  linarith

/-- **Edge check (`t = 0` / one-state space):** on `PUnit`, `κ.tvBetweenStarts 0 = 0 ≤ exp (-1)`
and `Order.height (⊤ : PUnit) = 0`, and both sides of `lintegral_backwardCoalescenceTime_le` equal
`0`. -/
example (κ : Kernel PUnit PUnit) [IsMarkovKernel κ] :
    κ.tvBetweenStarts 0 ≤ Real.exp (-1) ∧
    (Order.height (⊤ : PUnit)).toNat = 0 ∧
    ∫⁻ u, (backwardCoalescenceTime (fun (_ : PUnit) (_ : Bool) => PUnit.unit) u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) =
    (0 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : PUnit)).toNat : ℝ) +
      Real.exp 1 / (Real.exp 1 - 1)) := by
  refine ⟨by rw [Kernel.tvBetweenStarts_of_subsingleton]; exact (Real.exp_pos _).le, ?_, ?_⟩
  · have hle : Order.height (⊤ : PUnit) ≤ 0 :=
      Order.height_le fun p _ => by
        have hlt : p.length < Fintype.card PUnit := p.length_lt_card
        simp only [Fintype.card_punit, Nat.lt_one_iff] at hlt
        simp [hlt]
    rw [nonpos_iff_eq_zero.mp hle]
    rfl
  · simp [backwardCoalescenceTime_eq_zero_iff.mpr inferInstance]

/-- **Concrete check (3-state monotone walk at `t = 2`):** for `threeStateMono` on `Fin 3`,
`ℓ = 2`, `E T = 3`, `κ.tvBetweenStarts 2 ≤ 1 / 4 ≤ exp (-1)`, and
`lintegral_backwardCoalescenceTime_le` gives `3 ≤ 2 * (log 2 + e / (e - 1))`. -/
example :
    ∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ => fairCoin) = 3 ∧
    (3 : ℝ≥0∞) ≤ (2 : ℕ) * ENNReal.ofReal (Real.log 2 + Real.exp 1 / (Real.exp 1 - 1)) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  let P := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have hlaw (i : ℕ) : HasLaw (fun u : ℕ → Bool => u i) fairCoin P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hbound := lintegral_backwardCoalescenceTime_le (P := P) (U := fun i u => u i)
    (ρ := fairCoin) (κ := threeStateKernel) Measurable.of_discrete monotone_threeStateMono
    (iIndepFun_eval_infinitePi _) hlaw (fun _ => rfl) threeStateKernel_tvBetweenStarts_two_le
  refine ⟨lintegral_threeStateMono_eq_three, ?_⟩
  rw [← lintegral_threeStateMono_eq_three]
  simpa only [P, height_top_fin3, Nat.cast_ofNat] using hbound

/-- **Sharpness check (necessity of `κ.tvBetweenStarts t ≤ exp (-1)`):** for the monotone 3-state
walk at `t = 1`, `κ.tvBetweenStarts 1 = 1 / 2 > exp (-1)`, all other hypotheses of
`lintegral_backwardCoalescenceTime_le` hold, and the bound fails because
`log 2 + e / (e - 1) < 3 = E T`. -/
example :
    Real.exp (-1) < threeStateKernel.tvBetweenStarts 1 ∧
    ¬ (∫⁻ u, (backwardCoalescenceTime threeStateMono u : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≤
      (1 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : Fin 3)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1))) := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  refine ⟨?_, ?_⟩
  · rw [threeStateKernel_tvBetweenStarts_one, Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  · rw [lintegral_threeStateMono_eq_three, height_top_fin3, Nat.cast_one, one_mul]
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) he2
    have hfrac : Real.exp 1 / (Real.exp 1 - 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hlt : Real.log (2 : ℕ) + Real.exp 1 / (Real.exp 1 - 1) < 3 := by
      norm_num
      linarith
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt |>.trans_eq
      (by norm_num))

/-- **Sharpness check (necessity of monotonicity):** `threeStatePerm` represents the exact same
kernel `threeStateKernel`, which satisfies `κ.tvBetweenStarts 2 ≤ exp (-1)`, yet every composition
is a permutation so `T = ⊤` everywhere and `E T = ⊤`, violating the finite upper bound at
`t = 2`. -/
example :
    (∀ x, fairCoin.map (threeStatePerm x) = threeStateKernel x) ∧
    threeStateKernel.tvBetweenStarts 2 ≤ Real.exp (-1) ∧
    ¬ (∫⁻ u, (backwardCoalescenceTime threeStatePerm u : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => fairCoin) ≤
      (2 : ℕ) * ENNReal.ofReal (Real.log ((Order.height (⊤ : Fin 3)).toNat : ℝ) +
        Real.exp 1 / (Real.exp 1 - 1))) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  refine ⟨map_threeStatePerm_eq_kernel, threeStateKernel_tvBetweenStarts_two_le, ?_⟩
  have hinj (u : ℕ → Bool) (t : ℕ) : Function.Injective (backwardMap threeStatePerm u t) := by
    induction t with
    | zero =>
      rw [backwardMap_zero]
      exact Function.injective_id
    | succ t ih =>
      rw [funext (backwardMap_succ _ _ t)]
      exact ih.comp (threeStatePerm_injective (u t))
  have htop (u : ℕ → Bool) : backwardCoalescenceTime threeStatePerm u = ⊤ :=
    backwardCoalescenceTime_eq_top_iff.mpr fun t h =>
      (by decide : (0 : Fin 3) ≠ 1) (hinj u t (h 0 1))
  simp only [htop, ENat.toENNReal_top, lintegral_const, measure_univ, mul_one]
  exact not_le_of_gt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)

end Examples

end TauCeti.Probability
