/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecificLimits.CappedGeometricSeries
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Mean coalescence time for monotone coupling from the past

Let `S` be a finite partial order with least element `⊥` and greatest element `⊤`, and let
`f : S → ξ → S` be a monotone random mapping representation of a Markov kernel `κ`, driven by
independent noise `U` with a common law `ρ`. By monotonicity, the backward composition `F_t` is
constant if and only if its extreme trajectories `F_t ⊥` and `F_t ⊤` agree, so the tail of the
backward coalescence time `T` satisfies `P (t < T) ≤ ℓ · κ.tvBetweenStarts t`, where
`ℓ = (Order.height (⊤ : S)).toNat` is the length of the longest strict chain in `S`.

Whenever `κ.tvBetweenStarts t ≤ r` with `r < 1`, submultiplicativity and monotonicity of the
distance between starts give `P (i < T) ≤ min 1 (ℓ · r ^ (i / t))` for every `i`.
For positive `t`, grouping the tail sum `E T = ∑' i, P (i < T)` into blocks of length `t`
and bounding the series `∑' k, min 1 (ℓ · r ^ k)` by `log ℓ / log r⁻¹ + 1 / (1 - r)` yields

```text
E T ≤ t · (log ℓ / log r⁻¹ + 1 / (1 - r)).
```

At `r = exp (-1)` this gives an integer-step refinement of Propp and Wilson's estimate

```text
E T ≤ t · (log ℓ + e / (e - 1)) ≤ 2 t (1 + log ℓ).
```

With a finite reference measure, `κ.mixingTime π (1 / 4) ≤ t` allows `r = 1 / 2`, so
it yields `E T ≤ t · (logb 2 ℓ + 2)`. Because the backward and forward coalescence times have the
same law on a countable state space, the same bounds hold for the forward coalescence time.

## Main statements

* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le`:
  the general contraction-factor bound under `κ.tvBetweenStarts t ≤ r < 1`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le`: the integer-step refinement
  `E T ≤ t · (log ℓ + e / (e - 1))` under `κ.tvBetweenStarts t ≤ exp (-1)`.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_two_mul`: Propp and Wilson's
  `2 t (1 + log ℓ)` bound under the same condition.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_of_mixingTime_le`: use
  `r = 2 ε` once the mixing time at tolerance `ε < 1 / 2` has elapsed.
* `TauCeti.Probability.lintegral_backwardCoalescenceTime_le_of_mixingTime_quarter_le`:
  the specialization at `ε = 1 / 4` with constant `logb 2 ℓ + 2`.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223-252, Section 5.1, Lemma 7 and
  the estimates following it.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 25.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TauCeti.Probability

section MeanBound

variable {S ξ Ω : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
  [PartialOrder S] [OrderBot S] [OrderTop S] [MeasurableSpace ξ] [MeasurableSpace Ω]
  {f : S → ξ → S} {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ} {κ : Kernel S S}

/-- For `κ.tvBetweenStarts t ≤ r`, the tail probability at time `i` is at most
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
      ≤ (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts i :=
        measureReal_lt_backwardCoalescenceTime_le_height_mul hmono hf hindep hlaw hrep i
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
      Real.summable_min_one_mul_pow (by rwa [abs_of_nonneg hr0])
    have hnonneg (k : ℕ) : 0 ≤ min (1 : ℝ) ((ℓ : ℝ) * r ^ k) :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hr0 k))
    calc ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P
        ≤ ∑' i : ℕ, P {ω | (i : ℕ∞) < backwardCoalescenceTime f (fun k => U k ω)} :=
          lintegral_enat_le_tsum P _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ (i / t))) :=
          tsum_le_tsum fun i =>
            measure_lt_backwardCoalescenceTime_le_ofReal_min hf hmono hindep hlaw hrep ht i
      _ = (t : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ k)) :=
          ENNReal.tsum_div_eq_mul_tsum htpos fun k => ENNReal.ofReal (min 1 ((ℓ : ℝ) * r ^ k))
      _ = (t : ℝ≥0∞) * ENNReal.ofReal (∑' k : ℕ, min 1 ((ℓ : ℝ) * r ^ k)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
      _ ≤ (t : ℝ≥0∞) * ENNReal.ofReal (Real.log (ℓ : ℝ) / Real.log r⁻¹ + 1 / (1 - r)) := by
          gcongr
          have hmax := Real.tsum_min_one_mul_pow_le (c := ℓ) hr1.le
          have hden : 0 ≤ Real.log r⁻¹ := by
            rcases hr0.eq_or_lt with rfl | h
            · simp
            · exact (Real.log_pos (one_lt_inv_iff₀.mpr ⟨h, hr1⟩)).le
          rwa [max_eq_right (div_nonneg (Real.log_natCast_nonneg ℓ) hden)] at hmax

/-- **Integer-step refinement of Propp and Wilson's bound.** For a monotone random mapping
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
  have hlog := Real.log_natCast_nonneg ℓ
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

/-- A mixing time at any tolerance below one half gives a mean bound with contraction
factor `2 * ε`. The finite reference measure need not be invariant. -/
theorem lintegral_backwardCoalescenceTime_le_of_mixingTime_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {t : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (ht : κ.mixingTime π ε ≤ t) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) / Real.log (2 * ε)⁻¹ +
        1 / (1 - 2 * ε)) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  have htv := Kernel.tvBetweenStarts_le_two_mul_tvToStationary (κ := κ) (π := π) (t := t)
  have hmix : κ.tvToStationary π t ≤ ε := Kernel.mixingTime_le_iff.mp ht
  exact lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le hf hmono hindep hlaw hrep
    (r := 2 * ε) (by linarith) (by linarith)

/-- **Mean coalescence time bound from the mixing time `t_mix(1 / 4)`.** For a monotone random
mapping representation `f` of `κ` on a finite partial order with `⊥` and `⊤`, and any finite
reference measure `π`, if `κ.mixingTime π (1 / 4) ≤ t`, then `E T ≤ t · (logb 2 ℓ + 2)`. -/
theorem lintegral_backwardCoalescenceTime_le_of_mixingTime_quarter_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {t : ℕ} (ht : κ.mixingTime π (1 / 4) ≤ t) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.logb 2 ((Order.height (⊤ : S)).toNat : ℝ) + 2) := by
  have h := lintegral_backwardCoalescenceTime_le_of_mixingTime_le hf hmono hindep hlaw hrep
    π (by norm_num : (1 / 4 : ℝ) < 1 / 2) ht
  rw [Real.logb]
  norm_num at h ⊢
  exact h

/-- The contraction-factor estimate also bounds the forward coalescence time. -/
theorem lintegral_forwardCoalescenceTime_le_of_tvBetweenStarts_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {t : ℕ} {r : ℝ} (hr1 : r < 1) (ht : κ.tvBetweenStarts t ≤ r) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) / Real.log r⁻¹ +
        1 / (1 - r)) := by
  rw [lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime hf hindep hlaw]
  exact lintegral_backwardCoalescenceTime_le_of_tvBetweenStarts_le hf hmono hindep hlaw hrep hr1 ht

/-- **Integer-step refinement** for the forward coalescence time: under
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

/-- Forward mean bound at mixing tolerance `ε < 1 / 2`. -/
theorem lintegral_forwardCoalescenceTime_le_of_mixingTime_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {t : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (ht : κ.mixingTime π ε ≤ t) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.log ((Order.height (⊤ : S)).toNat : ℝ) / Real.log (2 * ε)⁻¹ +
        1 / (1 - 2 * ε)) := by
  rw [lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime hf hindep hlaw]
  exact lintegral_backwardCoalescenceTime_le_of_mixingTime_le hf hmono hindep hlaw hrep π hε ht

/-- Forward mean bound at mixing tolerance one quarter. -/
theorem lintegral_forwardCoalescenceTime_le_of_mixingTime_quarter_le
    (hf : Measurable (uncurry f)) (hmono : ∀ v, Monotone fun x => f x v)
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {t : ℕ} (ht : κ.mixingTime π (1 / 4) ≤ t) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P ≤
      t * ENNReal.ofReal (Real.logb 2 ((Order.height (⊤ : S)).toNat : ℝ) + 2) := by
  rw [lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime hf hindep hlaw]
  exact lintegral_backwardCoalescenceTime_le_of_mixingTime_quarter_le hf hmono hindep hlaw hrep π ht

end MeanBound

end TauCeti.Probability
