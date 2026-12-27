/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi.SubmultiplicativeTail
import TauCeti.Probability.Independence.Basic

/-!
# Randomized tail bounds for independent backward coalescence times

For an update `f : S → ξ → S` and independent identically distributed noise sequences
`k ↦ U (i, k)` (`i : Fin (m + 1)`), let `T_i = backwardCoalescenceTime f (fun k => U (i, k) ω)` be
the backward coalescence time of row `i`. No monotonicity and no Markov kernel representation are
assumed; the only measurability assumption is that `backwardCoalescenceTime f` is almost everywhere
measurable under the product law `Measure.infinitePi (fun _ : ℕ => ρ)` (which holds automatically
via `TauCeti.Probability.measurable_backwardCoalescenceTime` on any countable state space with
measurable singletons and jointly measurable `f`).

Because the backward composition `F_{s + t}` is constant as soon as either its first `s` maps or
its remaining `t` maps compose to a constant map, the common law `ν` of the coalescence times `T_i`
on `ℕ∞` has a submultiplicative tail: `ν {x | s + t < x} ≤ ν {x | s < x} * ν {x | t < x}`.
Combining submultiplicativity with the finite-product randomized tail bounds in
`TauCeti.MeasureTheory.Constructions.Pi.SubmultiplicativeTail` yields Propp and Wilson's randomized
tail bounds:

* `P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / (j + m).choose j` for every `j : ℕ`,
* `P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m`.

Here products, maxima, and sums are taken in `ℕ∞`, with the empty maximum equal to `0` and the
empty sum equal to `0`.

## Main statements

* `TauCeti.Probability.measure_mul_sup_lt_backwardCoalescenceTime_le`,
  `TauCeti.Probability.measureReal_mul_sup_lt_backwardCoalescenceTime_le`: Propp and Wilson's
  randomized maximum tail bound `P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / C(j + m, j)` in `ℝ≥0∞` and `ℝ`.
* `TauCeti.Probability.measure_sum_lt_backwardCoalescenceTime_le`,
  `TauCeti.Probability.measureReal_sum_lt_backwardCoalescenceTime_le`: Propp and Wilson's
  randomized sum tail bound `P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m` in `ℝ≥0∞` and `ℝ`.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252, Section 5.1, Theorems 6
  and 8 and the estimates following Lemma 7.
-/

public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Randomized tail bounds for independent backward coalescence times -/

section CoalescenceTail

/-- The pushforward law of `backwardCoalescenceTime f` under the product of copies of `ρ` has a
submultiplicative upper tail. -/
private theorem submultiplicative_map_backwardCoalescenceTime {S ξ : Type*} [MeasurableSpace ξ]
    {f : S → ξ → S} {ρ : Measure ξ} :
    Submultiplicative fun s : ℕ =>
      (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f) {x | (s : ℕ∞) < x} := by
  intro s t
  dsimp only
  by_cases hρ : IsProbabilityMeasure ρ
  · by_cases hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ)
    · have hind : iIndepFun (fun k (u : ℕ → ξ) => u k) (Measure.infinitePi fun _ : ℕ => ρ) :=
        iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id
      have hlaw (k : ℕ) :
          HasLaw (fun u : ℕ → ξ => u k) ρ (Measure.infinitePi fun _ : ℕ => ρ) :=
        ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
      rw [Measure.map_apply_of_aemeasurable hTm .of_discrete,
        Measure.map_apply_of_aemeasurable hTm .of_discrete,
        Measure.map_apply_of_aemeasurable hTm .of_discrete]
      exact measure_lt_backwardCoalescenceTime_add_le hind hlaw s t
        (hTm.nullMeasurable (.of_discrete : MeasurableSet (Set.Ioi (s : ℕ∞))))
        (hTm.nullMeasurable (.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞))))
    · have hne : (Measure.infinitePi fun _ : ℕ => ρ) ≠ 0 := IsProbabilityMeasure.ne_zero _
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hTm hne]
      by_cases hst : ((s + t : ℕ) : ℕ∞) < Classical.ofNonempty
      · have hs : (s : ℕ∞) < Classical.ofNonempty :=
          (ENat.natCast_le_natCast.mpr (Nat.le_add_right s t)).trans_lt hst
        have ht : (t : ℕ∞) < Classical.ofNonempty :=
          (ENat.natCast_le_natCast.mpr (Nat.le_add_left t s)).trans_lt hst
        simp only [Measure.dirac_apply' _ .of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
          Pi.one_apply, hst, hs, ht, ite_true, mul_one, le_rfl]
      · simp only [Measure.dirac_apply' _ .of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
          hst, ite_false, zero_le]
  · have hzero : (Measure.infinitePi fun _ : ℕ => ρ) = 0 := by
      rw [Measure.infinitePi, dite_eq_right fun h => hρ (h 0)]
    simp [hzero]

variable {S ξ Ω : Type*} [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {m : ℕ} {U : Fin (m + 1) × ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- The backward coalescence times of `m + 1` independent i.i.d. noise rows have the finite product
law `Measure.pi (fun _ => ν)`, where `ν` is the law of a single backward coalescence time. -/
private theorem hasLaw_pi_backwardCoalescenceTime
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    HasLaw (fun ω (i : Fin (m + 1)) => backwardCoalescenceTime f (fun k => U (i, k) ω))
      (Measure.pi fun _ : Fin (m + 1) =>
        (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) P := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  let μ : Measure (ℕ → ξ) := Measure.infinitePi fun _ : ℕ => ρ
  have hU : AEMeasurable (fun ω p => U p ω) P :=
    aemeasurable_pi_iff.mpr fun p => (hlaw p).aemeasurable
  have hrows : HasLaw (fun ω (i : Fin (m + 1)) (k : ℕ) => U (i, k) ω)
      (Measure.pi fun _ : Fin (m + 1) => μ) P := by
    have hcurry : HasLaw (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ ∘ fun ω p => U p ω)
        ((Measure.infinitePi fun _ : Fin (m + 1) × ℕ => ρ).map
          (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ)) P :=
      (hasLaw_map (MeasurableEquiv.measurable _).aemeasurable).comp
        (hindep.hasLaw_infinitePi hlaw hU)
    have hmap : (Measure.infinitePi fun _ : Fin (m + 1) × ℕ => ρ).map
        (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ) = Measure.pi fun _ : Fin (m + 1) => μ := by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin (m + 1)) (_ : ℕ) => ρ)
    rwa [hmap] at hcurry
  have hT : HasLaw (fun (x : Fin (m + 1) → ℕ → ξ) i => backwardCoalescenceTime f (x i))
      (Measure.pi fun _ : Fin (m + 1) => μ.map (backwardCoalescenceTime f))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    ⟨aemeasurable_pi_iff.mpr fun i =>
        hTm.comp_quasiMeasurePreserving
          (measurePreserving_eval (fun _ : Fin (m + 1) => μ) i).quasiMeasurePreserving,
      Measure.pi_map_pi fun _ => hTm⟩
  exact hT.fun_comp hrows

/-- **Propp and Wilson's randomized maximum tail bound (in `ℝ≥0∞`).** If `T₀, T₁, …, T_m` are the
backward coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence
time is almost everywhere measurable under the product noise law, then
`P(T₀ > j · max(T₁, …, T_m)) ≤ ((j + m).choose j)⁻¹` for every `j : ℕ`. -/
theorem measure_mul_sup_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤
      ((j + m).choose j : ℝ≥0∞)⁻¹ := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  have hpi := hasLaw_pi_backwardCoalescenceTime hTm hindep hlaw
  have : IsProbabilityMeasure
      ((Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) :=
    (Measure.isProbabilityMeasure_map_iff hTm).mpr inferInstance
  have hset : {y : Fin (m + 1) → ℕ∞ |
      (j : ℕ∞) * Finset.univ.sup (fun i : Fin m => y i.succ) < y 0} =
      {y : Fin (m + 1) → ℕ∞ | (j : ℕ∞) * (Finset.univ.erase 0).sup y < y 0} := by
    have herase : Finset.univ.erase (0 : Fin (m + 1)) = Finset.univ.map (Fin.succEmb m) := by
      ext i
      simp [Fin.exists_succ_eq]
    ext y
    simp only [Set.mem_ofPred_eq, herase, Finset.sup_map]
    rfl
  rw [hpi.measure_eq
      (p := fun y : Fin (m + 1) → ℕ∞ =>
        (j : ℕ∞) * Finset.univ.sup (fun i : Fin m => y i.succ) < y 0)
      (Set.to_countable _).measurableSet, hset]
  simpa using measure_pi_mul_sup_lt_le_of_submultiplicative _
    submultiplicative_map_backwardCoalescenceTime (0 : Fin (m + 1)) j

/-- **Propp and Wilson's randomized maximum tail bound.** If `T₀, T₁, …, T_m` are the backward
coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence time is
almost everywhere measurable under the product noise law, then
`P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / (j + m).choose j` for every `j : ℕ`. On a countable state space
with measurable singletons and jointly measurable `f`, `hTm` is discharged by
`TauCeti.Probability.measurable_backwardCoalescenceTime`. -/
theorem measureReal_mul_sup_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤
      1 / ((j + m).choose j : ℝ) := by
  have hpos : ((j + m).choose j : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right j m)).ne'
  rw [measureReal_def, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpos)
    (measure_mul_sup_lt_backwardCoalescenceTime_le hTm hindep hlaw j)

/-- **Propp and Wilson's randomized sum tail bound (in `ℝ≥0∞`).** If `T₀, T₁, …, T_m` are the
backward coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence
time is almost everywhere measurable under the product noise law, then
`P(T₀ > T₁ + ⋯ + T_m) ≤ (2⁻¹) ^ m`. -/
theorem measure_sum_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    P {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  have hpi := hasLaw_pi_backwardCoalescenceTime hTm hindep hlaw
  have : IsProbabilityMeasure
      ((Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) :=
    (Measure.isProbabilityMeasure_map_iff hTm).mpr inferInstance
  have hset : {y : Fin (m + 1) → ℕ∞ | ∑ i : Fin m, y i.succ < y 0} =
      {y : Fin (m + 1) → ℕ∞ | ∑ i ∈ Finset.univ.erase 0, y i < y 0} := by
    have herase : Finset.univ.erase (0 : Fin (m + 1)) = Finset.univ.map (Fin.succEmb m) := by
      ext i
      simp [Fin.exists_succ_eq]
    ext y
    simp only [Set.mem_ofPred_eq, herase, Finset.sum_map]
    rfl
  rw [hpi.measure_eq (p := fun y : Fin (m + 1) → ℕ∞ => ∑ i : Fin m, y i.succ < y 0)
    (Set.to_countable _).measurableSet, hset]
  simpa using measure_pi_sum_lt_le_of_submultiplicative _
    submultiplicative_map_backwardCoalescenceTime (0 : Fin (m + 1))

/-- **Propp and Wilson's randomized sum tail bound.** If `T₀, T₁, …, T_m` are the backward
coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence time is
almost everywhere measurable under the product noise law, then
`P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m`. On a countable state space with measurable singletons and
jointly measurable `f`, `hTm` is discharged by
`TauCeti.Probability.measurable_backwardCoalescenceTime`. -/
theorem measureReal_sum_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    P.real {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (1 / 2 : ℝ) ^ m := by
  have hne : (2 : ℝ≥0∞)⁻¹ ^ m ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  have hrhs : (1 / 2 : ℝ) ^ m = ((2 : ℝ≥0∞)⁻¹ ^ m).toReal := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [measureReal_def, hrhs]
  exact ENNReal.toReal_mono hne (measure_sum_lt_backwardCoalescenceTime_le hTm hindep hlaw)

end CoalescenceTail

/-! ### Checks and sharpness examples -/

section Checks

/-- On a countable state space with measurable singletons, a jointly measurable update immediately
satisfies the measurability hypothesis of both randomized tail bounds. -/
example {S ξ Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S} (hf : Measurable (uncurry f))
    {m : ℕ} {U : Fin (m + 1) × ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P)
    {ρ : Measure ξ} (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ 1 / ((j + m).choose j : ℝ) ∧
    P.real {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (1 / 2 : ℝ) ^ m :=
  ⟨measureReal_mul_sup_lt_backwardCoalescenceTime_le
      (measurable_backwardCoalescenceTime hf).aemeasurable hindep hlaw j,
    measureReal_sum_lt_backwardCoalescenceTime_le
      (measurable_backwardCoalescenceTime hf).aemeasurable hindep hlaw⟩

/-- **Boundary cases for a permutation update (`T_i = ⊤`).** On `Bool` with `f x _ = !x`, every
backward composition is a bijection, so `T_i = ⊤` for every noise sequence. When `j = 0` and
`m = 1`, `0 * ⊤ = 0 < ⊤` so the event is the whole space and attains `1 / C(1, 0) = 1`; when
`j ≥ 1` and `m = 1`, `j * ⊤ = ⊤` so the event is empty; when `m = 0`, the empty maximum and empty
sum are both `0 < ⊤`, attaining `1 / C(j, j) = 1` and `(1 / 2) ^ 0 = 1`. -/
example (j : ℕ) :
    let f : Bool → Unit → Bool := fun x _ => !x
    let P : Measure Unit := Measure.dirac ()
    let U1 : Fin 2 × ℕ → Unit → Unit := fun _ _ => ()
    let U0 : Fin 1 × ℕ → Unit → Unit := fun _ _ => ()
    (j = 0 → P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime f (fun k => U1 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U1 (0, k) ω)} = 1 / ((j + 1).choose j : ℝ)) ∧
    (0 < j → P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime f (fun k => U1 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U1 (0, k) ω)} = 0) ∧
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 0 =>
        backwardCoalescenceTime f (fun k => U0 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U0 (0, k) ω)} = 1 / ((j + 0).choose j : ℝ) ∧
    P.real {ω | ∑ i : Fin 0, backwardCoalescenceTime f (fun k => U0 (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U0 (0, k) ω)} = (1 / 2 : ℝ) ^ 0 := by
  intro f P U1 U0
  have hT (u : ℕ → Unit) : backwardCoalescenceTime f u = ⊤ :=
    backwardCoalescenceTime_eq_top_of_injective (fun _ => Bool.involutive_not.injective) u
  refine ⟨?_, ?_, by simp [hT, P], by simp [hT, P]⟩
  · rintro rfl
    simp [hT, P]
  · intro hj
    have hne : (j : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    simp [hT, ENat.mul_top hne, P]

/-- **Strict inequality `<` cannot be weakened to `≤`.** For the constant update `f _ _ = false` on
`Bool`, every `T_i = 1`, so `P(T₀ ≥ T₁) = 1 > 1 / 2 = 1 / C(1 + 1, 1)`. -/
example :
    let f : Bool → Unit → Bool := fun _ _ => false
    let P : Measure Unit := Measure.dirac ()
    let U : Fin 2 × ℕ → Unit → Unit := fun _ _ => ()
    (1 / 2 : ℝ) < P.real {ω | backwardCoalescenceTime f (fun k => U (1, k) ω) ≤
      backwardCoalescenceTime f (fun k => U (0, k) ω)} := by
  intro f P U
  have hT (u : ℕ → Unit) : backwardCoalescenceTime f u = 1 := by
    rw [← Nat.cast_one, backwardCoalescenceTime_eq_natCast_iff]
    refine ⟨fun x y => by simp [f], fun s hs => ?_⟩
    obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
    exact fun h => Bool.false_ne_true (by simpa [backwardMap_zero] using h false true)
  simp only [hT, le_refl, Set.ofPred_true, P, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- Reset-or-identity update on `Bool`: `true` resets every state to `false`, `false` fixes all
states. -/
private def resetUpdate (x v : Bool) : Bool := if v then false else x

/-- `resetUpdate` coalesces in one step on the all-`true` noise. -/
private theorem backwardCoalescenceTime_resetUpdate_true :
    backwardCoalescenceTime resetUpdate (fun _ => true) = 1 := by
  rw [← Nat.cast_one, backwardCoalescenceTime_eq_natCast_iff]
  refine ⟨fun _ _ => by simp [resetUpdate], fun s hs => ?_⟩
  obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
  exact fun h => Bool.false_ne_true (by simpa [backwardMap_zero] using h false true)

/-- `resetUpdate` never coalesces on the all-`false` noise. -/
private theorem backwardCoalescenceTime_resetUpdate_false :
    backwardCoalescenceTime resetUpdate (fun _ => false) = ⊤ := by
  rw [backwardCoalescenceTime_eq_top_iff]
  intro t h
  have hid : ∀ t x, backwardMap resetUpdate (fun _ => false) t x = x := by
    intro t
    induction t with
    | zero => intro _; simp [backwardMap_zero]
    | succ t ih => intro x; rw [backwardMap_succ]; exact ih x
  exact Bool.false_ne_true (by simpa [hid] using h false true)

/-- **Necessity of almost everywhere measurability (`hTm`).** Equipping `ξ = Bool` with the
indiscrete σ-algebra `⊥` and `ρ = (Measure.dirac true).trim bot_le`, the coordinate family on
`Measure.infinitePi (fun _ : Fin 2 × ℕ => ρ)` is i.i.d. with law `ρ`, yet for `resetUpdate`
the event `{ω | T₁ ω < T₀ ω}` is nonempty and hence has outer probability `1 > 1 / 2`. -/
example :
    ∃ (mξ : MeasurableSpace Bool) (ρ : @Measure Bool mξ)
      (P : @Measure ((Fin 2 × ℕ) → Bool) (@MeasurableSpace.pi _ _ fun _ => mξ)),
      let _ := mξ
      iIndepFun (fun i (ω : (Fin 2 × ℕ) → Bool) => ω i) P ∧
      (∀ i, HasLaw (fun ω : (Fin 2 × ℕ) → Bool => ω i) ρ P) ∧
      (1 / 2 : ℝ) < P.real {ω |
        backwardCoalescenceTime resetUpdate (fun k => ω (1, k)) <
        backwardCoalescenceTime resetUpdate (fun k => ω (0, k))} := by
  let _ : MeasurableSpace Bool := ⊥
  let ρ : @Measure Bool ⊥ :=
    (@Measure.dirac Bool ⊤ true).trim (bot_le : ⊥ ≤ (⊤ : MeasurableSpace Bool))
  have hρ : IsProbabilityMeasure ρ :=
    ⟨by rw [trim_measurableSet_eq (bot_le : ⊥ ≤ (⊤ : MeasurableSpace Bool)) MeasurableSet.univ,
      measure_univ]⟩
  let P : Measure ((Fin 2 × ℕ) → Bool) := Measure.infinitePi fun _ => ρ
  refine ⟨⊥, ρ, P, iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id,
    fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩, ?_⟩
  let E : Set ((Fin 2 × ℕ) → Bool) :=
    {ω | backwardCoalescenceTime resetUpdate (fun k => ω (1, k)) <
      backwardCoalescenceTime resetUpdate (fun k => ω (0, k))}
  have hne : E.Nonempty := ⟨fun p => p.fst == 1, by
    simp [E, backwardCoalescenceTime_resetUpdate_true, backwardCoalescenceTime_resetUpdate_false]⟩
  have hbot : (MeasurableSpace.pi : MeasurableSpace ((Fin 2 × ℕ) → Bool)) = ⊥ := by
    change (⨆ a : Fin 2 × ℕ, MeasurableSpace.comap (fun b : (Fin 2 × ℕ) → Bool => b a) ⊥) = ⊥
    simp
  have hP1 : P E = 1 := by
    rw [← measure_toMeasurable E]
    have hm : MeasurableSet[⊥] (toMeasurable P E) := hbot ▸ measurableSet_toMeasurable P E
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h0 | hu
    · obtain ⟨ω, hω⟩ := hne
      have hmem : ω ∈ (∅ : Set ((Fin 2 × ℕ) → Bool)) := h0 ▸ subset_toMeasurable P E hω
      exact hmem.elim
    · rw [hu, measure_univ]
  rw [measureReal_def, hP1, ENNReal.toReal_one]
  norm_num

/-- **Necessity of independence (`hindep`).** Taking `U (0, _) = Prod.fst` and
`U (1, _) = Prod.snd` on `Bool × Bool` with independent fair coins makes every `U p` have the
same fair-coin law `ρ` and makes row `0` independent of row `1`, while breaking independence
within each row; for `resetUpdate` and `j = 4`,
`P(T₀ > 4 · T₁) = 1 / 4 > 1 / 5 = 1 / C(4 + 1, 4)`. -/
example :
    let ρ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
    let P : Measure (Bool × Bool) := ρ.prod ρ
    let U : Fin 2 × ℕ → Bool × Bool → Bool := fun p ω => if p.fst = 0 then ω.fst else ω.snd
    (∀ p, HasLaw (U p) ρ P) ∧
    (1 / ((4 + 1).choose 4 : ℝ)) < P.real {ω |
      (4 : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime resetUpdate (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} := by
  intro ρ P U
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  constructor
  · intro ⟨i, k⟩
    by_cases hi : i = 0
    · simpa [U, hi] using (MeasureTheory.measurePreserving_fst (μ := ρ) (ν := ρ)).hasLaw
    · simpa [U, hi] using (MeasureTheory.measurePreserving_snd (μ := ρ) (ν := ρ)).hasLaw
  · have h4 : (4 : ℕ∞) < ⊤ := ENat.natCast_lt_top 4
    have hset : {ω : Bool × Bool | (4 : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime resetUpdate (fun k => U (i.succ, k) ω)) <
        backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} = {(false, true)} := by
      ext ⟨a, b⟩
      cases a <;> cases b <;>
        simp [U, backwardCoalescenceTime_resetUpdate_true,
          backwardCoalescenceTime_resetUpdate_false, ENat.mul_top, h4]
    rw [hset, ← Set.singleton_prod_singleton, measureReal_prod_prod]
    simp [ρ, measureReal_def]
    norm_num

/-- **Necessity of the common law (`hlaw`).** If row `0` is identically `false` (`T₀ = ⊤`) while
row `1` is identically `true` (`T₁ = 1`), the deterministic family `U` is mutually independent and
the update `resetUpdate` is measurable, yet `P(T₀ > T₁) = 1 > 1 / 2`. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let U : Fin 2 × ℕ → Unit → Bool := fun p _ => p.fst == 1
    iIndepFun U P ∧
    (1 / 2 : ℝ) < P.real {ω |
      backwardCoalescenceTime resetUpdate (fun k => U (1, k) ω) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} := by
  intro P U
  refine ⟨iIndepFun_of_ae_eq_const_outside_subsingleton (s := ∅) Set.subsingleton_empty
    fun p _ => ⟨p.fst == 1, Filter.EventuallyEq.rfl⟩, ?_⟩
  have hset : {ω : Unit | backwardCoalescenceTime resetUpdate (fun k => U (1, k) ω) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} = Set.univ := by
    ext ⟨⟩
    simp [U, backwardCoalescenceTime_resetUpdate_true, backwardCoalescenceTime_resetUpdate_false]
  rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

end Checks

end TauCeti.Probability
