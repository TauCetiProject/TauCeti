/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Process.Filtration.Comap
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Homogeneous Poisson processes relative to a filtration

`TauCeti.Probability.IsFilteredPoissonProcess ℱ α N P` says that the real process `N` is a
homogeneous Poisson process of rate `α` relative to the filtration `ℱ`: it starts at `0` almost
surely, it is adapted to `ℱ`, and for `s ≤ t` the increment `N t - N s` has the Poisson law of
parameter `α * (t - s)` and is independent of `ℱ s`. A Poisson marginal law alone says nothing
about the filtration; the independence clause is what makes stopping and martingale arguments
relative to `ℱ` possible. No path regularity is part of the definition: an arbitrary version of a
Poisson process need not have càdlàg paths.

The rate may be zero, in which case the process vanishes almost surely at every time
(`IsFilteredPoissonProcess.eval_ae_eq_zero`).

## Main declarations

* `TauCeti.Probability.IsFilteredPoissonProcess`: a Poisson process of rate `α` relative to a
  filtration.
* `IsFilteredPoissonProcess.zero`: the zero process is a Poisson process of rate zero.
* `IsFilteredPoissonProcess.hasLaw_eval`, `integral_eval`, `variance_eval`, `memLp_eval`: `N t`
  has the Poisson law of parameter `α * t`, hence every finite moment, mean `α * t` and variance
  `α * t`.
* `IsFilteredPoissonProcess.measureReal_sub_eq_zero`, `measureReal_one_le_sub`,
  `measure_eval_ne_le`, `ae_exists_nat_eq`, `ae_le`: elementary increment probabilities, deviation
  bounds, integer-valuedness, and pairwise almost-sure monotonicity.
* `IsFilteredPoissonProcess.adapted_nat`, `measurable_eval_nat`, `hasLaw_eval_nat`,
  `hasLaw_sub_nat`: adaptedness and native `ℕ`-valued Poisson laws for counting processes whose
  real cast is a filtered Poisson process.
* `IsFilteredPoissonProcess.measureReal_inter_eval_mem` gives the count transition probability
  on a past event with a fixed count.
* `IsFilteredPoissonProcess.indepFun_sub_sub`, `hasIndepIncrements`, `hasIndepIncrements_nat`:
  increments over disjoint intervals are independent.
* `IsFilteredPoissonProcess.identDistrib`: the law of the whole process on the product
  σ-algebra is determined by the rate, whatever the filtration and the sample space.
* `IsFilteredPoissonProcess.of_le`, `natural`, `sup_of_indep`, `ambientNullAugmentation`: the
  property passes to every smaller filtration to which `N` is adapted, in particular to the natural
  filtration, to the enlargement by an independent filtration, and to the augmentation by
  ambient-measurable null sets.
* `IsFilteredPoissonProcess.comp_measurePreserving`: the property passes to the pullback of the
  process and of the filtration along a measure-preserving map, for instance to an enlargement of
  the sample space.
* `IsFilteredPoissonProcess.indep_comap_shift`, `shift`: the future increment process
  `(N (s + u) - N s)_u` is independent of `ℱ s` and is a Poisson process of the same rate for
  its own natural filtration.
* `ProbabilityTheory.HasIndepIncrements.isFilteredPoissonProcess_natural`: conversely, a process
  with independent Poisson increments starting at `0` is a Poisson process relative to its
  natural filtration; `isFilteredPoissonProcess_natural_natCast` is the same statement for the
  real cast of a natural-valued counting process.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `N` is a **homogeneous Poisson process of rate `α` relative to the filtration `ℱ`** under
`P`: it starts at `0` almost surely, it is adapted to `ℱ`, and for `s ≤ t` the increment
`N t - N s` has the law of a Poisson variable of parameter `α * (t - s)` and is independent of
`ℱ s`. -/
structure IsFilteredPoissonProcess (ℱ : Filtration ℝ≥0 mΩ) (α : ℝ≥0) (N : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `N t` is `ℱ t`-measurable. -/
  stronglyAdapted : StronglyAdapted ℱ N
  /-- The process starts at `0` almost surely. -/
  eval_zero_ae_eq_zero : ∀ᵐ ω ∂P, N 0 ω = 0
  /-- The increment `N t - N s` has the Poisson law of parameter `α * (t - s)`. -/
  hasLaw_sub ⦃s t : ℝ≥0⦄ : s ≤ t → HasLaw (N t - N s) Po(ℝ, α * (t - s)) P
  /-- The increment `N t - N s` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (N t - N s) inferInstance) (ℱ s) P

namespace IsFilteredPoissonProcess

variable {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The zero process is a Poisson process of rate zero relative to every filtration. -/
protected theorem zero [IsProbabilityMeasure P] : IsFilteredPoissonProcess ℱ 0 0 P where
  stronglyAdapted _ := stronglyMeasurable_zero
  eval_zero_ae_eq_zero := ae_of_all _ fun _ ↦ rfl
  hasLaw_sub s t _ := by
    rw [zero_mul, poissonMeasure_zero, Measure.map_dirac, Nat.cast_zero]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ sub_zero _)
  indep_sub s t _ := by
    simpa [Pi.zero_def] using indep_bot_left (ℱ s)

/-- A Poisson process relative to `ℱ` is adapted to `ℱ`. -/
theorem adapted (h : IsFilteredPoissonProcess ℱ α N P) : Adapted ℱ N :=
  h.stronglyAdapted.adapted

/-- Each value of a Poisson process is measurable. -/
theorem measurable (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) : Measurable (N t) :=
  (h.adapted t).mono (ℱ.le t) le_rfl

/-- A Poisson process is defined on a probability space. -/
theorem isProbabilityMeasure (h : IsFilteredPoissonProcess ℱ α N P) : IsProbabilityMeasure P :=
  (h.hasLaw_sub (le_refl 0)).isProbabilityMeasure

/-- The value `N t` has the Poisson law of parameter `α * t`. -/
theorem hasLaw_eval (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    HasLaw (N t) Po(ℝ, α * t) P := by
  refine (tsub_zero t ▸ h.hasLaw_sub (zero_le : 0 ≤ t)).congr ?_
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- A Poisson process has finite moments of every finite order. -/
theorem memLp_eval (h : IsFilteredPoissonProcess ℱ α N P) (t p : ℝ≥0) :
    MemLp (N t) p P :=
  (h.hasLaw_eval t).memLp_map_cast_poissonMeasure p

/-- The mean of `N t` is `α * t`. -/
theorem integral_eval (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    ∫ ω, N t ω ∂P = α * t := by
  rw [integral_of_hasLaw_map_cast_poissonMeasure (h.hasLaw_eval t), NNReal.coe_mul]

/-- The variance of `N t` is `α * t`. -/
theorem variance_eval (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    variance (N t) P = α * t := by
  rw [variance_of_hasLaw_map_cast_poissonMeasure (h.hasLaw_eval t), NNReal.coe_mul]

/-- The probability that no event has occurred by time `t` is `exp (-(α * t))`. -/
theorem measureReal_eval_eq_zero (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    P.real {ω | N t ω = 0} = exp (-(α * t)) := by
  rw [(h.hasLaw_eval t).measureReal_eq (measurableSet_singleton (0 : ℝ)),
    Set.ofPred_eq_eq_singleton, ← Nat.cast_zero, measureReal_def,
    Measure.map_natCast_singleton, ← measureReal_def,
    poissonMeasure_real_singleton_zero, NNReal.coe_mul]

/-- The probability that no increment occurs across `[s, t]` is `exp (-(α * (t - s)))`. -/
theorem measureReal_sub_eq_zero (h : IsFilteredPoissonProcess ℱ α N P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    P.real {ω | N t ω - N s ω = 0} = exp (-(α * (t - s) : ℝ)) := by
  simp_rw [← Pi.sub_apply]
  rw [(h.hasLaw_sub hst).measureReal_eq (measurableSet_singleton (0 : ℝ)),
    Set.ofPred_eq_eq_singleton, ← Nat.cast_zero, measureReal_def,
    Measure.map_natCast_singleton, ← measureReal_def,
    poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_sub hst]
  simp

/-- For `s ≤ t`, the increment `N t - N s` is at least `1` with probability
`1 - exp (-(α * (t - s)))`. -/
theorem measureReal_one_le_sub (h : IsFilteredPoissonProcess ℱ α N P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    P.real {ω | 1 ≤ N t ω - N s ω} = 1 - exp (-(α * (t - s) : ℝ)) := by
  -- The floor of the increment is a Poisson variable, positive when the increment is at least `1`.
  have hlaw := (h.hasLaw_sub hst).natFloor_of_map_natCast.measureReal_eq
    (p := fun k ↦ 0 < k) .of_discrete
  rw [poissonMeasure_real_tail_zero] at hlaw
  simpa [Nat.floor_pos, NNReal.coe_sub hst] using hlaw

/-- The measure of the event `{N t ≠ N s}` for `s ≤ t` is bounded by `α * (t - s)`. -/
theorem measure_eval_ne_le (h : IsFilteredPoissonProcess ℱ α N P) {s t : ℝ≥0} (hst : s ≤ t) :
    P {ω | N t ω ≠ N s ω} ≤ (α : ℝ≥0∞) * ((t - s : ℝ≥0) : ℝ≥0∞) := by
  have := h.isProbabilityMeasure
  have hset : {ω | N t ω ≠ N s ω} = {ω | N t ω - N s ω = 0}ᶜ := by
    ext ω
    simp [sub_eq_zero]
  have hmeas : MeasurableSet {ω | N t ω - N s ω = 0} :=
    ((h.measurable t).sub (h.measurable s)) (measurableSet_singleton 0)
  have hreal : P.real {ω | N t ω ≠ N s ω} ≤ (α : ℝ) * ((t - s : ℝ≥0) : ℝ) := by
    rw [hset, probReal_compl_eq_one_sub hmeas, h.measureReal_sub_eq_zero hst]
    push_cast [hst]
    linarith [Real.one_sub_le_exp_neg ((α : ℝ) * ((t : ℝ) - (s : ℝ)))]
  rw [← ofReal_measureReal (measure_ne_top P _)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by simp [ENNReal.ofReal_mul])

/-- A Poisson process of rate zero vanishes almost surely at every time. -/
theorem eval_ae_eq_zero (h : IsFilteredPoissonProcess ℱ 0 N P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, N t ω = 0 := by
  have hlaw := h.hasLaw_eval t
  rw [zero_mul, poissonMeasure_zero, Measure.map_dirac, Nat.cast_zero] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- At each fixed time `t`, `N t` almost surely takes natural-number values. -/
theorem ae_exists_nat_eq (h : IsFilteredPoissonProcess ℱ α N P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, N t ω = n :=
  (h.hasLaw_eval t).ae_exists_nat_eq_of_map_natCast

/-- Between any two fixed times `s ≤ t`, a filtered Poisson process is almost surely nondecreasing.
-/
theorem ae_le (h : IsFilteredPoissonProcess ℱ α N P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, N s ω ≤ N t ω := by
  filter_upwards [(h.hasLaw_sub hst).ae_exists_nat_eq_of_map_natCast] with ω ⟨n, hn⟩
  rw [Pi.sub_apply] at hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A natural-valued process whose real cast is a filtered Poisson process relative to `ℱ` is
adapted to `ℱ`. -/
theorem adapted_nat {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) :
    Adapted ℱ M := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  simpa only [Nat.floor_natCast] using (h.adapted t).nat_floor

/-- Each fixed-time count `M t` of a natural-valued filtered Poisson process is ambient-measurable.
-/
theorem measurable_eval_nat {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (t : ℝ≥0) :
    Measurable (M t) :=
  (h.adapted_nat t).mono (ℱ.le t) le_rfl

/-- The count `M t` has the native Poisson law `Po(α * t)` on `ℕ`. -/
theorem hasLaw_eval_nat {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (t : ℝ≥0) :
    HasLaw (M t) Po(α * t) P := by
  simpa only [Nat.floor_natCast] using (h.hasLaw_eval t).natFloor_of_map_natCast

/-- For any times `s` and `t`, the truncated natural-number increment `M t - M s` has the native
Poisson law `Po(α * (t - s))` (both sides reducing to the point mass at `0` when `t ≤ s`). -/
theorem hasLaw_sub_nat {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ M t ω - M s ω) Po(α * (t - s)) P := by
  rcases le_total s t with hst | hts
  · refine (h.hasLaw_sub hst).natFloor_of_map_natCast.congr ?_
    filter_upwards [h.ae_le hst] with ω hω
    have hle : M s ω ≤ M t ω := Nat.cast_le.mp hω
    simp [← Nat.cast_sub hle]
  · have h0 : Po(α * (t - s)) = Po(α * (s - s)) := by
      rw [tsub_eq_zero_of_le hts, tsub_self]
    rw [h0]
    refine (h.hasLaw_sub (le_rfl : s ≤ s)).natFloor_of_map_natCast.congr ?_
    filter_upwards [h.ae_le hts] with ω hω
    have hle : M t ω ≤ M s ω := Nat.cast_le.mp hω
    simp [Nat.sub_eq_zero_of_le hle]

/-- On a past event where the count is `k`, the future count is distributed as `k` plus
a Poisson increment. The formula also applies to null events. -/
theorem measureReal_inter_eval_mem {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {k : ℕ} (hk : ∀ ω ∈ A, M s ω = k)
    (S : Set ℕ) :
    P.real (A ∩ M t ⁻¹' S) =
      P.real A * (poissonMeasure (α * (t - s))).real {j | k + j ∈ S} := by
  let X := (fun ω ↦ (M t ω : ℝ)) - (fun ω ↦ (M s ω : ℝ))
  let B := (fun x : ℝ ↦ ⌊x + k⌋₊) ⁻¹' S
  have hB : MeasurableSet B := (measurable_id.add_const (k : ℝ)).nat_floor .of_discrete
  have he : A ∩ M t ⁻¹' S = A ∩ X ⁻¹' B := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [X, B, hω, hk ω hω]
    · simp [hω]
  have hi := (Indep_iff _ _ _).mp (h.indep_sub hst).symm A (X ⁻¹' B) hA ⟨B, hB, rfl⟩
  have hmap : P.real (X ⁻¹' B) = (poissonMeasure (α * (t - s))).real {j | k + j ∈ S} := by
    rw [← map_measureReal_apply ((h.measurable t).sub (h.measurable s)) hB,
      (h.hasLaw_sub hst).map_eq, map_measureReal_apply (by fun_prop) hB]
    congr 1
    ext j
    simp [B, ← Nat.cast_add, add_comm j k]
  rw [he, ← hmap]
  simp only [measureReal_def, hi, ENNReal.toReal_mul]

/-- Increments of a Poisson process over intervals `(s, t]` and `(u, v]` with `t ≤ u` are
independent. Only `s ≤ u` and `t ≤ u` are used, so the first interval may also be reversed or
empty. -/
theorem indepFun_sub_sub (h : IsFilteredPoissonProcess ℱ α N P) {s t u v : ℝ≥0}
    (hsu : s ≤ u) (htu : t ≤ u) (huv : u ≤ v) :
    IndepFun (N t - N s) (N v - N u) P :=
  h.adapted.indepFun_sub_sub hsu htu (h.indep_sub huv)

/-- A Poisson process has independent increments. -/
theorem hasIndepIncrements (h : IsFilteredPoissonProcess ℱ α N P) : HasIndepIncrements N P :=
  have := h.isProbabilityMeasure
  h.adapted.hasIndepIncrements h.indep_sub

/-- A natural-valued process whose real cast is a filtered Poisson process has independent
increments. -/
theorem hasIndepIncrements_nat {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) : HasIndepIncrements M P :=
  h.hasIndepIncrements.of_natCast

/-- **The law of a Poisson process is determined by its rate.** Two Poisson processes of the same
rate, relative to arbitrary filtrations and possibly on different sample spaces, have the same law
as processes indexed by `ℝ≥0`, that is, on the product σ-algebra of all time coordinates. No path
regularity is needed. -/
theorem identDistrib {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {𝒢 : Filtration ℝ≥0 mΩ'}
    {M : ℝ≥0 → Ω' → ℝ} {Q : Measure Ω'} (h : IsFilteredPoissonProcess ℱ α N P)
    (hM : IsFilteredPoissonProcess 𝒢 α M Q) :
    IdentDistrib (fun ω t ↦ N t ω) (fun ω t ↦ M t ω) P Q :=
  h.hasIndepIncrements.identDistrib hM.hasIndepIncrements h.measurable hM.measurable
    h.eval_zero_ae_eq_zero hM.eval_zero_ae_eq_zero
    fun _ _ hst ↦ (h.hasLaw_sub hst).identDistrib (hM.hasLaw_sub hst)

/-- A Poisson process relative to `ℱ` is a Poisson process relative to every smaller filtration
to which it is adapted. -/
theorem of_le (h : IsFilteredPoissonProcess ℱ α N P) {𝒢 : Filtration ℝ≥0 mΩ} (h𝒢 : 𝒢 ≤ ℱ)
    (hN : StronglyAdapted 𝒢 N) : IsFilteredPoissonProcess 𝒢 α N P where
  stronglyAdapted := hN
  eval_zero_ae_eq_zero := h.eval_zero_ae_eq_zero
  hasLaw_sub _ _ hst := h.hasLaw_sub hst
  indep_sub s _ hst := indep_of_indep_of_le_right (h.indep_sub hst) (h𝒢 s)

/-- A Poisson process relative to some filtration is a Poisson process relative to its natural
filtration. -/
theorem natural (h : IsFilteredPoissonProcess ℱ α N P)
    (hmeas : ∀ t, StronglyMeasurable (N t)) :
    IsFilteredPoissonProcess (Filtration.natural N hmeas) α N P :=
  h.of_le ((Filtration.natural_le_iff N hmeas ℱ).mpr h.adapted)
    (Filtration.stronglyAdapted_natural hmeas)

/-- A Poisson process relative to `ℱ` is a Poisson process of the same rate relative to the
enlargement `ℱ ⊔ 𝒢` of `ℱ` by a filtration `𝒢` independent of it. -/
theorem sup_of_indep (h : IsFilteredPoissonProcess ℱ α N P)
    {𝒢 : Filtration ℝ≥0 mΩ} (hind : Indep (⨆ t, ℱ t) (⨆ t, 𝒢 t) P) :
    IsFilteredPoissonProcess (ℱ ⊔ 𝒢) α N P where
  stronglyAdapted t := (h.stronglyAdapted t).mono ((le_sup_left : ℱ ≤ ℱ ⊔ 𝒢) t)
  eval_zero_ae_eq_zero := h.eval_zero_ae_eq_zero
  hasLaw_sub _ _ hst := h.hasLaw_sub hst
  indep_sub _ _ hst :=
    have := h.isProbabilityMeasure
    h.adapted.indep_comap_sub_sup hind (h.indep_sub hst)

/-- Adjoining ambient-measurable null events to the filtration preserves the Poisson property,
without completing the ambient measurable space. -/
theorem ambientNullAugmentation (h : IsFilteredPoissonProcess ℱ α N P) :
    IsFilteredPoissonProcess (Filtration.ambientNullAugmentation P ℱ) α N P where
  stronglyAdapted t :=
    (h.stronglyAdapted t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t)
  eval_zero_ae_eq_zero := h.eval_zero_ae_eq_zero
  hasLaw_sub _ _ hst := h.hasLaw_sub hst
  indep_sub _ _ hst := (h.indep_sub hst).ambientNullAugmentation_right

/-- If `N` is a Poisson process relative to `ℱ` and `f` is measure preserving, then `N t ∘ f` is a
Poisson process of the same rate relative to the pullback of `ℱ` along `f`. -/
theorem comp_measurePreserving {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}
    (h : IsFilteredPoissonProcess ℱ α N P) {f : Ω' → Ω} (hf : MeasurePreserving f Q P) :
    IsFilteredPoissonProcess (ℱ.comap hf.measurable) α (fun t ω ↦ N t (f ω)) Q where
  stronglyAdapted t := by
    rw [Filtration.comap_apply]
    exact (h.stronglyAdapted t).comp_measurable (comap_measurable f)
  eval_zero_ae_eq_zero := hf.quasiMeasurePreserving.ae h.eval_zero_ae_eq_zero
  hasLaw_sub _ _ hst := (h.hasLaw_sub hst).comp hf.hasLaw
  indep_sub s t hst := by
    rw [Filtration.comap_apply]
    simpa only [MeasurableSpace.comap_comp, Pi.sub_def, Function.comp_def] using
      (h.indep_sub hst).comap_of_measurePreserving
        ((h.measurable t).sub (h.measurable s)).comap_le (ℱ.le s) hf

/-- Fixed-time almost-sure equality preserves the Poisson property, provided the replacement is
adapted to the same filtration. Adaptedness is not inferred from almost-sure equality on a raw
filtration. -/
theorem congr (h : IsFilteredPoissonProcess ℱ α N P) {M : ℝ≥0 → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (hNM : ∀ t, N t =ᵐ[P] M t) :
    IsFilteredPoissonProcess ℱ α M P where
  stronglyAdapted := hM
  eval_zero_ae_eq_zero := by
    filter_upwards [h.eval_zero_ae_eq_zero, hNM 0] with ω hω hω' using hω' ▸ hω
  hasLaw_sub s t hst := (h.hasLaw_sub hst).congr ((hNM t).sub (hNM s)).symm
  indep_sub s t hst := by
    have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (ℱ s) (N t - N s) id P := by
      simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using h.indep_sub hst
    have hj := hi.congr ((hNM t).sub (hNM s)) (Filter.EventuallyEq.refl ..)
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hj

/-- The future increment process `(N (s + u) - N s)_u` of a Poisson process is independent of
`ℱ s`. -/
theorem indep_comap_shift (h : IsFilteredPoissonProcess ℱ α N P) (s : ℝ≥0) :
    Indep (.comap (fun ω u ↦ N (s + u) ω - N s ω) inferInstance) (ℱ s) P := by
  have := h.isProbabilityMeasure
  exact h.adapted.indep_comap_shift_sub h.indep_sub s

/-- The future increment process `(N (s + u) - N s)_u` of a Poisson process relative to `ℱ` is a
Poisson process of the same rate relative to its own natural filtration. -/
theorem shift (h : IsFilteredPoissonProcess ℱ α N P) (s : ℝ≥0)
    (hmeas : ∀ u, StronglyMeasurable fun ω ↦ N (s + u) ω - N s ω) :
    IsFilteredPoissonProcess (Filtration.natural (fun u ω ↦ N (s + u) ω - N s ω) hmeas) α
      (fun u ω ↦ N (s + u) ω - N s ω) P := by
  have hsub (u v : ℝ≥0) : ((fun ω ↦ N (s + v) ω - N s ω) - fun ω ↦ N (s + u) ω - N s ω) =
      N (s + v) - N (s + u) := by
    ext ω
    simp
  refine ⟨Filtration.stronglyAdapted_natural hmeas, ae_of_all _ fun ω ↦ by simp,
    fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [hsub, ← add_tsub_add_eq_tsub_left s v u]
    exact h.hasLaw_sub (by gcongr)
  · rw [hsub]
    refine indep_of_indep_of_le_right (h.indep_sub (by gcongr : s + u ≤ s + v)) ?_
    -- The shifted history up to time `u` is known at time `s + u`.
    exact iSup₂_le fun w hwu ↦
      ((h.adapted.measurable_le (by gcongr : s + w ≤ s + u)).sub
        (h.adapted.measurable_le (le_self_add : s ≤ s + u))).comap_le

end IsFilteredPoissonProcess

end TauCeti.Probability

namespace ProbabilityTheory.HasIndepIncrements

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}

/-- A measurable process with independent increments, starting at `0` almost surely, whose
increments `N t - N s` have the Poisson law of parameter `α * (t - s)` is a Poisson process of
rate `α` relative to its natural filtration. -/
theorem isFilteredPoissonProcess_natural (hN : HasIndepIncrements N P)
    (hmeas : ∀ t, StronglyMeasurable (N t)) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (N t - N s) Po(ℝ, α * (t - s)) P) :
    IsFilteredPoissonProcess (Filtration.natural N hmeas) α N P where
  stronglyAdapted := Filtration.stronglyAdapted_natural hmeas
  eval_zero_ae_eq_zero := h0
  hasLaw_sub := hlaw
  indep_sub _ _ hst := hN.indep_comap_sub_natural hmeas h0 hst

/-- The counting form of `isFilteredPoissonProcess_natural`: if a natural-valued process `K` has
independent increments, starts at `0` almost surely, is almost surely ordered at each pair of
ordered times, and has increments `K t - K s` with the Poisson law of parameter `α * (t - s)`,
then its real cast is a Poisson process of rate `α` relative to its natural filtration. -/
theorem isFilteredPoissonProcess_natural_natCast {K : ℝ≥0 → Ω → ℕ} (hK : HasIndepIncrements K P)
    (hmeas : ∀ t, StronglyMeasurable fun ω ↦ (K t ω : ℝ)) (h0 : ∀ᵐ ω ∂P, K 0 ω = 0)
    (hmono : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ᵐ ω ∂P, K s ω ≤ K t ω)
    (hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (fun ω ↦ K t ω - K s ω) Po(α * (t - s)) P) :
    IsFilteredPoissonProcess (Filtration.natural (fun t ω ↦ (K t ω : ℝ)) hmeas) α
      (fun t ω ↦ (K t ω : ℝ)) P := by
  refine (hK.natCast hmono).isFilteredPoissonProcess_natural hmeas
    (h0.mono fun ω hω ↦ by simp [hω]) fun s t hst ↦ ?_
  refine ((hasLaw_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).comp
    (hlaw hst)).congr ?_
  filter_upwards [hmono hst] with ω hω
  simp [Nat.cast_sub hω]

end ProbabilityTheory.HasIndepIncrements
