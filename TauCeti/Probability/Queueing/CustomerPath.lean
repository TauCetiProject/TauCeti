/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Order.Field

/-!
# Locally finite customer traces and Little's law

A **customer path** (`TauCeti.CustomerPath`) records a sequence of customers indexed by `ℕ` with
nonnegative, nondecreasing arrival times `aₙ → +∞` and finite departure times `dₙ ≥ aₙ`. Arrivals
may coincide, sojourn durations `dₙ - aₙ` may vanish, and departures need not respect arrival order.

At each real time `t`, customer `n` is present on the half-open interval `[aₙ, dₙ)`, giving the
population `N(t) = ∑' n, 1_{[aₙ, dₙ)}(t)` (a finitely supported sum). On any real horizon `T`, the
arrival count `A(T)` counts indices with `aₙ ≤ T`, the departure count `D(T)` counts indices in
that arrival cohort with `dₙ ≤ T` (equivalently all indices with `dₙ ≤ T`), and
`N(T) = A(T) - D(T)`. Integrating `N` over `[0, T)` yields exact finite-horizon customer-time
conservation

`∫ t in [0, T), N(t) dt = S(T) - R(T)`,

where `S(T) = ∑_{n < A(T)} (dₙ - aₙ)` is the cohort total sojourn and
`R(T) = ∑_{n < A(T)} max (dₙ - T) 0` is the unfinished sojourn beyond `T`.

Dividing by `T` gives the finite identity `L_T = λ_T W_T - R(T) / T`. Whenever `S(T) / T` converges
to a finite limit `c` as `T → +∞` — in particular whenever the arrival rate `λ_T = A(T) / T` and
the cohort mean sojourn `W_T = S(T) / A(T)` converge to finite limits `λ` and `W` — the boundary
correction `R(T) / T` vanishes and the time-average population `L_T` converges to `c` (respectively
`λ W`, **Little's law**), including at `λ = 0` or `W = 0`. When `λ ≠ 0`, the customer-indexed
prefix means `(1 / m) ∑_{n < m} (dₙ - aₙ)` also converge to `W`.

## Main definitions

* `TauCeti.CustomerPath`: a locally finite trace of arrival and departure times.
* `TauCeti.CustomerPath.count`, `TauCeti.CustomerPath.departureCount`: arrival and departure
  counts up to a real horizon.
* `TauCeti.CustomerPath.presence`, `TauCeti.CustomerPath.population`: half-open customer presence
  indicators and total population.
* `TauCeti.CustomerPath.prefixSojourn`, `TauCeti.CustomerPath.totalSojourn`,
  `TauCeti.CustomerPath.residual`: prefix sums of sojourns, cohort total sojourn, and unfinished
  sojourn beyond the horizon.
* `TauCeti.CustomerPath.arrivalRate`, `TauCeti.CustomerPath.meanSojourn`,
  `TauCeti.CustomerPath.meanPopulation`: finite-horizon average arrival rate, cohort mean sojourn,
  and time-average population.

## Main results

* `TauCeti.CustomerPath.count_spec`, `TauCeti.CustomerPath.count_tendsto`: arrival counting
  characterization and divergence.
* `TauCeti.CustomerPath.finite_support_presence`, `TauCeti.CustomerPath.summable_presence`,
  `TauCeti.CustomerPath.departureCount_eq_ncard`: finite support and summability of presence and
  cohort-free characterization of departures.
* `TauCeti.CustomerPath.population_eq_count_sub_departureCount`: exact flow conservation
  `N(T) = A(T) - D(T)` without FIFO departure ordering.
* `TauCeti.CustomerPath.area_eq_totalSojourn_sub_residual`,
  `TauCeti.CustomerPath.little_law_finite`: exact finite-horizon customer-time conservation.
* `TauCeti.CustomerPath.tendsto_div_arrival_of_monotone`,
  `TauCeti.CustomerPath.prefixSojourn_div_arrival_tendsto`: transfer of continuous-horizon growth
  rates to customer-indexed arrival-epoch ratios.
* `TauCeti.CustomerPath.residual_div_tendsto_zero`: sublinearity of the unfinished sojourn.
* `TauCeti.CustomerPath.prefix_mean_tendsto`: convergence of customer-indexed mean sojourns when
  the arrival-rate limit is nonzero.
* `TauCeti.CustomerPath.little_law_of_total`, `TauCeti.CustomerPath.little_law`: Stidham's
  sample-path Little theorem from total-sojourn convergence (`L_T → c`) and from separate arrival
  rate and mean sojourn limits (`L_T → λ W`).

## References

* S. Stidham Jr., *A last word on L = λW*, Operations Research **22** (1974), no. 2, 417–421.
* K. Sigman, *Notes on Little's Law*, Columbia University lecture notes (2009), Theorem 1.1,
  Lemma 1.1, and equations (8)–(10).
* J. D. C. Little, *Little's Law as Viewed on Its 50th Anniversary*, Operations Research **59**
  (2011), no. 3, 536–549, Section 3.1.1.
-/

public noncomputable section

open Filter Finset MeasureTheory Set Topology

namespace TauCeti

/-- A locally finite customer trace with nonnegative, nondecreasing arrival times tending to `+∞`
and finite departure times no earlier than arrival. -/
@[ext]
structure CustomerPath where
  /-- Arrival time of customer `n`. -/
  arrival : ℕ → ℝ
  /-- Departure time of customer `n`. -/
  departure : ℕ → ℝ
  /-- Arrival times are nonnegative. -/
  arrival_nonneg : ∀ n, 0 ≤ arrival n
  /-- No customer departs before arriving. -/
  arrival_le_departure : ∀ n, arrival n ≤ departure n
  /-- Arrival times are nondecreasing in customer index. -/
  arrival_monotone : Monotone arrival
  /-- Arrival times diverge to `+∞`, ensuring finitely many arrivals in every bounded horizon. -/
  arrival_tendsto : Tendsto arrival atTop atTop

namespace CustomerPath

variable (p : CustomerPath)

/-! ### Arrival count -/

/-- The arrival count `A(T)`: the least index `n` with `T < p.arrival n`, equivalently the number
of customers arriving at or before time `T`. -/
def count (T : ℝ) : ℕ :=
  Nat.find (p.arrival_tendsto.eventually_gt_atTop T).exists

/-- The definition of the arrival count. -/
theorem count_def (T : ℝ) :
    p.count T = Nat.find (p.arrival_tendsto.eventually_gt_atTop T).exists :=
  (rfl)

/-- Endpoint-inclusive arrival counting: `n < p.count T` if and only if customer `n` arrives at or
before `T`. -/
@[simp, grind =]
theorem count_spec (T : ℝ) (n : ℕ) : n < p.count T ↔ p.arrival n ≤ T := by
  rw [count_def, Nat.lt_find_iff]
  exact ⟨fun h ↦ not_lt.1 (h n le_rfl), fun h m hmn ↦ not_lt.2 ((p.arrival_monotone hmn).trans h)⟩

/-- The customer at index `p.count T` arrives strictly after `T`. -/
theorem lt_arrival_count (T : ℝ) : T < p.arrival (p.count T) := by
  rw [count_def]
  exact Nat.find_spec (p.arrival_tendsto.eventually_gt_atTop T).exists

/-- Uniqueness characterization of the arrival count. -/
theorem count_eq_iff {T : ℝ} {m : ℕ} :
    p.count T = m ↔ (∀ n < m, p.arrival n ≤ T) ∧ T < p.arrival m := by
  simp only [count_def, Nat.find_eq_iff, not_lt, and_comm]

/-- Before the first customer arrives, the arrival count is zero. -/
theorem count_eq_zero_of_lt {T : ℝ} (hT : T < p.arrival 0) : p.count T = 0 := by
  rw [count_def, Nat.find_eq_zero]
  exact hT

/-- At any negative time, the arrival count is zero. -/
theorem count_eq_zero_of_neg {T : ℝ} (hT : T < 0) : p.count T = 0 :=
  p.count_eq_zero_of_lt (hT.trans_le (p.arrival_nonneg 0))

/-- The arrival count is monotone in the horizon. -/
theorem count_mono : Monotone p.count := fun _ _ hst ↦ by
  rw [count_def, count_def]
  exact Nat.find_mono fun _ h ↦ hst.trans_lt h

/-- The arrival count diverges to `+∞` as the horizon tends to `+∞`. -/
theorem count_tendsto : Tendsto p.count atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro n
  refine ⟨p.arrival n, fun T hT ↦ ?_⟩
  exact Nat.le_of_succ_le ((p.count_spec T n).2 hT)

/-- The arrival count is measurable as a function of the horizon. -/
theorem measurable_count : Measurable p.count :=
  p.count_mono.measurable

/-! ### Presence, population, and departure count -/

/-- The half-open presence indicator `1_{[aₙ, dₙ)}` of customer `n`. -/
def presence (n : ℕ) : ℝ → ℝ :=
  (Ico (p.arrival n) (p.departure n)).indicator fun _ ↦ 1

/-- The definition of the presence indicator. -/
theorem presence_def (n : ℕ) :
    p.presence n = (Ico (p.arrival n) (p.departure n)).indicator fun _ ↦ 1 :=
  (rfl)

/-- A customer's presence indicator equals `1` on `[aₙ, dₙ)`. -/
@[simp]
theorem presence_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ Ico (p.arrival n) (p.departure n)) :
    p.presence n t = 1 := by
  rw [presence_def, indicator_of_mem ht]

/-- A customer's presence indicator vanishes outside `[aₙ, dₙ)`. -/
@[simp]
theorem presence_of_notMem {n : ℕ} {t : ℝ} (ht : t ∉ Ico (p.arrival n) (p.departure n)) :
    p.presence n t = 0 := by
  rw [presence_def, indicator_of_notMem ht]

/-- Every presence indicator is nonnegative. -/
theorem presence_nonneg (n : ℕ) (t : ℝ) : 0 ≤ p.presence n t := by
  rw [presence_def]
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) t

/-- Every presence indicator is measurable. -/
theorem measurable_presence (n : ℕ) : Measurable (p.presence n) := by
  rw [presence_def]
  exact measurable_const.indicator measurableSet_Ico

/-- Total population `N(t)` at time `t`, summing the half-open presence indicators. -/
def population (t : ℝ) : ℝ :=
  ∑' n, p.presence n t

/-- The definition of the population function. -/
theorem population_def (t : ℝ) : p.population t = ∑' n, p.presence n t :=
  (rfl)

/-- At every real time, only finitely many customers have nonzero presence. -/
theorem finite_support_presence (t : ℝ) : (Function.support fun n ↦ p.presence n t).Finite :=
  (range (p.count t)).finite_toSet.subset fun n hn ↦ by
    by_contra hmem
    exact hn (p.presence_of_notMem fun h ↦
      hmem (mem_coe.2 (mem_range.2 ((p.count_spec t n).2 h.1))))

/-- The presence indicators are summable at every real time. -/
theorem summable_presence (t : ℝ) : Summable fun n ↦ p.presence n t :=
  summable_of_hasFiniteSupport (p.finite_support_presence t)

/-- The population at any time `t ≤ T` reduces to the finite sum over the arrival cohort up to
`T`. -/
theorem population_eq_sum {T t : ℝ} (ht : t ≤ T) :
    p.population t = ∑ n ∈ range (p.count T), p.presence n t := by
  rw [population_def]
  exact tsum_eq_sum fun n hn ↦
    p.presence_of_notMem fun hmem ↦ hn (mem_range.2 ((p.count_spec T n).2 (hmem.1.trans ht)))

/-- The population is nonnegative at every real time. -/
theorem population_nonneg (t : ℝ) : 0 ≤ p.population t := by
  rw [p.population_eq_sum le_rfl]
  exact sum_nonneg fun n _ ↦ p.presence_nonneg n t

/-- Before the first arrival, the population is zero. -/
theorem population_eq_zero_of_lt {t : ℝ} (ht : t < p.arrival 0) : p.population t = 0 := by
  rw [p.population_eq_sum le_rfl, p.count_eq_zero_of_lt ht, range_zero, sum_empty]

/-- Departure count `D(T)`: the number of customers who have departed at or before time `T`.
Since `dₙ ≥ aₙ`, every such customer lies in the arrival cohort `range (p.count T)`. -/
def departureCount (T : ℝ) : ℕ :=
  Nat.count (fun n ↦ p.departure n ≤ T) (p.count T)

/-- The definition of the departure count. -/
theorem departureCount_def (T : ℝ) :
    p.departureCount T = Nat.count (fun n ↦ p.departure n ≤ T) (p.count T) :=
  (rfl)

/-- The departure count equals the cardinality of the departure-filtered arrival cohort. -/
theorem departureCount_eq_card_filter_range (T : ℝ) :
    p.departureCount T = ((range (p.count T)).filter fun n ↦ p.departure n ≤ T).card := by
  rw [departureCount_def, Nat.count_eq_card_filter_range]

/-- Every customer departing by `T` belongs to the arrival cohort up to `T`. -/
theorem lt_count_of_departure_le {T : ℝ} {n : ℕ} (h : p.departure n ≤ T) : n < p.count T :=
  (p.count_spec T n).2 ((p.arrival_le_departure n).trans h)

/-- Only finitely many customers depart by any real horizon `T`. -/
theorem finite_departure_le (T : ℝ) : {n | p.departure n ≤ T}.Finite :=
  (range (p.count T)).finite_toSet.subset fun _ hn ↦
    mem_coe.2 (mem_range.2 (p.lt_count_of_departure_le hn))

/-- The departure count equals the cardinality of the set of all customers departing by `T`,
independently of the arrival-cohort cutoff. -/
theorem departureCount_eq_ncard (T : ℝ) :
    p.departureCount T = {n | p.departure n ≤ T}.ncard := by
  classical
  have hset : (((range (p.count T)).filter fun n ↦ p.departure n ≤ T : Finset ℕ) : Set ℕ) =
      {n | p.departure n ≤ T} := by
    ext n
    simp only [mem_coe, mem_filter, Finset.mem_range, mem_ofPred_eq, and_iff_right_iff_imp]
    exact p.lt_count_of_departure_le
  rw [departureCount_eq_card_filter_range, ← hset, Set.ncard_coe_finset]

/-- Departures up to `T` never exceed arrivals up to `T`. -/
theorem departureCount_le_count (T : ℝ) : p.departureCount T ≤ p.count T := by
  rw [departureCount_def]
  exact Nat.count_le _

/-- Before the first arrival, the departure count is zero. -/
theorem departureCount_eq_zero_of_lt {T : ℝ} (hT : T < p.arrival 0) : p.departureCount T = 0 :=
  Nat.eq_zero_of_le_zero ((p.departureCount_le_count T).trans_eq (p.count_eq_zero_of_lt hT))

/-- The departure count is monotone in the horizon. -/
theorem departureCount_mono : Monotone p.departureCount := fun _ _ hst ↦ by
  rw [departureCount_def, departureCount_def]
  exact (Nat.count_mono_left fun _ _ h ↦ h.trans hst).trans
    (Nat.count_monotone _ (p.count_mono hst))

/-- The departure count is measurable as a function of the horizon. -/
theorem measurable_departureCount : Measurable p.departureCount :=
  p.departureCount_mono.measurable

/-- Exact flow conservation `N(T) = A(T) - D(T)` at every real time, without FIFO ordering. -/
theorem population_eq_count_sub_departureCount (T : ℝ) :
    p.population T = (p.count T : ℝ) - (p.departureCount T : ℝ) := by
  classical
  rw [p.population_eq_sum le_rfl, departureCount_eq_card_filter_range]
  have hsum : ∑ n ∈ range (p.count T), p.presence n T =
      ∑ n ∈ range (p.count T), if ¬p.departure n ≤ T then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun n hn ↦ ?_
    have ha : p.arrival n ≤ T := (p.count_spec T n).1 (mem_range.1 hn)
    split_ifs with hd
    · exact p.presence_of_notMem fun h ↦ not_lt_of_ge hd h.2
    · exact p.presence_of_mem ⟨ha, lt_of_not_ge hd⟩
  rw [hsum, sum_boole]
  have hpart := card_filter_add_card_filter_not
    (s := range (p.count T)) (p := fun n ↦ p.departure n ≤ T)
  rw [card_range] at hpart
  have hpartR : (((range (p.count T)).filter fun n ↦ p.departure n ≤ T).card : ℝ) +
      (((range (p.count T)).filter fun n ↦ ¬p.departure n ≤ T).card : ℝ) = (p.count T : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- The population is measurable as a function of time. -/
theorem measurable_population : Measurable p.population := by
  have heq : p.population = fun T ↦ (p.count T : ℝ) - (p.departureCount T : ℝ) :=
    funext p.population_eq_count_sub_departureCount
  rw [heq]
  exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp p.measurable_count).sub
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp p.measurable_departureCount)

/-! ### Sojourn sums, residual, and finite-horizon averages -/

/-- Complete sojourn prefix sum `Vₘ = ∑_{i < m} (dᵢ - aᵢ)`. -/
def prefixSojourn (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (p.departure i - p.arrival i)

/-- The definition of the sojourn prefix sum. -/
theorem prefixSojourn_def (m : ℕ) :
    p.prefixSojourn m = ∑ i ∈ range m, (p.departure i - p.arrival i) :=
  (rfl)

/-- Every customer's complete sojourn time is nonnegative. -/
theorem sojourn_nonneg (n : ℕ) : 0 ≤ p.departure n - p.arrival n :=
  sub_nonneg.2 (p.arrival_le_departure n)

/-- The empty sojourn prefix sum is zero. -/
@[simp]
theorem prefixSojourn_zero : p.prefixSojourn 0 = 0 := by
  simp [prefixSojourn_def]

/-- Successor formula for the sojourn prefix sum. -/
theorem prefixSojourn_succ (m : ℕ) :
    p.prefixSojourn (m + 1) = p.prefixSojourn m + (p.departure m - p.arrival m) := by
  rw [prefixSojourn_def, prefixSojourn_def, sum_range_succ]

/-- Every sojourn prefix sum is nonnegative. -/
theorem prefixSojourn_nonneg (m : ℕ) : 0 ≤ p.prefixSojourn m := by
  rw [prefixSojourn_def]
  exact sum_nonneg fun n _ ↦ p.sojourn_nonneg n

/-- The sojourn prefix sums are monotone. -/
theorem prefixSojourn_mono : Monotone p.prefixSojourn :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [prefixSojourn_succ]
    exact le_add_of_nonneg_right (p.sojourn_nonneg n)

/-- Cohort total sojourn `S(T)`: the sum of complete sojourns over customers arriving by `T`. -/
def totalSojourn (T : ℝ) : ℝ :=
  ∑ n ∈ range (p.count T), (p.departure n - p.arrival n)

/-- The definition of the cohort total sojourn. -/
theorem totalSojourn_def (T : ℝ) :
    p.totalSojourn T = ∑ n ∈ range (p.count T), (p.departure n - p.arrival n) :=
  (rfl)

/-- The cohort total sojourn equals the prefix sojourn evaluated at `p.count T`. -/
theorem totalSojourn_eq_prefixSojourn (T : ℝ) :
    p.totalSojourn T = p.prefixSojourn (p.count T) :=
  (rfl)

/-- The cohort total sojourn is nonnegative at every horizon. -/
theorem totalSojourn_nonneg (T : ℝ) : 0 ≤ p.totalSojourn T := by
  rw [totalSojourn_eq_prefixSojourn]
  exact p.prefixSojourn_nonneg _

/-- The cohort total sojourn is monotone in the horizon. -/
theorem totalSojourn_mono : Monotone p.totalSojourn := fun _ _ h ↦ by
  rw [totalSojourn_eq_prefixSojourn, totalSojourn_eq_prefixSojourn]
  exact p.prefixSojourn_mono (p.count_mono h)

/-- An empty arrival cohort has zero total sojourn. -/
theorem totalSojourn_eq_zero_of_count_eq_zero {T : ℝ} (h : p.count T = 0) :
    p.totalSojourn T = 0 := by
  rw [totalSojourn_eq_prefixSojourn, h, prefixSojourn_zero]

/-- The cohort total sojourn is measurable in the horizon. -/
theorem measurable_totalSojourn : Measurable p.totalSojourn :=
  p.totalSojourn_mono.measurable

/-- Unfinished sojourn `R(T)` beyond the horizon `T` for customers arriving by `T`. -/
def residual (T : ℝ) : ℝ :=
  ∑ n ∈ range (p.count T), max (p.departure n - T) 0

/-- The definition of the residual sojourn. -/
theorem residual_def (T : ℝ) :
    p.residual T = ∑ n ∈ range (p.count T), max (p.departure n - T) 0 :=
  (rfl)

/-- The residual sojourn is nonnegative at every horizon. -/
theorem residual_nonneg (T : ℝ) : 0 ≤ p.residual T := by
  rw [residual_def]
  exact sum_nonneg fun _ _ ↦ le_max_right _ _

/-- An empty arrival cohort has zero residual sojourn. -/
theorem residual_eq_zero_of_count_eq_zero {T : ℝ} (h : p.count T = 0) : p.residual T = 0 := by
  simp [residual_def, h]

/-- The residual sojourn is measurable in the horizon. -/
theorem measurable_residual : Measurable p.residual := by
  have heq : p.residual = fun T ↦ ∑ n ∈ range (p.count T), max (p.departure n - T) 0 :=
    funext p.residual_def
  have hg : Measurable fun x : ℝ × ℕ ↦ ∑ n ∈ range x.2, max (p.departure n - x.1) 0 :=
    measurable_from_prod_countable_left fun k ↦
      Finset.measurable_sum (range k) fun n _ ↦
        (measurable_const.sub measurable_id).max measurable_const
  rw [heq]
  exact hg.comp (measurable_id.prodMk p.measurable_count)

/-- Finite-horizon arrival rate `λ_T = A(T) / T` (totalized at `T = 0`). -/
def arrivalRate (T : ℝ) : ℝ :=
  (p.count T : ℝ) / T

/-- The definition of the finite-horizon arrival rate. -/
theorem arrivalRate_def (T : ℝ) : p.arrivalRate T = (p.count T : ℝ) / T :=
  (rfl)

/-- The finite-horizon arrival rate vanishes at `T = 0`. -/
@[simp]
theorem arrivalRate_zero : p.arrivalRate 0 = 0 := by
  simp [arrivalRate_def]

/-- An empty arrival cohort has zero arrival rate. -/
theorem arrivalRate_eq_zero_of_count_eq_zero {T : ℝ} (h : p.count T = 0) :
    p.arrivalRate T = 0 := by
  simp [arrivalRate_def, h]

/-- The finite-horizon arrival rate is nonnegative at every real horizon. -/
theorem arrivalRate_nonneg (T : ℝ) : 0 ≤ p.arrivalRate T := by
  rcases le_or_gt 0 T with hT | hT
  · rw [arrivalRate_def]
    exact div_nonneg (Nat.cast_nonneg _) hT
  · rw [p.arrivalRate_eq_zero_of_count_eq_zero (p.count_eq_zero_of_neg hT)]

/-- The finite-horizon arrival rate is measurable. -/
theorem measurable_arrivalRate : Measurable p.arrivalRate := by
  rw [funext p.arrivalRate_def]
  exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp p.measurable_count).div measurable_id

/-- Finite-horizon cohort mean sojourn `W_T = S(T) / A(T)` (zero for an empty cohort). -/
def meanSojourn (T : ℝ) : ℝ :=
  p.totalSojourn T / (p.count T : ℝ)

/-- The definition of the cohort mean sojourn. -/
theorem meanSojourn_def (T : ℝ) : p.meanSojourn T = p.totalSojourn T / (p.count T : ℝ) :=
  (rfl)

/-- An empty arrival cohort has zero mean sojourn. -/
theorem meanSojourn_eq_zero_of_count_eq_zero {T : ℝ} (h : p.count T = 0) :
    p.meanSojourn T = 0 := by
  simp [meanSojourn_def, h]

/-- The cohort mean sojourn is nonnegative at every real horizon. -/
theorem meanSojourn_nonneg (T : ℝ) : 0 ≤ p.meanSojourn T := by
  rw [meanSojourn_def]
  exact div_nonneg (p.totalSojourn_nonneg T) (Nat.cast_nonneg _)

/-- The cohort mean sojourn is measurable. -/
theorem measurable_meanSojourn : Measurable p.meanSojourn := by
  rw [funext p.meanSojourn_def]
  exact p.measurable_totalSojourn.div
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp p.measurable_count)

/-- The total-sojourn average factors as arrival rate times cohort mean sojourn. -/
theorem totalSojourn_div (T : ℝ) :
    p.totalSojourn T / T = p.arrivalRate T * p.meanSojourn T := by
  rw [arrivalRate_def, meanSojourn_def]
  by_cases hn : p.count T = 0
  · simp [p.totalSojourn_eq_zero_of_count_eq_zero hn, hn]
  · have hn' : (p.count T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp

/-- Time-average population `L_T = (∫ t in [0, T), N(t) dt) / T` (totalized at `T = 0`). -/
def meanPopulation (T : ℝ) : ℝ :=
  (∫ t in Ico 0 T, p.population t) / T

/-- The definition of the time-average population. -/
theorem meanPopulation_def (T : ℝ) :
    p.meanPopulation T = (∫ t in Ico 0 T, p.population t) / T :=
  (rfl)

/-- The time-average population vanishes at `T = 0`. -/
@[simp]
theorem meanPopulation_zero : p.meanPopulation 0 = 0 := by
  simp [meanPopulation_def]

/-! ### Integrability and exact finite-horizon conservation -/

/-- Each customer's presence indicator is integrable on `ℝ`. -/
theorem integrable_presence (n : ℕ) : Integrable (p.presence n) := by
  rw [presence_def, ← Pi.one_def]
  exact TauCeti.integrable_indicator_Ico_one (p.arrival n) (p.departure n)

/-- The integral of a customer's presence indicator over `[0, T)` equals the length of the clipped
interval `[aₙ, min dₙ T)` whenever `aₙ ≤ T`. -/
theorem integral_presence {T : ℝ} {n : ℕ} (hn : p.arrival n ≤ T) :
    (∫ t in Ico 0 T, p.presence n t) = min (p.departure n) T - p.arrival n := by
  rw [presence_def, setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico,
    max_eq_right (p.arrival_nonneg n), min_comm, setIntegral_const,
    Real.volume_real_Ico_of_le (le_min (p.arrival_le_departure n) hn)]
  simp

/-- The population is integrable on `[0, T)` for every real horizon `T`. -/
theorem integrableOn_population (T : ℝ) : IntegrableOn p.population (Ico 0 T) := by
  have hsum : IntegrableOn (fun t ↦ ∑ n ∈ range (p.count T), p.presence n t) (Ico 0 T) :=
    integrable_finsetSum _ fun n _ ↦ (p.integrable_presence n).integrableOn
  refine hsum.congr_fun (fun t ht ↦ (p.population_eq_sum ht.2.le).symm) measurableSet_Ico

/-- Conservation written as the sum of clipped customer sojourns over the arrival cohort. -/
theorem area_eq_sum (T : ℝ) :
    (∫ t in Ico 0 T, p.population t) =
      ∑ n ∈ range (p.count T), (min (p.departure n) T - p.arrival n) := by
  calc
    (∫ t in Ico 0 T, p.population t) =
        ∫ t in Ico 0 T, ∑ n ∈ range (p.count T), p.presence n t := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ p.population_eq_sum ht.2.le
    _ = ∑ n ∈ range (p.count T), ∫ t in Ico 0 T, p.presence n t :=
      integral_finsetSum _ fun n _ ↦ (p.integrable_presence n).integrableOn
    _ = ∑ n ∈ range (p.count T), (min (p.departure n) T - p.arrival n) := by
      refine sum_congr rfl fun n hn ↦
        p.integral_presence ((p.count_spec T n).1 (mem_range.1 hn))

/-- Exact finite-horizon customer-time conservation: the integral of the population over `[0, T)`
equals the cohort total sojourn minus the unfinished residual sojourn beyond `T`. -/
theorem area_eq_totalSojourn_sub_residual (T : ℝ) :
    (∫ t in Ico 0 T, p.population t) = p.totalSojourn T - p.residual T := by
  rw [p.area_eq_sum T, totalSojourn_def, residual_def, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  have h : min (p.departure n) T = p.departure n - max (p.departure n - T) 0 :=
    inf_eq_sub_posPart_sub _ _
  rw [h]
  ring

/-- The time-average population is nonnegative at every real horizon. -/
theorem meanPopulation_nonneg (T : ℝ) : 0 ≤ p.meanPopulation T := by
  rcases le_or_gt 0 T with hT | hT
  · rw [meanPopulation_def]
    exact div_nonneg (setIntegral_nonneg measurableSet_Ico fun t _ ↦ p.population_nonneg t) hT
  · rw [meanPopulation_def, Ico_eq_empty (not_lt.2 hT.le), setIntegral_empty, zero_div]

/-- The time-average population is measurable as a function of the horizon. -/
theorem measurable_meanPopulation : Measurable p.meanPopulation := by
  have heq : p.meanPopulation = fun T ↦ (p.totalSojourn T - p.residual T) / T := by
    ext T
    rw [meanPopulation_def, p.area_eq_totalSojourn_sub_residual T]
  rw [heq]
  exact (p.measurable_totalSojourn.sub p.measurable_residual).div measurable_id

/-- Exact finite-horizon Little identity, retaining the boundary correction `R(T) / T`. -/
theorem little_law_finite (T : ℝ) :
    p.meanPopulation T = p.arrivalRate T * p.meanSojourn T - p.residual T / T := by
  rw [meanPopulation_def, p.area_eq_totalSojourn_sub_residual T, sub_div, p.totalSojourn_div T]

/-- An empty arrival cohort has zero time-average population. -/
theorem meanPopulation_eq_zero_of_count_eq_zero {T : ℝ} (h : p.count T = 0) :
    p.meanPopulation T = 0 := by
  rw [p.little_law_finite T, p.arrivalRate_eq_zero_of_count_eq_zero h,
    p.residual_eq_zero_of_count_eq_zero h, zero_mul, zero_div, sub_self]

/-! ### Residual control and sample-path Little's law -/

/-- The arrival count at `aₙ - 1` is at most `n`. -/
theorem count_arrival_sub_one_le (n : ℕ) : p.count (p.arrival n - 1) ≤ n := by
  by_contra h
  have := (p.count_spec (p.arrival n - 1) n).1 (lt_of_not_ge h)
  linarith

/-- Customer `n` is counted in the arrival cohort at its own arrival time `aₙ`. -/
theorem lt_count_arrival (n : ℕ) : n < p.count (p.arrival n) :=
  (p.count_spec (p.arrival n) n).2 le_rfl

/-- The cohort total sojourn at `aₙ - 1` is at most the prefix sum `Vₙ`. -/
theorem totalSojourn_arrival_sub_one_le_prefixSojourn (n : ℕ) :
    p.totalSojourn (p.arrival n - 1) ≤ p.prefixSojourn n := by
  rw [totalSojourn_eq_prefixSojourn]
  exact p.prefixSojourn_mono (p.count_arrival_sub_one_le n)

/-- The prefix sum `V_{n + 1}` (including customer `n`) is at most the cohort total sojourn at
`aₙ`. -/
theorem prefixSojourn_succ_le_totalSojourn_arrival (n : ℕ) :
    p.prefixSojourn (n + 1) ≤ p.totalSojourn (p.arrival n) := by
  rw [totalSojourn_eq_prefixSojourn]
  exact p.prefixSojourn_mono (p.lt_count_arrival n)

/-- The prefix sum `Vₙ` is at most the cohort total sojourn at `aₙ`. -/
theorem prefixSojourn_le_totalSojourn_arrival (n : ℕ) :
    p.prefixSojourn n ≤ p.totalSojourn (p.arrival n) :=
  (p.prefixSojourn_mono (Nat.le_succ n)).trans (p.prefixSojourn_succ_le_totalSojourn_arrival n)

/-- Each individual complete sojourn is bounded by the unit-window cohort increment at its arrival
time. -/
theorem sojourn_le_increment (n : ℕ) :
    p.departure n - p.arrival n ≤
      p.totalSojourn (p.arrival n) - p.totalSojourn (p.arrival n - 1) := by
  have hh := p.prefixSojourn_succ_le_totalSojourn_arrival n
  rw [prefixSojourn_succ] at hh
  linarith [p.totalSojourn_arrival_sub_one_le_prefixSojourn n]

/-- If a monotone customer-indexed quantity `F : ℕ → ℝ` satisfies `F(A(T)) / T → c` along
continuous horizons, then `F(n) / aₙ → c` along customer indices, including under batch
arrivals. -/
theorem tendsto_div_arrival_of_monotone {F : ℕ → ℝ} {c : ℝ} (hF : Monotone F)
    (h : Tendsto (fun T ↦ F (p.count T) / T) atTop (𝓝 c)) :
    Tendsto (fun n ↦ F n / p.arrival n) atTop (𝓝 c) := by
  have hratio : Tendsto (fun T : ℝ ↦ (T - 1) / T) atTop (𝓝 1) :=
    tendsto_div_nhds_one_of_le_add_const_of_sub_const_le tendsto_id
      ⟨0, Eventually.of_forall fun _ ↦ by linarith⟩
      ⟨1, Eventually.of_forall fun _ ↦ by linarith⟩
  have hshift : Tendsto (fun T ↦ F (p.count (T - 1)) / T) atTop (𝓝 c) := by
    have hsub : Tendsto (fun T : ℝ ↦ T - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    have hm := (h.comp hsub).mul hratio
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT1 : T - 1 ≠ 0 := by linarith
    dsimp only [Function.comp_def]
    field_simp
  refine (hshift.comp p.arrival_tendsto).squeeze' (h.comp p.arrival_tendsto) ?_ ?_
  · filter_upwards [p.arrival_tendsto.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hF (p.count_arrival_sub_one_le n)) hn.le
  · filter_upwards [p.arrival_tendsto.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hF (p.lt_count_arrival n).le) hn.le

/-- Linear growth of the cohort total sojourn implies the same growth rate for the
customer-indexed prefix sums `Vₙ / aₙ`, including under batch arrivals. -/
theorem prefixSojourn_div_arrival_tendsto {c : ℝ}
    (h : Tendsto (fun T ↦ p.totalSojourn T / T) atTop (𝓝 c)) :
    Tendsto (fun n ↦ p.prefixSojourn n / p.arrival n) atTop (𝓝 c) :=
  p.tendsto_div_arrival_of_monotone p.prefixSojourn_mono <| by
    simpa only [totalSojourn_eq_prefixSojourn] using h

/-- Linear growth of the cohort total sojourn forces individual sojourns to be sublinear in their
arrival times. -/
theorem sojourn_div_arrival_tendsto_zero {c : ℝ}
    (h : Tendsto (fun T ↦ p.totalSojourn T / T) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (p.departure n - p.arrival n) / p.arrival n) atTop (𝓝 0) := by
  have hd := (h.comp p.arrival_tendsto).sub (p.prefixSojourn_div_arrival_tendsto h)
  rw [sub_self] at hd
  refine tendsto_const_nhds.squeeze' hd
    (Eventually.of_forall fun n ↦ div_nonneg (p.sojourn_nonneg n) (p.arrival_nonneg n)) ?_
  filter_upwards [p.arrival_tendsto.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def]
  rw [← sub_div]
  have hh := p.prefixSojourn_succ_le_totalSojourn_arrival n
  rw [prefixSojourn_succ] at hh
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- A linear tail bound on individual sojourns controls the residual sojourn by the cohort
increment between `T / (1 + δ)` and `T`, plus the finite prefix of early customers. -/
theorem residual_le_cohort_difference {δ T : ℝ} (K : ℕ)
    (hv : ∀ n, K ≤ n → p.departure n - p.arrival n ≤ δ * p.arrival n) :
    p.residual T ≤ p.totalSojourn T - p.totalSojourn (T / (1 + δ)) + p.prefixSojourn K := by
  classical
  have hδ : 0 ≤ δ := by
    obtain ⟨n, hnK, hpos⟩ :=
      ((eventually_ge_atTop K).and (p.arrival_tendsto.eventually_gt_atTop 0)).exists
    exact nonneg_of_mul_nonneg_left ((p.sojourn_nonneg n).trans (hv n hnK)) hpos
  rcases lt_or_ge T 0 with hT | hT
  · have hdiv : T / (1 + δ) < 0 := div_neg_of_neg_of_pos hT (by linarith)
    rw [p.residual_eq_zero_of_count_eq_zero (p.count_eq_zero_of_neg hT),
      p.totalSojourn_eq_zero_of_count_eq_zero (p.count_eq_zero_of_neg hT),
      p.totalSojourn_eq_zero_of_count_eq_zero (p.count_eq_zero_of_neg hdiv), sub_self, zero_add]
    exact p.prefixSojourn_nonneg K
  have htT : T / (1 + δ) ≤ T := div_le_self hT (by linarith)
  have hearly : (∑ n ∈ range (p.count (T / (1 + δ))),
      if n < K then p.departure n - p.arrival n else 0) ≤ p.prefixSojourn K := by
    rw [← sum_filter, prefixSojourn_def]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn ↦ mem_range.2 (mem_filter.1 hn).2)
      fun n _ _ ↦ p.sojourn_nonneg n
  have hterm : p.totalSojourn (T / (1 + δ)) ≤ ∑ n ∈ range (p.count (T / (1 + δ))),
      ((min (p.departure n) T - p.arrival n) +
        if n < K then p.departure n - p.arrival n else 0) := by
    rw [totalSojourn_def]
    refine sum_le_sum fun n hn ↦ ?_
    have ha : p.arrival n ≤ T / (1 + δ) := (p.count_spec _ n).1 (mem_range.1 hn)
    by_cases hK : n < K
    · rw [ite_eq_left hK]
      have hf : 0 ≤ min (p.departure n) T - p.arrival n :=
        sub_nonneg.2 (le_min (p.arrival_le_departure n) (ha.trans htT))
      linarith
    · have hfin : p.departure n ≤ T := by
        have := (le_div_iff₀ (by linarith : 0 < 1 + δ)).1 ha
        linarith [hv n (le_of_not_gt hK)]
      rw [ite_eq_right hK, add_zero, min_eq_left hfin]
  rw [sum_add_distrib] at hterm
  have harea : ∑ n ∈ range (p.count (T / (1 + δ))), (min (p.departure n) T - p.arrival n) ≤
      p.totalSojourn T - p.residual T := by
    rw [← p.area_eq_totalSojourn_sub_residual T, p.area_eq_sum T]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (p.count_mono htT)) fun n hn _ ↦
      sub_nonneg.2 (le_min (p.arrival_le_departure n) ((p.count_spec T n).1 (mem_range.1 hn)))
  linarith

/-- Linear growth of the cohort total sojourn implies that the relative residual vanishes. -/
theorem residual_div_tendsto_zero_of_total {c : ℝ}
    (h : Tendsto (fun T ↦ p.totalSojourn T / T) atTop (𝓝 c)) :
    Tendsto (fun T ↦ p.residual T / T) atTop (𝓝 0) := by
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds h <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (p.totalSojourn_nonneg T) hT
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ha.trans_le (div_nonneg (p.residual_nonneg T) hT)
  · let δ := b / (2 * (c + 1))
    have hδ : 0 < δ := div_pos hb (by linarith)
    have hsmall : c - c / (1 + δ) < b := by
      have hd : 0 < 1 + δ := by linarith
      have hprod : δ * (2 * (c + 1)) = b := by dsimp [δ]; field_simp
      have heq : (c / (1 + δ)) * (1 + δ) = c := div_mul_cancel₀ c hd.ne'
      nlinarith [mul_pos hb hδ]
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (((p.sojourn_div_arrival_tendsto_zero h).eventually_lt_const hδ).and
        (p.arrival_tendsto.eventually_gt_atTop 0))
    have hv : ∀ n, K ≤ n → p.departure n - p.arrival n ≤ δ * p.arrival n := fun n hn ↦
      ((div_lt_iff₀ (hK n hn).2).1 (hK n hn).1).le
    have hscaled : Tendsto (fun T ↦ p.totalSojourn (T / (1 + δ)) / T) atTop (𝓝 (c / (1 + δ))) := by
      have hh := (h.comp (tendsto_id.atTop_div_const (by linarith : 0 < 1 + δ))).div_const (1 + δ)
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      dsimp only [Function.comp_def, id_eq]
      field_simp
    have hbound := (h.sub hscaled).add
      (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) :
        Tendsto (fun T ↦ p.prefixSojourn K / T) atTop (𝓝 0))
    rw [add_zero] at hbound
    filter_upwards [hbound.eventually_lt_const hsmall, eventually_gt_atTop (0 : ℝ)] with T hTb hT
    refine lt_of_le_of_lt ?_ hTb
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (p.residual_le_cohort_difference K hv) hT.le

/-- Convergence of the arrival rate and cohort mean sojourn implies that the boundary correction
`R(T) / T` tends to zero. -/
theorem residual_div_tendsto_zero {rate W : ℝ}
    (ha : Tendsto p.arrivalRate atTop (𝓝 rate))
    (hw : Tendsto p.meanSojourn atTop (𝓝 W)) :
    Tendsto (fun T ↦ p.residual T / T) atTop (𝓝 0) :=
  p.residual_div_tendsto_zero_of_total ((ha.mul hw).congr fun T ↦ (p.totalSojourn_div T).symm)

/-- Convergence of the finite-horizon arrival rate implies convergence of `n / aₙ` to the same
limit, including under batch arrivals. -/
theorem natCast_div_arrival_tendsto {rate : ℝ}
    (ha : Tendsto p.arrivalRate atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / p.arrival n) atTop (𝓝 rate) :=
  p.tendsto_div_arrival_of_monotone Nat.mono_cast (ha.congr p.arrivalRate_def)

/-- When the arrival rate converges to a nonzero limit, convergence of the cohort mean sojourn
implies convergence of the customer-indexed prefix means, including under batch arrivals. -/
theorem prefix_mean_tendsto {rate W : ℝ} (hrate : rate ≠ 0)
    (ha : Tendsto p.arrivalRate atTop (𝓝 rate))
    (hw : Tendsto p.meanSojourn atTop (𝓝 W)) :
    Tendsto (fun m : ℕ ↦ p.prefixSojourn m / (m : ℝ)) atTop (𝓝 W) := by
  have hS : Tendsto (fun T ↦ p.totalSojourn T / T) atTop (𝓝 (rate * W)) :=
    (ha.mul hw).congr fun T ↦ (p.totalSojourn_div T).symm
  have hlim := (p.prefixSojourn_div_arrival_tendsto hS).div
    (p.natCast_div_arrival_tendsto ha) hrate
  rw [mul_div_cancel_left₀ W hrate] at hlim
  refine hlim.congr' ?_
  filter_upwards [p.arrival_tendsto.eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

/-- Linear growth of the cohort total sojourn alone implies convergence of the time-average
population to the same limit, without requiring separate arrival-rate and mean-sojourn limits. -/
theorem little_law_of_total {c : ℝ}
    (h : Tendsto (fun T ↦ p.totalSojourn T / T) atTop (𝓝 c)) :
    Tendsto p.meanPopulation atTop (𝓝 c) := by
  have hsub := h.sub (p.residual_div_tendsto_zero_of_total h)
  rw [sub_zero] at hsub
  exact hsub.congr fun T ↦ by rw [p.little_law_finite T, p.totalSojourn_div T]

/-- **Stidham's sample-path Little's law (`L = λ W`).** Whenever the finite-horizon arrival rate
converges to `rate` and the arrival-cohort mean complete sojourn converges to `W`, the time-average
population converges to `rate * W`. Allows zero arrival rate, simultaneous arrivals, and unordered
departures. -/
theorem little_law {rate W : ℝ}
    (ha : Tendsto p.arrivalRate atTop (𝓝 rate))
    (hw : Tendsto p.meanSojourn atTop (𝓝 W)) :
    Tendsto p.meanPopulation atTop (𝓝 (rate * W)) :=
  p.little_law_of_total ((ha.mul hw).congr fun T ↦ (p.totalSojourn_div T).symm)

end CustomerPath

end TauCeti
