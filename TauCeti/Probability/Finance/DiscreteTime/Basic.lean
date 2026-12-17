/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.Finite
public import TauCeti.Probability.Finance.Arbitrage
import TauCeti.Probability.Martingale.Basic

/-!
# Discrete-time markets with finitely many assets

Holdings `H s` are chosen at time `s` and held over `(s, s + 1]`. The discounted gains
`gains X H t` sum the elementary integrals `simpleGains` over the assets. They are also the
sum of the scalar products of holdings with price increments. Gains are linear in holdings,
known at the current trading date, and depend only on prices and holdings up to that date.

`NoArbitrage P ℱ X T` excludes adapted holdings whose terminal gains are an `IsArbitrage`
of zero cost. Equivalently, every almost surely nonnegative terminal gain vanishes almost
surely. The definition uses the null sets of `P`, so zero-mass states do not create arbitrage.
No finiteness of the sample space or probability assumption is needed for this basic API.

A *martingale measure* (`TauCeti.Finance.martingaleMeasures`) is a probability measure `Q ≪ P`
under which the prices stopped at `T` form a martingale; it is *equivalent*
(`TauCeti.Finance.equivMartingaleMeasures`) if moreover `P ≪ Q`. On a finite sample space:

* the price of an attainable claim is its mean under every martingale measure, and its
  replicating wealth is its conditional expectation
  (`TauCeti.Finance.integral_eq_and_condExp_eq_of_attainable`);
* an equivalent martingale measure excludes arbitrage
  (`TauCeti.Finance.noArbitrage_of_mem_equivMartingaleMeasures`), the easy half of the first
  fundamental theorem of asset pricing. The converse is in
  `TauCeti.Probability.Finance.DiscreteTime.FundamentalTheorem`.

No point of the sample space needs positive mass, singletons need not be measurable, and the
filtration is arbitrary.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Definitions 2.2.1 and 2.2.13, the discrete stochastic integral in §2.2,
  Lemma 2.2.14 and Corollary 2.2.18.
* M. R. Grasselli, *Lectures on the Foundations of Mathematical Finance*, Fields Institute,
  winter 2010, notes by E. Ha and W. Mnif,
  https://av.fields.utoronto.ca/programs/scientific/09-10/finance/courses/foundations1.pdf,
  §1.2 (Corollary 1.2.8).
* H. Föllmer, A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed.,
  de Gruyter, 2016, §5.1.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ}

/-- Discounted gains of `d` assets up to time `t`. The holding `H s` is held over
`(s, s + 1]`; each coordinate is Tau Ceti's elementary integral on the integer grid. -/
def gains (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i, simpleGains id t (fun s ω ↦ H s ω i) (fun s ω ↦ X s ω i) t ω

/-- The coordinatewise elementary-integral formula for discounted gains. -/
theorem gains_def (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω =
      ∑ i, simpleGains id t (fun s ω ↦ H s ω i) (fun s ω ↦ X s ω i) t ω := (rfl)

/-- Gains are the discrete stochastic integral: sum over dates, then over assets. -/
theorem gains_eq_sum (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω = ∑ s ∈ range t, ∑ i, H s ω i * (X (s + 1) ω i - X s ω i) := by
  rw [gains_def, ← sum_comm]
  exact sum_congr rfl fun i _ ↦
    simpleGains_apply_eq_sum (τ := id) (monotone_id.monotoneOn _) le_rfl _ _

/-- Gains as the sum over dates of the scalar products of holdings with price increments. -/
theorem gains_eq_sum_dotProduct (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω = ∑ s ∈ range t, H s ω ⬝ᵥ (X (s + 1) ω - X s ω) := by
  simp only [gains_eq_sum, dotProduct, Pi.sub_apply]

/-- Up to a later horizon `T`, the gains at time `t` are the sum over the assets of the
elementary integrals of the one-asset strategies trading at the dates `0, 1, …, T`, evaluated at
`t`. -/
theorem gains_eq_sum_simpleGains_of_le {X H : ℕ → Ω → Fin d → ℝ} {t T : ℕ} (ht : t ≤ T)
    (ω : Ω) :
    gains X H t ω = ∑ i, simpleGains id T (fun s ω ↦ H s ω i) (fun s ω ↦ X s ω i) t ω := by
  -- At the trading dates `id`, both elementary integrals are the same discrete transform.
  have h : ∀ n, t ≤ n → ∀ i, simpleGains id n (fun s ω ↦ H s ω i) (fun s ω ↦ X s ω i) t ω =
      ∑ s ∈ range t, H s ω i * (X (s + 1) ω i - X s ω i) := fun _ hn _ ↦
    simpleGains_apply_eq_sum (monotone_id.monotoneOn _) hn _ ω
  simp only [gains_def, h t le_rfl, h T ht]

/-- No gains have accrued at time zero. -/
@[simp] theorem gains_zero (X H : ℕ → Ω → Fin d → ℝ) : gains X H 0 = 0 := by
  ext ω
  simp [gains_eq_sum]

/-- The next gain is the current holding times the next price increment. -/
theorem gains_succ (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    gains X H (t + 1) ω = gains X H t ω +
      ∑ i, H t ω i * (X (t + 1) ω i - X t ω i) := by
  simp only [gains_eq_sum, sum_range_succ]

/-- In one period the holding is the one chosen at time zero. -/
@[simp] theorem gains_one (X H : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    gains X H 1 ω = ∑ i, H 0 ω i * (X 1 ω i - X 0 ω i) := by
  simp [gains_eq_sum]

/-- With one asset, gains are precisely the existing elementary integral. -/
theorem gains_one_asset (X H : ℕ → Ω → Fin 1 → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω = simpleGains id t (fun s ω ↦ H s ω 0) (fun s ω ↦ X s ω 0) t ω := by
  simp [gains_def]

/-- With no assets there are no gains. -/
@[simp] theorem gains_fin_zero (X H : ℕ → Ω → Fin 0 → ℝ) (t : ℕ) :
    gains X H t = 0 := by
  ext ω
  simp [gains_def]

/-- Zero holdings have zero gains. -/
@[simp] theorem gains_zero_holdings (X : ℕ → Ω → Fin d → ℝ) (t : ℕ) :
    gains X 0 t = 0 := by
  ext ω
  simp [gains_eq_sum]

/-- Adding holdings adds their gains. -/
@[simp] theorem gains_add (X H K : ℕ → Ω → Fin d → ℝ) (t : ℕ) :
    gains X (H + K) t = gains X H t + gains X K t := by
  ext ω
  simp [gains_eq_sum, add_mul, sum_add_distrib]

/-- Scaling holdings scales their gains. -/
@[simp] theorem gains_smul (X H : ℕ → Ω → Fin d → ℝ) (c : ℝ) (t : ℕ) :
    gains X (c • H) t = c • gains X H t := by
  ext ω
  simp [gains_eq_sum, mul_assoc, mul_sum]

/-- Reversing all holdings reverses the gains. -/
@[simp] theorem gains_neg (X H : ℕ → Ω → Fin d → ℝ) (t : ℕ) :
    gains X (-H) t = -gains X H t := by
  simpa only [neg_one_smul] using gains_smul X H (-1) t

/-- Subtracting holdings subtracts their gains. -/
@[simp] theorem gains_sub (X H K : ℕ → Ω → Fin d → ℝ) (t : ℕ) :
    gains X (H - K) t = gains X H t - gains X K t := by
  simp only [sub_eq_add_neg, gains_add, gains_neg]

/-- Only holdings strictly before `t` affect the gains at `t`. -/
theorem gains_congr_holdings {X H K : ℕ → Ω → Fin d → ℝ} {t : ℕ}
    (h : ∀ s < t, H s = K s) : gains X H t = gains X K t := by
  ext ω
  simp only [gains_eq_sum]
  exact sum_congr rfl fun s hs ↦ by rw [h s (mem_range.mp hs)]

/-- Only prices up to and including `t` affect the gains at `t`. -/
theorem gains_congr_price {X Y H : ℕ → Ω → Fin d → ℝ} {t : ℕ}
    (h : ∀ s ≤ t, X s = Y s) : gains X H t = gains Y H t := by
  ext ω
  simp only [gains_eq_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [h (s + 1) (mem_range.mp hs), h s (mem_range.mp hs).le]

/-- Up to a horizon `T`, the gains are those of the prices stopped at `T`. -/
theorem gains_eq_gains_stopped (X H : ℕ → Ω → Fin d → ℝ) {t T : ℕ} (htT : t ≤ T) :
    gains X H t = gains (fun s ↦ X (min s T)) H t :=
  gains_congr_price fun s hs ↦ by rw [min_eq_left (hs.trans htT)]

/-- If prices have no increments almost surely, every strategy has zero gains almost surely.
The exceptional null set may depend on the date. -/
theorem gains_ae_eq_zero_of_ae_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X H : ℕ → Ω → Fin d → ℝ} {t : ℕ}
    (hX : ∀ s < t, X (s + 1) =ᵐ[P] X s) : gains X H t =ᵐ[P] 0 := by
  filter_upwards [(Filter.eventually_all_finset (range t)).2 fun s hs ↦ hX s (mem_range.mp hs)]
    with ω hω
  rw [gains_eq_sum]
  exact sum_eq_zero fun s hs ↦ by simp [hω s hs]

/-- Up to a horizon `n`, the gains at `t ≤ n` are the elementary integrals of the strategy that
trades at the dates `0, 1, …, n`, evaluated at `t`. -/
theorem gains_eq_sum_simpleGains (X H : ℕ → Ω → Fin d → ℝ) {t n : ℕ} (htn : t ≤ n) :
    gains X H t = ∑ i, simpleGains id n (fun s ω ↦ H s ω i) (fun s ω ↦ X s ω i) t := by
  ext ω
  rw [gains_def, Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦
    (simpleGains_apply_eq_sum (τ := id) (a := fun s ω ↦ H s ω i) (monotone_id.monotoneOn _)
      le_rfl _ ω).trans (simpleGains_apply_eq_sum (τ := id) (a := fun s ω ↦ H s ω i)
        (monotone_id.monotoneOn _) htn (fun s ω ↦ X s ω i) ω).symm

/-- Up to `T`, gains equal the sum of the coordinatewise elementary integrals against
the stopped prices, evaluated at `t`. -/
theorem gains_eq_sum_simpleGains_stopped (X H : ℕ → Ω → Fin d → ℝ) {t T : ℕ} (ht : t ≤ T) :
    gains X H t = (∑ i, simpleGains id T (fun s ω ↦ H s ω i) (fun s ω ↦ X (min s T) ω i)) t := by
  rw [gains_eq_gains_stopped X H ht, gains_eq_sum_simpleGains _ _ ht, Finset.sum_apply]

section Measurability

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {X H : ℕ → Ω → Fin d → ℝ} {t : ℕ}

/-- Gains at a trading date are known at that date. Only adaptedness up to that date is
required; holdings at the date itself play no role. -/
theorem stronglyMeasurable_gains (hX : ∀ s ≤ t, StronglyMeasurable[ℱ s] (X s))
    (hH : ∀ s < t, StronglyMeasurable[ℱ s] (H s)) :
    StronglyMeasurable[ℱ t] (gains X H t) := by
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    stronglyMeasurable_simpleGains (monotone_id.monotoneOn _)
      (fun s hs ↦ (hX s hs).eval) (fun s hs ↦ (hH s hs).eval) le_rfl

/-- Adapted prices and holdings have adapted gains. -/
theorem stronglyAdapted_gains (hX : StronglyAdapted ℱ X) (hH : StronglyAdapted ℱ H) :
    StronglyAdapted ℱ (gains X H) :=
  fun _ ↦ stronglyMeasurable_gains (fun s _ ↦ hX s) (fun s _ ↦ hH s)

/-- On a finite sample space, the gains of adapted holdings in prices known at their dates are
integrable under every finite measure. -/
theorem integrable_gains [Finite Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (hX : ∀ s ≤ t, StronglyMeasurable[ℱ s] (X s)) (hH : StronglyAdapted ℱ H) :
    Integrable (gains X H t) Q :=
  ((stronglyMeasurable_gains hX fun s _ ↦ hH s).mono (ℱ.le t)).aestronglyMeasurable
    |>.integrable_of_finite

end Measurability

section NoArbitrage

variable {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- No adapted holdings produce an arbitrage of zero cost from discounted terminal gains. -/
def NoArbitrage (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Prop :=
  ∀ H, StronglyAdapted ℱ H → ¬IsArbitrage P 0 (gains X H T)

/-- Unfolding no arbitrage in terms of adapted holdings and the existing arbitrage predicate. -/
theorem noArbitrage_def : NoArbitrage P ℱ X T ↔
    ∀ H, StronglyAdapted ℱ H → ¬IsArbitrage P 0 (gains X H T) := (Iff.rfl)

/-- No arbitrage says that nonnegative gains have zero probability of being positive. -/
theorem noArbitrage_iff : NoArbitrage P ℱ X T ↔
    ∀ H, StronglyAdapted ℱ H → 0 ≤ᵐ[P] gains X H T → P {ω | 0 < gains X H T ω} = 0 := by
  simp only [NoArbitrage, isArbitrage_iff, Filter.EventuallyEq.refl, true_and,
    not_and, not_lt, nonpos_iff_eq_zero]

/-- No arbitrage is equivalent to every nonnegative attainable gain vanishing almost surely. -/
theorem noArbitrage_iff_ae_eq_zero : NoArbitrage P ℱ X T ↔
    ∀ H, StronglyAdapted ℱ H → 0 ≤ᵐ[P] gains X H T → gains X H T =ᵐ[P] 0 := by
  rw [noArbitrage_iff]
  constructor
  · intro h H hH hnonneg
    have hnonpos : gains X H T ≤ᵐ[P] 0 := by
      simpa only [Filter.EventuallyLE, Pi.zero_apply, ae_iff, not_le] using h H hH hnonneg
    exact hnonpos.antisymm hnonneg
  · intro h H hH hnonneg
    have heq : {ω | 0 < gains X H T ω} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [h H hH hnonneg] with ω hω
      simp [hω]
    rw [measure_congr heq, measure_empty]

/-- There is no arbitrage when the horizon is zero. -/
@[simp] theorem noArbitrage_zero (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → Fin d → ℝ) : NoArbitrage P ℱ X 0 := by
  rw [noArbitrage_iff_ae_eq_zero]
  simp

/-- There is no arbitrage in a market with no risky assets. -/
@[simp] theorem noArbitrage_fin_zero (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → Fin 0 → ℝ) (T : ℕ) : NoArbitrage P ℱ X T := by
  rw [noArbitrage_iff_ae_eq_zero]
  simp

/-- A zero reference measure admits no arbitrage. -/
@[simp] theorem noArbitrage_zero_measure (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → Fin d → ℝ) (T : ℕ) : NoArbitrage 0 ℱ X T := by
  simp [NoArbitrage, isArbitrage_iff]

/-- No arbitrage depends only on the null sets of the reference measure. -/
theorem noArbitrage_iff_of_absolutelyContinuous (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    NoArbitrage P ℱ X T ↔ NoArbitrage Q ℱ X T := by
  simp only [NoArbitrage, isArbitrage_iff_of_absolutelyContinuous hPQ hQP]

/-- Price increments supported on null states cannot produce arbitrage. -/
theorem noArbitrage_of_ae_eq (hX : ∀ s < T, X (s + 1) =ᵐ[P] X s) :
    NoArbitrage P ℱ X T := by
  rw [noArbitrage_iff_ae_eq_zero]
  exact fun H _ _ ↦ gains_ae_eq_zero_of_ae_eq hX

/-- Giving traders less information preserves no arbitrage. -/
theorem NoArbitrage.mono_filtration (h : NoArbitrage P ℱ X T) {𝒢 : Filtration ℕ mΩ}
    (hle : 𝒢 ≤ ℱ) : NoArbitrage P 𝒢 X T :=
  fun H hH ↦ h H fun t ↦ (hH t).mono (hle t)

end NoArbitrage

/-! ### Martingale measures -/

section MartingaleMeasures

variable {mΩ : MeasurableSpace Ω}

/-- The **martingale measures** absolutely continuous with respect to `P`: the probability
measures `Q ≪ P` under which the discounted prices stopped at the horizon `T` form a
martingale. -/
def martingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ Martingale (fun t ↦ X (min t T)) ℱ Q}

/-- The **equivalent martingale measures**: the martingale measures `Q` with `P ≪ Q`. -/
def equivMartingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Set (Measure Ω) :=
  {Q | Q ∈ martingaleMeasures P ℱ X T ∧ P ≪ Q}

variable {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- Unfolding lemma for `TauCeti.Finance.martingaleMeasures`. -/
theorem mem_martingaleMeasures_iff :
    Q ∈ martingaleMeasures P ℱ X T ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ Martingale (fun t ↦ X (min t T)) ℱ Q :=
  Iff.rfl

/-- Unfolding lemma for `TauCeti.Finance.equivMartingaleMeasures`. -/
theorem mem_equivMartingaleMeasures_iff :
    Q ∈ equivMartingaleMeasures P ℱ X T ↔ Q ∈ martingaleMeasures P ℱ X T ∧ P ≪ Q :=
  Iff.rfl

/-- Every equivalent martingale measure is a martingale measure. -/
theorem equivMartingaleMeasures_subset_martingaleMeasures :
    equivMartingaleMeasures P ℱ X T ⊆ martingaleMeasures P ℱ X T :=
  fun _ hQ ↦ hQ.1

/-- The reference measure is absolutely continuous with respect to an equivalent martingale
measure. -/
theorem absolutelyContinuous_rev_of_mem_equivMartingaleMeasures
    (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) : P ≪ Q :=
  hQ.2

/-- A martingale measure is a probability measure. -/
theorem isProbabilityMeasure_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    IsProbabilityMeasure Q :=
  hQ.1

/-- A martingale measure is absolutely continuous with respect to the reference measure. -/
theorem absolutelyContinuous_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    Q ≪ P :=
  hQ.2.1

/-- Under a martingale measure the prices stopped at the horizon form a martingale. -/
theorem martingale_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    Martingale (fun t ↦ X (min t T)) ℱ Q :=
  hQ.2.2

/-- If the prices stopped at the horizon form a martingale, each price is known at its date, up
to the horizon. -/
theorem stronglyMeasurable_of_martingale (hM : Martingale (fun t ↦ X (min t T)) ℱ Q)
    {t : ℕ} (ht : t ≤ T) : StronglyMeasurable[ℱ t] (X t) := by
  simpa [min_eq_left ht] using hM.stronglyAdapted t

/-- If the prices stopped at the horizon form a martingale, each asset's price has, before the
horizon, conditional mean increment zero over the next period. -/
theorem condExp_apply_succ_of_martingale (hM : Martingale (fun t ↦ X (min t T)) ℱ Q)
    {t : ℕ} (ht : t < T) (i : Fin d) :
    Q[fun ω ↦ X (t + 1) ω i | ℱ t] =ᵐ[Q] fun ω ↦ X t ω i := by
  simpa only [min_eq_left (Nat.add_one_le_of_lt ht), min_eq_left ht.le,
    ContinuousLinearMap.proj_apply] using
    ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).martingale_comp hM).condExp_ae_eq
      (Nat.le_succ t)

end MartingaleMeasures

/-! ### Pricing attainable claims -/

section Pricing

variable [Finite Ω] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X H : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- On a finite sample space, if the prices stopped at the horizon form a martingale under a
finite measure `Q`, the gains of adapted holdings form a martingale up to the horizon: their
conditional expectation given `ℱ t` is the gains up to `t`. -/
theorem condExp_gains_of_martingale [IsFiniteMeasure Q]
    (hM : Martingale (fun t ↦ X (min t T)) ℱ Q) (hH : StronglyAdapted ℱ H) {t : ℕ} (ht : t ≤ T) :
    Q[gains X H T | ℱ t] =ᵐ[Q] gains X H t := by
  -- Each asset's elementary integral is a martingale along the dates `0, 1, …, T`.
  have hXm : ∀ i, ∀ j ≤ T, StronglyMeasurable[ℱ j] fun ω ↦ X j ω i := fun i j hj ↦
    (continuous_apply i).comp_stronglyMeasurable
      (stronglyMeasurable_of_martingale hM hj)
  have hHm : ∀ i j, StronglyMeasurable[ℱ j] fun ω ↦ H j ω i := fun i j ↦
    (continuous_apply i).comp_stronglyMeasurable (hH j)
  have hint : ∀ i, ∀ j < T, Integrable
      ((fun ω ↦ H j ω i) * ((fun ω ↦ X (j + 1) ω i) - fun ω ↦ X j ω i)) Q := fun i j hj ↦
    (((hHm i j).mono (ℱ.le j)).mul (((hXm i _ hj).mono (ℱ.le _)).sub
      ((hXm i _ hj.le).mono (ℱ.le _)))).aestronglyMeasurable.integrable_of_finite
  have hcond : ∀ i, Q[simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) T | ℱ t] =ᵐ[Q]
      simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t := fun i ↦
    condExp_simpleGains (τ := id) (monotone_id.monotoneOn _) (hXm i)
      (fun j hj ↦ ((hXm i j hj).mono (ℱ.le j)).aestronglyMeasurable.integrable_of_finite)
      (fun j hj ↦ condExp_apply_succ_of_martingale hM hj i)
      (fun j _ ↦ hHm i j) (hint i) ht le_rfl
  -- Sum over the assets.
  have hsum : ∀ s ≤ T, gains X H s =
      ∑ i, simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) s := fun s hs ↦ by
    ext ω
    rw [gains_eq_sum_simpleGains_of_le hs, Finset.sum_apply]
  rw [hsum T le_rfl, hsum t ht]
  have hinti : ∀ i ∈ (univ : Finset (Fin d)),
      Integrable (simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) T) Q :=
    fun i _ ↦ integrable_simpleGains (τ := id) (monotone_id.monotoneOn _) (hint i) le_rfl
  filter_upwards [condExp_finsetSum hinti (ℱ t),
    (Filter.eventually_all_finset univ).2 fun i _ ↦ hcond i] with ω h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl h₂

/-- **Pricing an attainable claim.** On a finite sample space, if the claim `f` is replicated
almost surely by the initial capital `a` and the adapted holdings `H`, then under every martingale
measure `Q ≪ P` its mean is `a` and its conditional expectation given `ℱ t` is the replicating
wealth `a + gains X H t`, for every `t ≤ T`. No absence of arbitrage, equivalence of `Q` or
measurability of `f` is assumed. -/
theorem integral_eq_and_condExp_eq_of_attainable (hQ : Q ∈ martingaleMeasures P ℱ X T)
    {f : Ω → ℝ} {a : ℝ} (hH : StronglyAdapted ℱ H) (hf : f =ᵐ[P] fun ω ↦ a + gains X H T ω) :
    ∫ ω, f ω ∂Q = a ∧ ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := by
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQ
  have hfQ : f =ᵐ[Q] (fun _ ↦ a) + gains X H T :=
    (absolutelyContinuous_of_mem_martingaleMeasures hQ).ae_eq hf
  have hM := martingale_of_mem_martingaleMeasures hQ
  have hG := integrable_gains (Q := Q) (fun s hs ↦ stronglyMeasurable_of_martingale hM hs) hH
  have hcond : ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := fun t ht ↦ by
    filter_upwards [condExp_congr_ae (m := ℱ t) hfQ,
      condExp_add (integrable_const a) hG (ℱ t),
      condExp_gains_of_martingale hM hH ht] with ω h₁ h₂ h₃
    rw [h₁, h₂, Pi.add_apply, condExp_const (ℱ.le t), h₃]
  refine ⟨?_, hcond⟩
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hcond 0 (Nat.zero_le T))]
  simp

/-- **An equivalent martingale measure excludes arbitrage.** On a finite sample space, if some
equivalent martingale measure exists, then no adapted holdings have terminal gains that are an
arbitrage. -/
theorem noArbitrage_of_mem_equivMartingaleMeasures (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) :
    NoArbitrage P ℱ X T := by
  intro H hH harb
  have hQm := equivMartingaleMeasures_subset_martingaleMeasures hQ
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQm
  obtain ⟨h₀, -⟩ := integral_eq_and_condExp_eq_of_attainable hQm hH
    (f := gains X H T) (a := 0) (by simp)
  have harbQ := (isArbitrage_iff_of_absolutelyContinuous
    (absolutelyContinuous_rev_of_mem_equivMartingaleMeasures hQ)
    (absolutelyContinuous_of_mem_martingaleMeasures hQm)).1 harb
  have hint := integrable_gains (Q := Q)
    (fun s hs ↦ stronglyMeasurable_of_martingale (martingale_of_mem_martingaleMeasures hQm) hs) hH
  exact (harbQ.integral_pos hint).ne' h₀

end Pricing

end TauCeti.Finance
