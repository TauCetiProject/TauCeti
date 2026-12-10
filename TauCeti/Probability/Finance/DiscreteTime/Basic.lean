/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.Arbitrage

/-!
# Discrete-time markets with finitely many assets

A market trades finitely many risky assets, indexed by a finite type `ι`, at the dates
`0, 1, 2, …`. Prices are measured in units of a numéraire: `X t ω : ι → ℝ` is the vector of
discounted prices at time `t`. A strategy holds `H s ω : ι → ℝ` units of the assets over the
period `(s, s + 1]`, chosen with the information available at time `s`, that is, `H` is
`ℱ`-adapted. Its discounted gains up to time `t` are the discrete stochastic integral

`gains X H t = ∑_{s < t} ⟨H s, X (s + 1) - X s⟩`  (`TauCeti.Finance.gains_apply`),

defined as the sum over the assets of the elementary integrals `TauCeti.Finance.simpleGains` of
one-asset simple strategies trading at the dates `0, 1, …, t`.

The market has *no arbitrage* up to the horizon `T` (`TauCeti.Finance.NoArbitrage`) if the
terminal gains of no adapted strategy are an arbitrage of cost `0` in the sense of
`TauCeti.Finance.IsArbitrage`. A *martingale measure* (`TauCeti.Finance.martingaleMeasures`) is a
probability measure `Q ≪ P` under which the prices stopped at `T` form a martingale; it is
*equivalent* (`TauCeti.Finance.equivMartingaleMeasures`) if moreover `P ≪ Q`.

On a finite sample space:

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

* C. Cuchiero, *Mathematical Finance in Discrete Time*, lecture notes, University of Vienna,
  §2.2 (Definitions 2.2.1 and 2.2.13, Lemma 2.2.14, Corollary 2.2.18).
* M. Grasselli, *Discrete-time finance*, lecture notes, McMaster University, §1.2
  (Corollary 1.2.8).
* H. Föllmer, A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed.,
  de Gruyter, 2016, §5.1.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Finance

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-! ### Gains -/

section Gains

variable {X H H₁ H₂ : ℕ → Ω → ι → ℝ} {t : ℕ}

/-- The **discounted gains** up to time `t` of the holdings `H` in the discounted prices `X` of
finitely many assets, where `H s` is held over the period `(s, s + 1]`: the sum over the assets of
the elementary integrals of the one-asset strategies trading at the dates `0, 1, …, t`. It equals
`∑_{s < t} ⟨H s, X (s + 1) - X s⟩` (`TauCeti.Finance.gains_apply`). -/
def gains (X H : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i, simpleGains id t (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t ω

/-- Unfolding lemma for `TauCeti.Finance.gains`. -/
theorem gains_def (X H : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω = ∑ i, simpleGains id t (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t ω :=
  (rfl)

/-- Up to a later horizon `T`, the gains at time `t` are the sum over the assets of the
elementary integrals of the one-asset strategies trading at the dates `0, 1, …, T`, evaluated at
`t`. -/
theorem gains_eq_sum_simpleGains_of_le {T : ℕ} (ht : t ≤ T) (ω : Ω) :
    gains X H t ω = ∑ i, simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t ω := by
  -- At the trading dates `id`, both elementary integrals are the same discrete transform.
  have h : ∀ n, t ≤ n → ∀ i, simpleGains id n (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t ω =
      ∑ s ∈ range t, H s ω i * (X (s + 1) ω i - X s ω i) := fun _ hn _ ↦
    simpleGains_apply_eq_sum (monotone_id.monotoneOn _) hn _ ω
  simp only [gains_def, h t le_rfl, h T ht]

/-- The gains are the discrete stochastic integral `∑_{s < t} ⟨H s, X (s + 1) - X s⟩`. -/
theorem gains_apply (X H : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    gains X H t ω = ∑ s ∈ range t, H s ω ⬝ᵥ (X (s + 1) ω - X s ω) := by
  simp only [gains_def, dotProduct, Pi.sub_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ simpleGains_apply_eq_sum (monotone_id.monotoneOn _) le_rfl _ ω

/-- No gains have accrued at time `0`. -/
@[simp]
theorem gains_zero (X H : ℕ → Ω → ι → ℝ) (ω : Ω) : gains X H 0 ω = 0 := by
  simp [gains_apply]

/-- Over the period `(t, t + 1]` the gains grow by `⟨H t, X (t + 1) - X t⟩`. -/
theorem gains_succ (X H : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    gains X H (t + 1) ω = gains X H t ω + H t ω ⬝ᵥ (X (t + 1) ω - X t ω) := by
  simp only [gains_apply, sum_range_succ]

/-- The gains are additive in the holdings. -/
@[simp]
theorem gains_add (X H₁ H₂ : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    gains X (H₁ + H₂) t ω = gains X H₁ t ω + gains X H₂ t ω := by
  simp only [gains_apply, Pi.add_apply, add_dotProduct, sum_add_distrib]

/-- The gains are homogeneous in the holdings. -/
@[simp]
theorem gains_smul (X H : ℕ → Ω → ι → ℝ) (c : ℝ) (t : ℕ) (ω : Ω) :
    gains X (c • H) t ω = c * gains X H t ω := by
  simp only [gains_apply, Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_sum]

/-- The gains up to time `t` of adapted holdings in prices known at their dates up to `t` are
known at time `t`. -/
theorem stronglyMeasurable_gains {ℱ : Filtration ℕ mΩ}
    (hX : ∀ s ≤ t, StronglyMeasurable[ℱ s] (X s)) (hH : StronglyAdapted ℱ H) :
    StronglyMeasurable[ℱ t] (gains X H t) := by
  simp_rw [funext (gains_apply X H t)]
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
  have hs := mem_range.1 hs
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  exact (((continuous_apply i).comp_stronglyMeasurable (hH s)).mono (ℱ.mono hs.le)).mul
    ((continuous_apply i).comp_stronglyMeasurable
      (((hX _ hs).mono (ℱ.mono hs)).sub ((hX _ hs.le).mono (ℱ.mono hs.le))))

/-- On a finite sample space, the gains of adapted holdings in prices known at their dates are
integrable under every finite measure. -/
theorem integrable_gains [Finite Ω] {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    (hX : ∀ s ≤ t, StronglyMeasurable[ℱ s] (X s)) (hH : StronglyAdapted ℱ H) :
    Integrable (gains X H t) Q :=
  ⟨((stronglyMeasurable_gains hX hH).mono (ℱ.le t)).aestronglyMeasurable, .of_finite⟩

end Gains

/-! ### No arbitrage and martingale measures -/

/-- **No arbitrage** up to the horizon `T`: the discounted terminal gains of no adapted holdings
are an arbitrage of cost `0` under `P`. -/
def NoArbitrage (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ι → ℝ) (T : ℕ) : Prop :=
  ∀ H : ℕ → Ω → ι → ℝ, StronglyAdapted ℱ H → ¬ IsArbitrage P 0 (gains X H T)

/-- Unfolding lemma for `TauCeti.Finance.NoArbitrage`. -/
theorem noArbitrage_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ι → ℝ} {T : ℕ} :
    NoArbitrage P ℱ X T ↔
      ∀ H : ℕ → Ω → ι → ℝ, StronglyAdapted ℱ H → ¬ IsArbitrage P 0 (gains X H T) :=
  Iff.rfl

/-- The **martingale measures** absolutely continuous with respect to `P`: the probability
measures `Q ≪ P` under which the discounted prices stopped at the horizon `T` form a
martingale. -/
def martingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ι → ℝ) (T : ℕ) :
    Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ Martingale (fun t ↦ X (min t T)) ℱ Q}

/-- The **equivalent martingale measures**: the martingale measures `Q` with `P ≪ Q`. -/
def equivMartingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ι → ℝ)
    (T : ℕ) : Set (Measure Ω) :=
  {Q | Q ∈ martingaleMeasures P ℱ X T ∧ P ≪ Q}

section MartingaleMeasures

variable {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ι → ℝ} {T : ℕ}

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

/-- Under a martingale measure each price is known at its date, up to the horizon. -/
theorem stronglyMeasurable_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T)
    {t : ℕ} (ht : t ≤ T) : StronglyMeasurable[ℱ t] (X t) := by
  simpa [min_eq_left ht] using hQ.2.2.stronglyAdapted t

/-- Under a martingale measure each asset's price has, before the horizon, conditional mean
increment zero over the next period. -/
theorem condExp_apply_succ_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T)
    {t : ℕ} (ht : t < T) (i : ι) :
    Q[fun ω ↦ X (t + 1) ω i | ℱ t] =ᵐ[Q] fun ω ↦ X t ω i := by
  have hint : Integrable (X (t + 1)) Q := by
    simpa only [min_eq_left (show t + 1 ≤ T from ht)] using hQ.2.2.integrable (t + 1)
  have hX : Q[X (t + 1) | ℱ t] =ᵐ[Q] X t := by
    simpa only [min_eq_left (show t + 1 ≤ T from ht), min_eq_left ht.le] using
      hQ.2.2.condExp_ae_eq (Nat.le_succ t)
  have hi := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp_condExp_comm hint (m := ℱ t)
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at hi
  filter_upwards [hi, hX] with ω h₁ h₂
  exact h₁.symm.trans (congrFun h₂ i)

end MartingaleMeasures

/-! ### Pricing attainable claims -/

section Pricing

variable [Finite Ω] {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ} {X H : ℕ → Ω → ι → ℝ} {T : ℕ}

/-- Under a martingale measure, the gains of adapted holdings form a martingale up to the
horizon: their conditional expectation given `ℱ t` is the gains up to `t`. -/
theorem condExp_gains_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T)
    (hH : StronglyAdapted ℱ H) {t : ℕ} (ht : t ≤ T) :
    Q[gains X H T | ℱ t] =ᵐ[Q] gains X H t := by
  have := hQ.1
  -- Each asset's elementary integral is a martingale along the dates `0, 1, …, T`.
  have hXm : ∀ i, ∀ j ≤ T, StronglyMeasurable[ℱ j] fun ω ↦ X j ω i := fun i j hj ↦
    (continuous_apply i).comp_stronglyMeasurable
      (stronglyMeasurable_of_mem_martingaleMeasures hQ hj)
  have hHm : ∀ i j, StronglyMeasurable[ℱ j] fun ω ↦ H j ω i := fun i j ↦
    (continuous_apply i).comp_stronglyMeasurable (hH j)
  have hint : ∀ i, ∀ j < T, Integrable
      ((fun ω ↦ H j ω i) * ((fun ω ↦ X (j + 1) ω i) - fun ω ↦ X j ω i)) Q := fun i j hj ↦
    ⟨(((hHm i j).mono (ℱ.le j)).mul (((hXm i _ hj).mono (ℱ.le _)).sub
      ((hXm i _ hj.le).mono (ℱ.le _)))).aestronglyMeasurable, .of_finite⟩
  have hcond : ∀ i, Q[simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) T | ℱ t] =ᵐ[Q]
      simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) t := fun i ↦
    condExp_simpleGains (τ := id) (monotone_id.monotoneOn _) (hXm i)
      (fun j hj ↦ ⟨((hXm i j hj).mono (ℱ.le j)).aestronglyMeasurable, .of_finite⟩)
      (fun j hj ↦ condExp_apply_succ_of_mem_martingaleMeasures hQ hj i)
      (fun j _ ↦ hHm i j) (hint i) ht le_rfl
  -- Sum over the assets.
  have hsum : ∀ s ≤ T, gains X H s =
      ∑ i, simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X s ω i) s := fun s hs ↦ by
    ext ω
    rw [gains_eq_sum_simpleGains_of_le hs, Finset.sum_apply]
  rw [hsum T le_rfl, hsum t ht]
  have hinti : ∀ i ∈ (univ : Finset ι),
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
  have := hQ.1
  have hfQ : f =ᵐ[Q] (fun _ ↦ a) + gains X H T := hQ.2.1.ae_eq hf
  have hG := integrable_gains (Q := Q)
    (fun s hs ↦ stronglyMeasurable_of_mem_martingaleMeasures hQ hs) hH
  have hcond : ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := fun t ht ↦ by
    filter_upwards [condExp_congr_ae (m := ℱ t) hfQ,
      condExp_add (integrable_const a) hG (ℱ t),
      condExp_gains_of_mem_martingaleMeasures hQ hH ht] with ω h₁ h₂ h₃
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
  have := hQ.1.1
  obtain ⟨h₀, -⟩ := integral_eq_and_condExp_eq_of_attainable hQ.1 hH
    (f := gains X H T) (a := 0) (by simp)
  have harbQ := (isArbitrage_iff_of_absolutelyContinuous hQ.2 hQ.1.2.1).1 harb
  have hint := integrable_gains (Q := Q)
    (fun s hs ↦ stronglyMeasurable_of_mem_martingaleMeasures hQ.1 hs) hH
  exact (harbQ.integral_pos hint).ne' h₀

end Pricing

end TauCeti.Finance
