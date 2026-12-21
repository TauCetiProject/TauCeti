/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Probability.Finance.DiscreteTime.Basic
public import TauCeti.Probability.Martingale.Basic

/-!
# Martingale measures and the pricing of attainable claims

For discounted prices `X` of `d` assets, a reference measure `P`, a filtration `ℱ` and a horizon
`T`, the martingale measures are the probability measures `Q ≪ P` under which the price process
stopped at `T`, `t ↦ X (min t T)`, is a martingale; the equivalent martingale measures are those
with also `P ≪ Q`. Prices after `T` play no role.

## Main definitions

* `TauCeti.Finance.martingaleMeasures P ℱ X T`: the absolutely continuous martingale measures.
* `TauCeti.Finance.equivMartingaleMeasures P ℱ X T`: the equivalent martingale measures.

## Main results

* `TauCeti.Finance.convex_martingaleMeasures`, `TauCeti.Finance.convex_equivMartingaleMeasures`:
  both sets are convex for the `ℝ≥0`-module structure of measures.
* `TauCeti.Finance.martingale_sum_simpleGains`, `TauCeti.Finance.condExp_gains_of_martingale`: on
  a finite sample space, if the prices stopped at `T` are a martingale, the gains of adapted
  holdings up to `T` form a martingale, so `Q[gains X H T | ℱ t] = gains X H t` for `t ≤ T`.
* `TauCeti.Finance.integral_eq_and_condExp_eq_of_attainable`: on a finite sample space, if a claim
  `f` equals `a + gains X H T` almost surely under `P` for adapted holdings `H`, then under every
  martingale measure `Q` its mean is `a`, and its conditional expectation given `ℱ t` is
  `a + gains X H t` for every `t ≤ T`. Neither absence of arbitrage, nor `P ≪ Q`, nor
  measurability of `f` is assumed.
* `TauCeti.Finance.noArbitrage_of_mem_equivMartingaleMeasures`: on a finite sample space, an
  equivalent martingale measure excludes arbitrage, the easy half of the first fundamental
  theorem of asset pricing (the converse is in
  `TauCeti.Probability.Finance.DiscreteTime.FundamentalTheorem`).

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, draft version June 2016, Definition 2.2.13, Lemma 2.2.14 and Corollary 2.2.18.
* Mihaly Ruszkai Grasselli, *Lectures on the Foundations of Mathematical Finance*, Fields
  Institute, winter 2010, notes by E. Ha and W. Mnif, Corollary 1.2.8.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- The martingale measures: the probability measures `Q ≪ P` under which the discounted price
process stopped at the horizon `T` is a martingale for `ℱ`. -/
def martingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ Martingale (fun t ↦ X (min t T)) ℱ Q}

/-- The equivalent martingale measures: the martingale measures `Q` with also `P ≪ Q`. -/
def equivMartingaleMeasures (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Set (Measure Ω) :=
  {Q | Q ∈ martingaleMeasures P ℱ X T ∧ P ≪ Q}

/-- Membership in the martingale measures, unfolded. -/
theorem mem_martingaleMeasures_iff : Q ∈ martingaleMeasures P ℱ X T ↔
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ Martingale (fun t ↦ X (min t T)) ℱ Q := (Iff.rfl)

/-- Membership in the equivalent martingale measures, unfolded. -/
theorem mem_equivMartingaleMeasures_iff : Q ∈ equivMartingaleMeasures P ℱ X T ↔
    Q ∈ martingaleMeasures P ℱ X T ∧ P ≪ Q := (Iff.rfl)

/-- A martingale measure is a probability measure. -/
theorem isProbabilityMeasure_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    IsProbabilityMeasure Q :=
  hQ.1

/-- A martingale measure is absolutely continuous with respect to the reference measure. -/
theorem absolutelyContinuous_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    Q ≪ P :=
  hQ.2.1

/-- Under a martingale measure the prices stopped at the horizon are a martingale. -/
theorem martingale_of_mem_martingaleMeasures (hQ : Q ∈ martingaleMeasures P ℱ X T) :
    Martingale (fun t ↦ X (min t T)) ℱ Q :=
  hQ.2.2

/-- If the prices stopped at the horizon form a martingale, each price is known at its date, up
to the horizon. -/
theorem stronglyMeasurable_of_martingale (hM : Martingale (fun t ↦ X (min t T)) ℱ Q)
    {t : ℕ} (ht : t ≤ T) : StronglyMeasurable[ℱ t] (X t) := by
  simpa [min_eq_left ht] using hM.stronglyAdapted t

/-- Every equivalent martingale measure is a martingale measure. -/
theorem equivMartingaleMeasures_subset_martingaleMeasures :
    equivMartingaleMeasures P ℱ X T ⊆ martingaleMeasures P ℱ X T :=
  fun _ hQ ↦ (mem_equivMartingaleMeasures_iff.1 hQ).1

/-- The reference measure is absolutely continuous with respect to every equivalent martingale
measure. -/
theorem absolutelyContinuous_of_mem_equivMartingaleMeasures
    (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) : P ≪ Q :=
  (mem_equivMartingaleMeasures_iff.1 hQ).2

/-- The martingale measures form a convex set. -/
theorem convex_martingaleMeasures : Convex ℝ≥0 (martingaleMeasures P ℱ X T) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b _ _ hab
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQ₁
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQ₂
  refine mem_martingaleMeasures_iff.2 ⟨⟨?_⟩, ?_,
    ((martingale_of_mem_martingaleMeasures hQ₁).smul_measure a).add_measure
      ((martingale_of_mem_martingaleMeasures hQ₂).smul_measure b)⟩
  · simp [← ENNReal.coe_add, hab]
  · exact ((absolutelyContinuous_of_mem_martingaleMeasures hQ₁).smul_left a).add_left
      ((absolutelyContinuous_of_mem_martingaleMeasures hQ₂).smul_left b)

/-- The equivalent martingale measures form a convex set. -/
theorem convex_equivMartingaleMeasures : Convex ℝ≥0 (equivMartingaleMeasures P ℱ X T) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  have hPQ₁ := absolutelyContinuous_of_mem_equivMartingaleMeasures hQ₁
  have hPQ₂ := absolutelyContinuous_of_mem_equivMartingaleMeasures hQ₂
  refine mem_equivMartingaleMeasures_iff.2 ⟨convex_martingaleMeasures
    (equivMartingaleMeasures_subset_martingaleMeasures hQ₁)
    (equivMartingaleMeasures_subset_martingaleMeasures hQ₂) ha hb hab, fun s hs ↦ ?_⟩
  simp only [add_apply, smul_apply, add_eq_zero, smul_eq_zero] at hs
  rcases hs with ⟨rfl | h₁, rfl | h₂⟩
  · simp at hab
  · exact hPQ₂ h₂
  · exact hPQ₁ h₁
  · exact hPQ₁ h₁

/-- On a finite sample space, if the prices stopped at the horizon `T` are a martingale, then
for adapted holdings `H` the coordinatewise elementary integrals up to `T` against the stopped
prices sum to a martingale. Up to `T` this process is the gains process
(`TauCeti.Finance.gains_eq_sum_simpleGains_stopped`). -/
theorem martingale_sum_simpleGains [Finite Ω] [SigmaFiniteFiltration Q ℱ]
    (hX : Martingale (fun t ↦ X (min t T)) ℱ Q) {H : ℕ → Ω → Fin d → ℝ}
    (hH : StronglyAdapted ℱ H) :
    Martingale (∑ i, simpleGains id T (fun s ω ↦ H s ω i) (fun s ω ↦ X (min s T) ω i)) ℱ Q := by
  refine Finset.sum_induction _ (Martingale · ℱ Q) (fun _ _ ↦ Martingale.add)
    (martingale_zero _ ℱ Q) fun i _ ↦ ?_
  -- Each coordinate of the stopped prices is a real martingale, and on a finite sample space
  -- the holdings are bounded.
  refine ((ContinuousLinearMap.proj i).martingale_comp hX).simpleGains_of_bdd (τ := id)
    (monotone_id.monotoneOn _) (fun j _ ↦ (hH j).eval) fun j _ ↦ ?_
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω ↦ |H j ω i|).bddAbove
  exact ⟨C, ae_of_all _ fun ω ↦ hC ⟨ω, rfl⟩⟩

/-- On a finite sample space, if the prices stopped at the horizon `T` are a martingale, the
gains of adapted holdings up to `T` have, given `ℱ t` for `t ≤ T`, the conditional expectation
`gains X H t`. -/
theorem condExp_gains_of_martingale [Finite Ω] [SigmaFiniteFiltration Q ℱ]
    (hX : Martingale (fun t ↦ X (min t T)) ℱ Q) {H : ℕ → Ω → Fin d → ℝ}
    (hH : StronglyAdapted ℱ H) {t : ℕ} (ht : t ≤ T) :
    Q[gains X H T | ℱ t] =ᵐ[Q] gains X H t := by
  rw [gains_eq_sum_simpleGains_stopped X H le_rfl, gains_eq_sum_simpleGains_stopped X H ht]
  exact (martingale_sum_simpleGains hX hH).condExp_ae_eq ht

/-- **Pricing attainable claims.** On a finite sample space, let `Q` be a martingale measure and
let the claim `f` equal `a + gains X H T` `P`-almost surely for adapted holdings `H`. Then the
`Q`-mean of `f` is `a`, and `Q[f | ℱ t] = a + gains X H t` `Q`-almost surely for every `t ≤ T`.
Neither absence of arbitrage, nor `P ≪ Q`, nor measurability of `f` is assumed. -/
theorem integral_eq_and_condExp_eq_of_attainable [Finite Ω]
    (hQ : Q ∈ martingaleMeasures P ℱ X T) {f : Ω → ℝ} {a : ℝ} {H : ℕ → Ω → Fin d → ℝ}
    (hH : StronglyAdapted ℱ H) (hf : f =ᵐ[P] fun ω ↦ a + gains X H T ω) :
    ∫ ω, f ω ∂Q = a ∧ ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := by
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQ
  have hX := martingale_of_mem_martingaleMeasures hQ
  -- `(fun _ ↦ a) + g` unfolds to `fun ω ↦ a + g ω`, so this is `hf` transferred to `Q`.
  have hfQ : f =ᵐ[Q] (fun _ ↦ a) + gains X H T :=
    (absolutelyContinuous_of_mem_martingaleMeasures hQ).ae_le hf
  have hG : Integrable (gains X H T) Q := by
    rw [gains_eq_sum_simpleGains_stopped X H le_rfl]
    exact (martingale_sum_simpleGains hX hH).integrable T
  have hcond : ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := fun t ht ↦ by
    filter_upwards [condExp_congr_ae (m := ℱ t) hfQ, condExp_add (integrable_const a) hG (ℱ t),
      condExp_gains_of_martingale hX hH ht] with ω h₁ h₂ h₃
    rw [h₁, h₂, Pi.add_apply, condExp_const (ℱ.le t), h₃]
  refine ⟨?_, hcond⟩
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hcond 0 (Nat.zero_le T))]
  simp

/-- **An equivalent martingale measure excludes arbitrage.** On a finite sample space, if some
equivalent martingale measure exists, then no adapted holdings have terminal gains that are an
arbitrage. The converse is
`TauCeti.Finance.nonempty_equivMartingaleMeasures_of_noArbitrage`. -/
theorem noArbitrage_of_mem_equivMartingaleMeasures [Finite Ω]
    (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) : NoArbitrage P ℱ X T := by
  refine noArbitrage_def.2 fun H hH harb ↦ ?_
  have hQm := equivMartingaleMeasures_subset_martingaleMeasures hQ
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQm
  obtain ⟨h₀, -⟩ := integral_eq_and_condExp_eq_of_attainable hQm hH
    (f := gains X H T) (a := 0) (by simp)
  have harbQ := (isArbitrage_iff_of_absolutelyContinuous
    (absolutelyContinuous_of_mem_equivMartingaleMeasures hQ)
    (absolutelyContinuous_of_mem_martingaleMeasures hQm)).1 harb
  have hint := integrable_gains (Q := Q)
    (fun s hs ↦ stronglyMeasurable_of_martingale (martingale_of_mem_martingaleMeasures hQm) hs) hH
  exact (harbQ.integral_pos hint).ne' h₀

end TauCeti.Finance
