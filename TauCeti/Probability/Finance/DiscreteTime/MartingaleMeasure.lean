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
* `TauCeti.Finance.integral_eq_and_condExp_eq_of_attainable`: on a finite sample space, if a claim
  `f` equals `a + gains X H T` almost surely under `P` for adapted holdings `H`, then under every
  martingale measure `Q` its mean is `a`, and its conditional expectation given `ℱ t` is
  `a + gains X H t` for every `t ≤ T`. Neither absence of arbitrage, nor `P ≪ Q`, nor
  measurability of `f` is assumed.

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

/-- Every equivalent martingale measure is a martingale measure. -/
theorem equivMartingaleMeasures_subset_martingaleMeasures :
    equivMartingaleMeasures P ℱ X T ⊆ martingaleMeasures P ℱ X T :=
  fun _ hQ ↦ hQ.1

/-- The martingale measures form a convex set. -/
theorem convex_martingaleMeasures : Convex ℝ≥0 (martingaleMeasures P ℱ X T) := by
  rintro Q₁ ⟨hp₁, hac₁, hm₁⟩ Q₂ ⟨hp₂, hac₂, hm₂⟩ a b - - hab
  refine ⟨⟨?_⟩, ?_, (hm₁.smul_measure a).add_measure (hm₂.smul_measure b)⟩
  · simp [← ENNReal.coe_add, hab]
  · exact (hac₁.smul_left a).add_left (hac₂.smul_left b)

/-- The equivalent martingale measures form a convex set. -/
theorem convex_equivMartingaleMeasures : Convex ℝ≥0 (equivMartingaleMeasures P ℱ X T) := by
  rintro Q₁ ⟨hQ₁, hPQ₁⟩ Q₂ ⟨hQ₂, hPQ₂⟩ a b ha hb hab
  refine ⟨convex_martingaleMeasures hQ₁ hQ₂ ha hb hab, fun s hs ↦ ?_⟩
  simp only [add_apply, smul_apply, add_eq_zero, smul_eq_zero] at hs
  rcases hs with ⟨rfl | h₁, rfl | h₂⟩
  · simp at hab
  · exact hPQ₂ h₂
  · exact hPQ₁ h₁
  · exact hPQ₁ h₁

/-- Under a martingale measure on a finite sample space, the gains of adapted holdings up to the
horizon `T` have, given `ℱ t` for `t ≤ T`, the conditional expectation `gains X H t`. -/
theorem condExp_gains_of_mem_martingaleMeasures [Finite Ω]
    (hQ : Q ∈ martingaleMeasures P ℱ X T) {H : ℕ → Ω → Fin d → ℝ} (hH : StronglyAdapted ℱ H)
    {t : ℕ} (ht : t ≤ T) : Q[gains X H T | ℱ t] =ᵐ[Q] gains X H t := by
  have := hQ.1
  -- Up to the horizon, the gains are those of the stopped prices.
  have hstop : ∀ u ≤ T, gains X H u = gains (fun s ↦ X (min s T)) H u := fun u hu ↦
    gains_congr_price fun s hs ↦ by rw [min_eq_left (hs.trans hu)]
  rw [hstop T le_rfl, hstop t ht, gains_eq_sum_simpleGains _ _ le_rfl,
    gains_eq_sum_simpleGains _ _ ht]
  -- Each coordinate of the stopped prices is a real martingale.
  have hcoord (i : Fin d) : Martingale (fun s ω ↦ X (min s T) ω i) ℱ Q :=
    (ContinuousLinearMap.proj i).martingale_comp hQ.2.2
  have hint (i : Fin d) (j : ℕ) : Integrable ((fun ω ↦ H j ω i) *
      ((fun ω ↦ X (min (j + 1) T) ω i) - fun ω ↦ X (min j T) ω i)) Q :=
    ⟨(((hH j).eval (i := i)).mono (ℱ.le j)).aestronglyMeasurable.mul
      (((hcoord i).integrable _).sub ((hcoord i).integrable _)).aestronglyMeasurable,
      .of_finite⟩
  -- The coordinate gains, as elementary integrals of a martingale, are integrable martingales.
  set G : Fin d → ℕ → Ω → ℝ := fun i ↦
    simpleGains id T (fun j ω ↦ H j ω i) (fun s ω ↦ X (min s T) ω i)
  have hGi (i : Fin d) : Integrable (G i T) Q := by
    refine integrable_simpleGains (τ := id) (monotone_id.monotoneOn _) (fun j _ ↦ ?_) le_rfl
    exact hint i j
  have hi (i : Fin d) : Q[G i T | ℱ t] =ᵐ[Q] G i t := by
    refine condExp_simpleGains (τ := id) (monotone_id.monotoneOn _) (fun j _ ↦ ?_)
      (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_) ht le_rfl
    exacts [(hcoord i).stronglyAdapted j, (hcoord i).integrable j,
      (hcoord i).condExp_ae_eq j.le_succ, (hH j).eval, hint i j]
  filter_upwards [condExp_finsetSum (fun i _ ↦ hGi i) (ℱ t),
    (Filter.eventually_all_finset univ).2 fun i _ ↦ hi i] with ω h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl h₂

/-- **Pricing attainable claims.** On a finite sample space, let `Q` be a martingale measure and
let the claim `f` equal `a + gains X H T` `P`-almost surely for adapted holdings `H`. Then the
`Q`-mean of `f` is `a`, and `Q[f | ℱ t] = a + gains X H t` `Q`-almost surely for every `t ≤ T`.
Neither absence of arbitrage, nor `P ≪ Q`, nor measurability of `f` is assumed. -/
theorem integral_eq_and_condExp_eq_of_attainable [Finite Ω]
    (hQ : Q ∈ martingaleMeasures P ℱ X T) {f : Ω → ℝ} {a : ℝ} {H : ℕ → Ω → Fin d → ℝ}
    (hH : StronglyAdapted ℱ H) (hf : f =ᵐ[P] fun ω ↦ a + gains X H T ω) :
    ∫ ω, f ω ∂Q = a ∧ ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := by
  have := hQ.1
  -- `(fun _ ↦ a) + g` unfolds to `fun ω ↦ a + g ω`, so this is `hf` transferred to `Q`.
  have hfQ : f =ᵐ[Q] (fun _ ↦ a) + gains X H T := hQ.2.1.ae_le hf
  have hG : Integrable (gains X H T) Q := by
    rw [gains_congr_price (Y := fun s ↦ X (min s T)) fun s hs ↦ by rw [min_eq_left hs]]
    exact ⟨((stronglyMeasurable_gains (fun s _ ↦ hQ.2.2.stronglyAdapted s)
      (fun s _ ↦ hH s)).mono (ℱ.le T)).aestronglyMeasurable, .of_finite⟩
  have hcond : ∀ t ≤ T, Q[f | ℱ t] =ᵐ[Q] fun ω ↦ a + gains X H t ω := fun t ht ↦ by
    filter_upwards [condExp_congr_ae (m := ℱ t) hfQ, condExp_add (integrable_const a) hG (ℱ t),
      condExp_gains_of_mem_martingaleMeasures hQ hH ht] with ω h₁ h₂ h₃
    rw [h₁, h₂, Pi.add_apply, condExp_const (ℱ.le t), h₃]
  refine ⟨?_, hcond⟩
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hcond 0 (Nat.zero_le T))]
  simp

end TauCeti.Finance
