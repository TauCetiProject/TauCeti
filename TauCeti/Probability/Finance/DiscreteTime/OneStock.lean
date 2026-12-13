/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.Basic

/-!
# The one-stock market with a bond

A market with one stock of price `S t` and a bond of positive price `β t` trades at the dates
`0, 1, …, n + 1`. In the discrete-time framework of `TauCeti.Finance.NoArbitrage` the stock is
measured in units of the bond, so the market has the one discounted price `S / β`. The other
description is by self-financing strategies `(a, b)` that hold `a j` shares of stock and `b j`
bonds over `(j, j + 1]` (`TauCeti.Finance.IsSelfFinancing`). The two notions of arbitrage agree:
the discounted market has no arbitrage up to `n + 1` exactly when no self-financing strategy with
stock holdings `a j` known at `j` is an arbitrage from its initial cost to its terminal wealth.

No finiteness of `Ω`, no assumption on `P`, and no measurability of `S`, `β` or the bond holdings
`b` are needed. The proof identifies the discounted terminal wealth of a self-financing strategy
with its discounted initial cost plus the gains from the discounted stock
(`TauCeti.Finance.IsSelfFinancing.discounted_terminal_wealth_eq`), and completes adapted stock
holdings to a self-financing strategy of zero cost with `TauCeti.Finance.selfFinancingBond`.

## Main results

* `TauCeti.Finance.gains_div_eq_simpleGains`: the gains of the discounted market are the
  elementary integral of the stock holdings against the discounted stock.
* `TauCeti.Finance.IsSelfFinancing.isArbitrage_iff_discounted`: arbitrage by a self-financing
  strategy, measured in bonds.
* `TauCeti.Finance.noArbitrage_div_iff_forall_isSelfFinancing`: no arbitrage of the discounted
  market is no arbitrage by self-financing strategies; the two directions are
  `TauCeti.Finance.IsSelfFinancing.not_isArbitrage_of_noArbitrage_div` and
  `TauCeti.Finance.noArbitrage_div_of_forall_isSelfFinancing`.

## References

* C. Cuchiero, *Mathematical Finance in Discrete Time*, lecture notes, University of Vienna,
  Proposition 2.1.9 and Remarks 2.1.11 and 2.2.2.
-/

public section

open MeasureTheory Finset

namespace TauCeti.Finance

variable {Ω : Type*}

/-- The gains of the one-asset market with the discounted price `S / β`, for holdings `H` whose
asset coordinate is `a`, are the elementary integral of `a` against `S / β` on the integer grid
of horizon `t`. -/
theorem gains_div_eq_simpleGains (S β : ℕ → Ω → ℝ) (H : ℕ → Ω → Fin 1 → ℝ) (t : ℕ) (ω : Ω) :
    gains (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) H t ω =
      simpleGains id t (fun s ω ↦ H s ω 0) (S / β) t ω := by
  rw [gains_one_asset]
  rfl

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Arbitrage measured in bonds.** For a self-financing strategy `(a, b)` against a positive
bond `β`, an arbitrage from the cost to the terminal wealth is the same as an arbitrage from the
discounted cost to the discounted cost plus the gains from the discounted stock `S / β`. -/
theorem IsSelfFinancing.isArbitrage_iff_discounted {S β a b : ℕ → Ω → ℝ} {n : ℕ}
    (hβ : ∀ t ≤ n + 1, ∀ ω, 0 < β t ω) (h : IsSelfFinancing id (n + 1) a b S β) :
    IsArbitrage P (fun ω ↦ a 0 ω * S 0 ω + b 0 ω * β 0 ω)
        (fun ω ↦ a n ω * S (n + 1) ω + b n ω * β (n + 1) ω) ↔
      IsArbitrage P (fun ω ↦ (β 0 ω)⁻¹ * (a 0 ω * S 0 ω + b 0 ω * β 0 ω))
        (fun ω ↦ (β 0 ω)⁻¹ * (a 0 ω * S 0 ω + b 0 ω * β 0 ω) +
          simpleGains id (n + 1) a (S / β) (n + 1) ω) := by
  have hτ : MonotoneOn (id : ℕ → ℕ) (Set.Iic (n + 1)) := monotone_id.monotoneOn _
  have hβ' : ∀ t ∈ Set.Icc (id 0) (id (n + 1)), ∀ ω, β t ω ≠ 0 :=
    fun t ht ω ↦ (hβ t ht.2 ω).ne'
  rw [← isArbitrage_mul_iff (c₀ := fun ω ↦ (β 0 ω)⁻¹) (c := fun ω ↦ (β (n + 1) ω)⁻¹)
    (.of_forall fun ω ↦ inv_ne_zero (hβ 0 (Nat.zero_le _) ω).ne')
    (.of_forall fun ω ↦ inv_pos.2 (hβ (n + 1) le_rfl ω))]
  -- Measured in bonds, the terminal wealth is the initial cost plus the discounted gains.
  refine Iff.of_eq (congrArg _ (funext fun ω ↦ ?_))
  simpa only [Pi.mul_apply, inv_mul_eq_div, id_eq] using h.discounted_terminal_wealth_eq hτ hβ' ω

/-- **The one-stock market, first direction.** If the market with the discounted price `S / β`
has no arbitrage up to `n + 1`, then no self-financing strategy with stock holdings `a j` known at
`j` is an arbitrage from its initial cost to its terminal wealth. -/
theorem IsSelfFinancing.not_isArbitrage_of_noArbitrage_div {S β a b : ℕ → Ω → ℝ} {n : ℕ}
    (hβ : ∀ t ≤ n + 1, ∀ ω, 0 < β t ω)
    (hNA : NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) (n + 1))
    (ha : ∀ j < n + 1, StronglyMeasurable[ℱ j] (a j)) (h : IsSelfFinancing id (n + 1) a b S β) :
    ¬ IsArbitrage P (fun ω ↦ a 0 ω * S 0 ω + b 0 ω * β 0 ω)
      (fun ω ↦ a n ω * S (n + 1) ω + b n ω * β (n + 1) ω) := by
  intro harb
  have hτ : MonotoneOn (id : ℕ → ℕ) (Set.Iic (n + 1)) := monotone_id.monotoneOn _
  -- The stock holdings, stopped after `n`, are adapted holdings of the discounted market.
  set H : ℕ → Ω → Fin 1 → ℝ := fun s ω _ ↦ if s < n + 1 then a s ω else 0 with hH
  have hHad : StronglyAdapted ℱ H := fun s ↦ by
    by_cases hs : s < n + 1
    · simp only [hH, hs, ↓reduceIte]
      exact (continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable (ha s hs)
    · simp only [hH, hs, ↓reduceIte]
      exact stronglyMeasurable_const
  have hG : gains (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) H (n + 1) =
      simpleGains id (n + 1) a (S / β) (n + 1) := by
    ext ω
    rw [gains_div_eq_simpleGains]
    exact (simpleGains_apply_eq_sum (τ := id) hτ le_rfl _ ω).trans
      ((sum_congr rfl fun s hs ↦ by simp only [hH, mem_range.1 hs, ↓reduceIte]).trans
        (simpleGains_apply_eq_sum (τ := id) hτ le_rfl _ ω).symm)
  obtain ⟨hcost, hnonneg, hpos⟩ := isArbitrage_iff.1 ((h.isArbitrage_iff_discounted hβ).1 harb)
  -- The discounted wealth is almost surely the gains.
  have hae : (fun ω ↦ (β 0 ω)⁻¹ * (a 0 ω * S 0 ω + b 0 ω * β 0 ω) +
      simpleGains id (n + 1) a (S / β) (n + 1) ω) =ᵐ[P]
        gains (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) H (n + 1) := by
    filter_upwards [hcost] with ω hω
    rw [hG, hω, Pi.zero_apply, zero_add]
  refine noArbitrage_def.1 hNA H hHad (isArbitrage_iff.2 ⟨.rfl, ?_, ?_⟩)
  · filter_upwards [hnonneg, hae] with ω h₁ h₂
    rwa [← h₂]
  · refine hpos.trans_eq (measure_congr ?_)
    filter_upwards [hae] with ω hω
    simp only [hω]

/-- **The one-stock market, second direction.** If no self-financing strategy with stock holdings
`a j` known at `j` is an arbitrage from its initial cost to its terminal wealth, then the market
with the discounted price `S / β` has no arbitrage up to `n + 1`. -/
theorem noArbitrage_div_of_forall_isSelfFinancing {S β : ℕ → Ω → ℝ} {n : ℕ}
    (hβ : ∀ t ≤ n + 1, ∀ ω, 0 < β t ω)
    (h : ∀ a b : ℕ → Ω → ℝ, (∀ j < n + 1, StronglyMeasurable[ℱ j] (a j)) →
        IsSelfFinancing id (n + 1) a b S β →
        ¬ IsArbitrage P (fun ω ↦ a 0 ω * S 0 ω + b 0 ω * β 0 ω)
          (fun ω ↦ a n ω * S (n + 1) ω + b n ω * β (n + 1) ω)) :
    NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) (n + 1) := by
  refine noArbitrage_def.2 fun H hHad harb ↦ ?_
  -- Complete the stock holdings `H j · 0` to a self-financing strategy of zero cost.
  set a : ℕ → Ω → ℝ := fun s ω ↦ H s ω 0
  set b := selfFinancingBond id 0 a S β
  have hsf : IsSelfFinancing id (n + 1) a b S β :=
    isSelfFinancing_selfFinancingBond fun j hj ω ↦ (hβ j hj.le ω).ne'
  have hcost : ∀ ω, a 0 ω * S 0 ω + b 0 ω * β 0 ω = 0 := fun ω ↦
    mul_add_mul_selfFinancingBond_zero (τ := id) (v := 0)
      (fun ω ↦ (hβ 0 (Nat.zero_le _) ω).ne') ω
  refine h a b (fun j _ ↦ (continuous_apply 0).comp_stronglyMeasurable (hHad j)) hsf
    ((hsf.isArbitrage_iff_discounted hβ).2 ?_)
  convert harb using 1 <;> ext ω
  · rw [hcost, mul_zero, Pi.zero_apply]
  · rw [hcost, mul_zero, zero_add, gains_div_eq_simpleGains]

/-- **The one-stock market.** For a stock `S` and a positive bond `β` up to the date `n + 1`, the
market with the discounted price `S / β` has no arbitrage up to `n + 1` if and only if no
self-financing strategy `(a, b)` trading at the dates `0, 1, …, n + 1`, with stock holdings `a j`
known at `j`, is an arbitrage from its initial cost `a 0 S 0 + b 0 β 0` to its terminal wealth
`a n S (n + 1) + b n β (n + 1)`. -/
theorem noArbitrage_div_iff_forall_isSelfFinancing {S β : ℕ → Ω → ℝ} {n : ℕ}
    (hβ : ∀ t ≤ n + 1, ∀ ω, 0 < β t ω) :
    NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦ S t ω / β t ω) (n + 1) ↔
      ∀ a b : ℕ → Ω → ℝ, (∀ j < n + 1, StronglyMeasurable[ℱ j] (a j)) →
        IsSelfFinancing id (n + 1) a b S β →
        ¬ IsArbitrage P (fun ω ↦ a 0 ω * S 0 ω + b 0 ω * β 0 ω)
          (fun ω ↦ a n ω * S (n + 1) ω + b n ω * β (n + 1) ω) :=
  ⟨fun hNA _ _ ha h ↦ h.not_isArbitrage_of_noArbitrage_div hβ hNA ha,
    noArbitrage_div_of_forall_isSelfFinancing hβ⟩

end TauCeti.Finance
