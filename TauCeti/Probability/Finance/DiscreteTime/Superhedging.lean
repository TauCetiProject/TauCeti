/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.Basic

/-!
# Superhedging prices

The superhedging prices of a claim `f` at the horizon `T` are the initial capitals `a` from
which some adapted holdings `H` dominate the claim almost surely: `f ≤ a + gains X H T`.
The set is closed upwards, shrinks as the claim grows, contains the price of every
replication of the claim, and depends only on the null sets of the reference measure.

Two one-period markets show its shape. In the trinomial market with returns `(1, 0, -1)`
the call `(1, 0, 0)` has the superhedging prices `[1/2, ∞)`; with returns `1` and `2` on two
states the market has an arbitrage and every real number is a superhedging price.

For an American claim with a discounted payoff process `Z`, the superhedging prices are the
initial capitals from which some adapted holdings keep the wealth above the payoff at every date
up to `T`, almost surely. The last date alone gives the European superhedging prices of `Z T`.

## Main definitions

* `TauCeti.Finance.superhedgingPrices`: the superhedging prices of a claim.
* `TauCeti.Finance.americanSuperhedgingPrices`: the superhedging prices of an American claim.

## Main results

* `TauCeti.Finance.superhedgingPrices_trinomial_call`: the prices of the trinomial call.
* `TauCeti.Finance.superhedgingPrices_two_point_positive`: with an arbitrage every price
  superhedges.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Remark 2.4.5.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ} {f g : Ω → ℝ} {a b : ℝ}

/-- The superhedging prices of the claim `f`: the initial capitals from which some adapted
holdings dominate `f` almost surely at the horizon `T`. -/
def superhedgingPrices (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) (f : Ω → ℝ) : Set ℝ :=
  {a | ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧ f ≤ᵐ[P] fun ω ↦ a + gains X H T ω}

theorem mem_superhedgingPrices :
    a ∈ superhedgingPrices P ℱ X T f ↔
      ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
        f ≤ᵐ[P] fun ω ↦ a + gains X H T ω := Iff.rfl

/-- More capital still superhedges. -/
theorem mem_superhedgingPrices_of_le (ha : a ∈ superhedgingPrices P ℱ X T f) (hab : a ≤ b) :
    b ∈ superhedgingPrices P ℱ X T f := by
  obtain ⟨H, hH, hf⟩ := ha
  exact ⟨H, hH, hf.trans (.of_forall fun ω ↦ by simpa using hab)⟩

/-- The superhedging prices are closed upwards. -/
theorem upperSet_superhedgingPrices : IsUpperSet (superhedgingPrices P ℱ X T f) :=
  fun _ _ hab ha ↦ mem_superhedgingPrices_of_le ha hab

/-- A larger claim is harder to superhedge. -/
theorem superhedgingPrices_anti (hfg : f ≤ᵐ[P] g) :
    superhedgingPrices P ℱ X T g ⊆ superhedgingPrices P ℱ X T f :=
  fun _ ⟨H, hH, hg⟩ ↦ ⟨H, hH, hfg.trans hg⟩

/-- Claims equal almost surely have the same superhedging prices. -/
theorem superhedgingPrices_congr_ae (hfg : f =ᵐ[P] g) :
    superhedgingPrices P ℱ X T f = superhedgingPrices P ℱ X T g :=
  (superhedgingPrices_anti hfg.symm.le).antisymm (superhedgingPrices_anti hfg.le)

/-- The capital of a replication superhedges. -/
theorem mem_superhedgingPrices_of_ae_eq {H : ℕ → Ω → Fin d → ℝ} (hH : StronglyAdapted ℱ H)
    (hf : f =ᵐ[P] fun ω ↦ a + gains X H T ω) : a ∈ superhedgingPrices P ℱ X T f :=
  ⟨H, hH, hf.le⟩

/-- A superhedge almost surely under `P` is one almost surely under every `Q ≪ P`. -/
theorem superhedgingPrices_subset_of_absolutelyContinuous (hQP : Q ≪ P) :
    superhedgingPrices P ℱ X T f ⊆ superhedgingPrices Q ℱ X T f :=
  fun _ ⟨H, hH, hf⟩ ↦ ⟨H, hH, hQP.ae_le hf⟩

/-- The superhedging prices depend only on the null sets of the reference measure. -/
theorem superhedgingPrices_eq_of_absolutelyContinuous (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    superhedgingPrices P ℱ X T f = superhedgingPrices Q ℱ X T f :=
  (superhedgingPrices_subset_of_absolutelyContinuous hQP).antisymm
    (superhedgingPrices_subset_of_absolutelyContinuous hPQ)

/-! ### American claims -/

/-- The superhedging prices of an American claim with discounted payoff process `Z`: the initial
capitals from which some adapted holdings keep the wealth above the payoff at every date up to
`T`, almost surely. -/
def americanSuperhedgingPrices (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) (Z : ℕ → Ω → ℝ) : Set ℝ :=
  {a | ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
    ∀ t ≤ T, Z t ≤ᵐ[P] fun ω ↦ a + gains X H t ω}

theorem mem_americanSuperhedgingPrices {Z : ℕ → Ω → ℝ} :
    a ∈ americanSuperhedgingPrices P ℱ X T Z ↔
      ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
        ∀ t ≤ T, Z t ≤ᵐ[P] fun ω ↦ a + gains X H t ω := Iff.rfl

/-- More capital still superhedges an American claim. -/
theorem mem_americanSuperhedgingPrices_of_le {Z : ℕ → Ω → ℝ}
    (ha : a ∈ americanSuperhedgingPrices P ℱ X T Z) (hab : a ≤ b) :
    b ∈ americanSuperhedgingPrices P ℱ X T Z := by
  obtain ⟨H, hH, hZ⟩ := ha
  exact ⟨H, hH, fun t ht ↦ (hZ t ht).trans (.of_forall fun ω ↦ by simpa using hab)⟩

/-- Superhedging an American claim superhedges its payoff at the horizon. -/
theorem americanSuperhedgingPrices_subset {Z : ℕ → Ω → ℝ} :
    americanSuperhedgingPrices P ℱ X T Z ⊆ superhedgingPrices P ℱ X T (Z T) :=
  fun _ ⟨H, hH, hZ⟩ ↦ ⟨H, hH, hZ T le_rfl⟩

/-! ### One-period examples -/

/-- The trinomial market: price `1` at time zero and returns `1`, `0`, `-1`. -/
def trinomialPrice (t : ℕ) (ω : Fin 3) (_ : Fin 1) : ℝ :=
  if t = 0 then 1 else 1 + ![1, 0, -1] ω

/-- In the trinomial market with trivial initial information and every state charged, the call
`(X 1 - 1)⁺ = (1, 0, 0)` has the superhedging prices `[1/2, ∞)`: the middle state forces
`a ≥ 0`, the outer states force `a + h ≥ 1` and `a - h ≥ 0`, and `h = 1/2` attains `1/2`. -/
theorem superhedgingPrices_trinomial_call {P : Measure (Fin 3)}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3))} (hℱ : ℱ 0 = ⊥)
    (hP : ∀ ω, P {ω} ≠ 0) :
    superhedgingPrices P ℱ trinomialPrice 1 (fun ω ↦ if ω = 0 then 1 else 0) =
      Set.Ici (1 / 2) := by
  ext a
  simp only [Set.mem_Ici]
  constructor
  · rintro ⟨H, hH, hf⟩
    have hm := hH 0
    rw [hℱ, stronglyMeasurable_bot_iff] at hm
    obtain ⟨c, hc⟩ := hm
    have h0 := (ae_iff_of_countable.mp hf) 0 (hP 0)
    have h2 := (ae_iff_of_countable.mp hf) 2 (hP 2)
    simp [gains_one, hc, trinomialPrice] at h0 h2
    linarith
  · intro ha
    refine ⟨fun _ _ _ ↦ 1 / 2, fun _ ↦ stronglyMeasurable_const, .of_forall fun ω ↦ ?_⟩
    fin_cases ω <;> simp [gains_one, trinomialPrice] <;> linarith

/-- With returns `1` and `2` the long position is an arbitrage, and every capital superhedges
every claim: a large enough long position covers both states. -/
theorem superhedgingPrices_two_point_positive (P : Measure Bool)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (f : Bool → ℝ) :
    superhedgingPrices P ℱ (fun t ω (_ : Fin 1) ↦
      if t = 0 then 0 else if ω then (1 : ℝ) else 2) 1 f = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  set h := |f true - a| + |f false - a|
  refine ⟨fun _ _ _ ↦ h, fun _ ↦ stronglyMeasurable_const, .of_forall fun ω ↦ ?_⟩
  have h1 := le_abs_self (f true - a)
  have h2 := le_abs_self (f false - a)
  have h3 := abs_nonneg (f true - a)
  have h4 := abs_nonneg (f false - a)
  cases ω <;> simp [gains_one, h] <;> linarith

end TauCeti.Finance
