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

For an American claim with a discounted payoff process `Z`, the superhedging prices are the
initial capitals from which some adapted holdings keep the wealth above the payoff at every date
up to `T`, almost surely. The last date alone gives the European superhedging prices of `Z T`.

## Main definitions

* `TauCeti.Finance.superhedgingPrices`: the superhedging prices of a claim.
* `TauCeti.Finance.americanSuperhedgingPrices`: the superhedging prices of an American claim.

## Main results

* `TauCeti.Finance.superhedgingPrices_eq_of_absolutelyContinuous` and
  `TauCeti.Finance.americanSuperhedgingPrices_eq_of_absolutelyContinuous`: the superhedging
  prices depend only on the null sets of the reference measure.
* `TauCeti.Finance.americanSuperhedgingPrices_subset_superhedgingPrices`: superhedging an
  American claim superhedges its payoff at the horizon.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Remark 2.4.5.
* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, §5.2.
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

theorem mem_superhedgingPrices_iff :
    a ∈ superhedgingPrices P ℱ X T f ↔
      ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
        f ≤ᵐ[P] fun ω ↦ a + gains X H T ω := Iff.rfl

/-- Under the zero measure every capital superhedges. -/
@[simp] theorem superhedgingPrices_zero_measure :
    superhedgingPrices (0 : Measure Ω) ℱ X T f = Set.univ := by
  ext a
  simp only [mem_superhedgingPrices_iff, Set.mem_univ, iff_true]
  exact ⟨0, fun _ ↦ stronglyMeasurable_const, by simp [Filter.EventuallyLE]⟩

/-- At horizon zero the superhedging prices are the almost sure upper bounds of the claim. -/
@[simp] theorem superhedgingPrices_zero :
    superhedgingPrices P ℱ X 0 f = {a | f ≤ᵐ[P] fun _ ↦ a} := by
  ext a
  constructor
  · rintro ⟨H, _, hf⟩
    simpa using hf
  · intro hf
    exact ⟨0, fun _ ↦ stronglyMeasurable_const, by simpa using hf⟩

/-- More information permits every superhedge available with a coarser filtration. -/
theorem superhedgingPrices_mono_filtration {𝒢 : Filtration ℕ mΩ} (hle : 𝒢 ≤ ℱ) :
    superhedgingPrices P 𝒢 X T f ⊆ superhedgingPrices P ℱ X T f :=
  fun _ ⟨H, hH, hf⟩ ↦ ⟨H, fun t ↦ (hH t).mono (hle t), hf⟩

/-- More capital still superhedges. -/
theorem mem_superhedgingPrices_of_le (ha : a ∈ superhedgingPrices P ℱ X T f) (hab : a ≤ b) :
    b ∈ superhedgingPrices P ℱ X T f := by
  obtain ⟨H, hH, hf⟩ := ha
  exact ⟨H, hH, hf.trans (.of_forall fun ω ↦ by simpa using hab)⟩

/-- The superhedging prices are closed upwards. -/
theorem isUpperSet_superhedgingPrices : IsUpperSet (superhedgingPrices P ℱ X T f) :=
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
`T`, almost surely (Kevei, §5.2). -/
def americanSuperhedgingPrices (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) (Z : ℕ → Ω → ℝ) : Set ℝ :=
  {a | ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
    ∀ t ≤ T, Z t ≤ᵐ[P] fun ω ↦ a + gains X H t ω}

theorem mem_americanSuperhedgingPrices_iff {Z : ℕ → Ω → ℝ} :
    a ∈ americanSuperhedgingPrices P ℱ X T Z ↔
      ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
        ∀ t ≤ T, Z t ≤ᵐ[P] fun ω ↦ a + gains X H t ω := Iff.rfl

/-- Under the zero measure every capital superhedges an American claim. -/
@[simp] theorem americanSuperhedgingPrices_zero_measure {Z : ℕ → Ω → ℝ} :
    americanSuperhedgingPrices (0 : Measure Ω) ℱ X T Z = Set.univ := by
  ext a
  simp only [mem_americanSuperhedgingPrices_iff, Set.mem_univ, iff_true]
  exact ⟨0, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by simp [Filter.EventuallyLE]⟩

/-- At horizon zero the American superhedging prices are the almost sure upper bounds of the
initial payoff. -/
@[simp] theorem americanSuperhedgingPrices_zero {Z : ℕ → Ω → ℝ} :
    americanSuperhedgingPrices P ℱ X 0 Z = {a | Z 0 ≤ᵐ[P] fun _ ↦ a} := by
  ext a
  constructor
  · rintro ⟨H, _, hZ⟩
    simpa using hZ 0 le_rfl
  · intro hZ
    refine ⟨0, fun _ ↦ stronglyMeasurable_const, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    simpa using hZ

/-- Over one period, an American superhedge is exactly a European superhedge of the
terminal reward whose initial capital also dominates the initial reward almost surely. -/
theorem americanSuperhedgingPrices_one {Z : ℕ → Ω → ℝ} :
    americanSuperhedgingPrices P ℱ X 1 Z =
      {a | Z 0 ≤ᵐ[P] fun _ ↦ a} ∩ superhedgingPrices P ℱ X 1 (Z 1) := by
  ext a
  constructor
  · intro ha
    obtain ⟨H, hH, hZ⟩ := mem_americanSuperhedgingPrices_iff.1 ha
    exact ⟨by simpa using hZ 0 (by omega), ⟨H, hH, hZ 1 le_rfl⟩⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨H, hH, hZ⟩ := mem_superhedgingPrices_iff.1 h1
    refine mem_americanSuperhedgingPrices_iff.2 ⟨H, hH, fun t ht ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simpa using h0
    · exact hZ

/-- More information permits every American superhedge available with a coarser filtration. -/
theorem americanSuperhedgingPrices_mono_filtration {Z : ℕ → Ω → ℝ}
    {𝒢 : Filtration ℕ mΩ} (hle : 𝒢 ≤ ℱ) :
    americanSuperhedgingPrices P 𝒢 X T Z ⊆ americanSuperhedgingPrices P ℱ X T Z :=
  fun _ ⟨H, hH, hZ⟩ ↦ ⟨H, fun t ↦ (hH t).mono (hle t), hZ⟩

/-- More capital still superhedges an American claim. -/
theorem mem_americanSuperhedgingPrices_of_le {Z : ℕ → Ω → ℝ}
    (ha : a ∈ americanSuperhedgingPrices P ℱ X T Z) (hab : a ≤ b) :
    b ∈ americanSuperhedgingPrices P ℱ X T Z := by
  obtain ⟨H, hH, hZ⟩ := ha
  exact ⟨H, hH, fun t ht ↦ (hZ t ht).trans (.of_forall fun ω ↦ by simpa using hab)⟩

/-- The superhedging prices of an American claim are closed upwards. -/
theorem isUpperSet_americanSuperhedgingPrices {Z : ℕ → Ω → ℝ} :
    IsUpperSet (americanSuperhedgingPrices P ℱ X T Z) :=
  fun _ _ hab ha ↦ mem_americanSuperhedgingPrices_of_le ha hab

/-- A larger American claim is harder to superhedge. -/
theorem americanSuperhedgingPrices_anti {Z W : ℕ → Ω → ℝ} (hZW : ∀ t ≤ T, Z t ≤ᵐ[P] W t) :
    americanSuperhedgingPrices P ℱ X T W ⊆ americanSuperhedgingPrices P ℱ X T Z :=
  fun _ ⟨H, hH, hW⟩ ↦ ⟨H, hH, fun t ht ↦ (hZW t ht).trans (hW t ht)⟩

/-- American claims equal almost surely up to the horizon have the same superhedging prices. -/
theorem americanSuperhedgingPrices_congr_ae {Z W : ℕ → Ω → ℝ}
    (hZW : ∀ t ≤ T, Z t =ᵐ[P] W t) :
    americanSuperhedgingPrices P ℱ X T Z = americanSuperhedgingPrices P ℱ X T W :=
  (americanSuperhedgingPrices_anti fun t ht ↦ (hZW t ht).symm.le).antisymm
    (americanSuperhedgingPrices_anti fun t ht ↦ (hZW t ht).le)

/-- An American superhedge almost surely under `P` is one almost surely under every `Q ≪ P`. -/
theorem americanSuperhedgingPrices_subset_of_absolutelyContinuous {Z : ℕ → Ω → ℝ}
    (hQP : Q ≪ P) :
    americanSuperhedgingPrices P ℱ X T Z ⊆ americanSuperhedgingPrices Q ℱ X T Z :=
  fun _ ⟨H, hH, hZ⟩ ↦ ⟨H, hH, fun t ht ↦ hQP.ae_le (hZ t ht)⟩

/-- The superhedging prices of an American claim depend only on the null sets of the reference
measure. -/
theorem americanSuperhedgingPrices_eq_of_absolutelyContinuous {Z : ℕ → Ω → ℝ} (hPQ : P ≪ Q)
    (hQP : Q ≪ P) :
    americanSuperhedgingPrices P ℱ X T Z = americanSuperhedgingPrices Q ℱ X T Z :=
  (americanSuperhedgingPrices_subset_of_absolutelyContinuous hQP).antisymm
    (americanSuperhedgingPrices_subset_of_absolutelyContinuous hPQ)

/-- Superhedging an American claim superhedges its payoff at the horizon. -/
theorem americanSuperhedgingPrices_subset_superhedgingPrices {Z : ℕ → Ω → ℝ} :
    americanSuperhedgingPrices P ℱ X T Z ⊆ superhedgingPrices P ℱ X T (Z T) :=
  fun _ ⟨H, hH, hZ⟩ ↦ ⟨H, hH, hZ T le_rfl⟩

end TauCeti.Finance
