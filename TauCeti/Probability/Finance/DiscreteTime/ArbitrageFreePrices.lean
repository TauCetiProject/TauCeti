/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.FundamentalTheorem
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# Arbitrage-free prices

On a finite sample space, for a probability measure, prices known at their dates and a trivial
initial σ-algebra, a number `a` is an arbitrage-free price of a claim `f` known at the horizon,
that is, some price process of `f` starting at `a` and ending at `f` can be added to the market
without creating an arbitrage, if and only if `a` is the mean of `f` under some equivalent
martingale measure.

## Main results

* `TauCeti.Finance.exists_noArbitrage_snoc_iff`: the characterization of arbitrage-free prices.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Definition 2.4.1 and Theorem 2.4.2.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ} {T : ℕ}

/-- If adding a price process of `f` starting at `a` leaves the market free of arbitrage, then
`a` is the mean of `f` under some equivalent martingale measure. -/
theorem exists_integral_eq_of_noArbitrage_snoc [Finite Ω] [IsProbabilityMeasure P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) {f : Ω → ℝ} {a : ℝ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t)) (hY0 : Y 0 = fun _ ↦ a) (hYT : Y T = f)
    (hNA : NoArbitrage P ℱ (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) T) :
    ∃ Q ∈ equivMartingaleMeasures P ℱ X T, ∫ ω, f ω ∂Q = a := by
  have hXY : ∀ t ≤ T, StronglyMeasurable[ℱ t]
      (fun ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) := fun t ht ↦
    (hX t ht).finSnoc (hY t ht)
  obtain ⟨Q, hQ⟩ := (noArbitrage_iff_nonempty_equivMartingaleMeasures hXY).1 hNA
  obtain ⟨hQm', hPQ⟩ := mem_equivMartingaleMeasures_iff.1 hQ
  obtain ⟨hQp, hQP, hQm⟩ := mem_martingaleMeasures_iff.1 hQm'
  obtain ⟨hXQ, hYQ⟩ := martingale_finSnoc_iff (X := fun t ↦ X (min t T))
    (Y := fun t ↦ Y (min t T)).1 hQm
  refine ⟨Q, mem_equivMartingaleMeasures_iff.2 ⟨mem_martingaleMeasures_iff.2 ⟨hQp, hQP, hXQ⟩,
    hPQ⟩, ?_⟩
  have h := hYQ.setIntegral_eq (Nat.zero_le T) (MeasurableSet.univ (m := ℱ 0))
  simp only [setIntegral_univ, Nat.zero_min, min_self, hY0, hYT] at h
  rw [← h, integral_const]
  simp

/-- If `a` is the mean of `f` under an equivalent martingale measure, then some price process of
`f` known at each date, starting at `a` and ending at `f`, can be added without arbitrage. -/
theorem exists_noArbitrage_snoc_of_integral_eq [Finite Ω]
    (h0 : ∀ s, MeasurableSet[ℱ 0] s → s = ∅ ∨ s = univ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[ℱ T] f) {a : ℝ} {Q : Measure Ω}
    (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) (hQf : ∫ ω, f ω ∂Q = a) :
    ∃ Y : ℕ → Ω → ℝ, (∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t)) ∧ Y 0 = (fun _ ↦ a) ∧ Y T = f ∧
      NoArbitrage P ℱ (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) T := by
  have hQm := equivMartingaleMeasures_subset_martingaleMeasures hQ
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQm
  have hfi : Integrable f Q := (hf.mono (ℱ.le T)).aestronglyMeasurable.integrable_of_finite
  set Y : ℕ → Ω → ℝ := fun t ↦ Q[f | ℱ t]
  have hYT : ∀ t, T ≤ t → Y t = f := fun t ht ↦
    condExp_of_stronglyMeasurable (ℱ.le t) (hf.mono (ℱ.mono ht)) hfi
  have h0' : ℱ 0 = ⊥ := le_antisymm (fun s hs ↦ MeasurableSpace.measurableSet_bot_iff.2 (h0 s hs))
    bot_le
  have hY0 : Y 0 = fun _ ↦ a := by
    simp only [Y, h0', condExp_bot, hQf]
  have hYmin : (fun t ↦ Y (min t T)) = fun t ↦ Q[f | ℱ t] := by
    funext t
    rcases le_total t T with ht | ht
    · simp [min_eq_left ht, Y]
    · rw [min_eq_right ht, hYT T le_rfl]
      exact (hYT t ht).symm
  refine ⟨Y, fun t _ ↦ stronglyMeasurable_condExp, hY0, hYT T le_rfl, ?_⟩
  refine noArbitrage_of_mem_equivMartingaleMeasures (Q := Q)
    (mem_equivMartingaleMeasures_iff.2 ⟨mem_martingaleMeasures_iff.2 ⟨this, ?_, ?_⟩, ?_⟩)
  · exact absolutelyContinuous_of_mem_martingaleMeasures hQm
  · refine martingale_finSnoc_iff (X := fun t ↦ X (min t T)) (Y := fun t ↦ Y (min t T)) |>.2
      ⟨martingale_of_mem_martingaleMeasures hQm, ?_⟩
    rw [hYmin]
    exact martingale_condExp f ℱ Q
  · exact absolutelyContinuous_of_mem_equivMartingaleMeasures hQ


/-- **Arbitrage-free prices.** On a finite space, for a probability measure, prices known at
their dates, a trivial initial σ-algebra and a claim `f` known at the horizon, a number `a` is an
arbitrage-free price of `f`, that is, some price process of `f` known at each date, starting at
`a` and ending at `f`, can be added to the market without an arbitrage, if and only if `a` is
the mean of `f` under some equivalent martingale measure. -/
theorem exists_noArbitrage_snoc_iff [Finite Ω] [IsProbabilityMeasure P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (h0 : ∀ s, MeasurableSet[ℱ 0] s → s = ∅ ∨ s = univ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[ℱ T] f) (a : ℝ) :
    (∃ Y : ℕ → Ω → ℝ, (∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t)) ∧ Y 0 = (fun _ ↦ a) ∧ Y T = f ∧
      NoArbitrage P ℱ (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) T) ↔
    ∃ Q ∈ equivMartingaleMeasures P ℱ X T, ∫ ω, f ω ∂Q = a := by
  constructor
  · rintro ⟨Y, hY, hY0, hYT, hNA⟩
    exact exists_integral_eq_of_noArbitrage_snoc hX hY hY0 hYT hNA
  · rintro ⟨Q, hQ, hQf⟩
    exact exists_noArbitrage_snoc_of_integral_eq h0 hf hQ hQf

end TauCeti.Finance
