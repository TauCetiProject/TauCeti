/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.FundamentalTheorem
public import TauCeti.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Arbitrage-free prices

On a finite sample space, for a probability measure, prices known at their dates and a trivial
initial σ-algebra, a number `a` is an arbitrage-free price of a claim `f` known at the horizon,
that is, some price process of `f` starting at `a` and ending at `f` can be added to the market
without creating an arbitrage, if and only if `a` is the mean of `f` under some equivalent
martingale measure.

## Main results

* `TauCeti.Finance.martingale_snoc_iff`: adding an asset to a vector of prices gives a martingale
  exactly when the old prices and the new price are martingales.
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

/-- The mean of a vector with an added coordinate is the mean of the vector with the mean of the
added coordinate. -/
theorem integral_finSnoc {μ : Measure Ω} {x : Ω → Fin d → ℝ} {y : Ω → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) :
    ∫ ω, (Fin.snoc (x ω) (y ω) : Fin (d + 1) → ℝ) ∂μ = Fin.snoc (∫ ω, x ω ∂μ) (∫ ω, y ω ∂μ) := by
  have hint : ∀ i : Fin (d + 1),
      Integrable (fun ω ↦ (Fin.snoc (x ω) (y ω) : Fin (d + 1) → ℝ) i) μ := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hy
    · simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).integrable_comp hx
  funext i
  rw [eval_integral hint]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp only [Fin.snoc_castSucc]
    exact (eval_integral (fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).integrable_comp hx) j).symm

/-- A vector with an added coordinate is strongly measurable if both parts are. -/
theorem stronglyMeasurable_finSnoc {m : MeasurableSpace Ω} {x : Ω → Fin d → ℝ} {y : Ω → ℝ}
    (hx : StronglyMeasurable[m] x) (hy : StronglyMeasurable[m] y) :
    StronglyMeasurable[m] fun ω ↦ (Fin.snoc (x ω) (y ω) : Fin (d + 1) → ℝ) := by
  have hc : Continuous fun p : (Fin d → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (d + 1) → ℝ) :=
    continuous_pi fun i ↦ Fin.lastCases (by simpa using continuous_snd)
      (fun j ↦ by simpa using (continuous_apply j).fst') i
  exact hc.comp_stronglyMeasurable (hx.prodMk hy)

/-- On a finite space, adding an asset to a vector of adapted prices gives a martingale exactly
when the old prices and the new price are martingales. -/
theorem martingale_snoc_iff [Finite Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {X : ℕ → Ω → Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hY : StronglyAdapted ℱ Y) :
    Martingale (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) ℱ Q ↔
      Martingale X ℱ Q ∧ Martingale Y ℱ Q := by
  have hXY : StronglyAdapted ℱ fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ) :=
    fun t ↦ stronglyMeasurable_finSnoc (hX t) (hY t)
  have hiX : ∀ t, Integrable (X t) Q := fun t ↦
    ((hX t).mono (ℱ.le t)).aestronglyMeasurable.integrable_of_finite
  have hiY : ∀ t, Integrable (Y t) Q := fun t ↦
    ((hY t).mono (ℱ.le t)).aestronglyMeasurable.integrable_of_finite
  rw [hXY.martingale_iff_setIntegral_eq fun t ↦
      ((hXY t).mono (ℱ.le t)).aestronglyMeasurable.integrable_of_finite,
    hX.martingale_iff_setIntegral_eq hiX, hY.martingale_iff_setIntegral_eq hiY]
  simp only [integral_finSnoc (hiX _).integrableOn (hiY _).integrableOn, Fin.snoc_inj]
  exact ⟨fun h ↦ ⟨fun s t hst A hA ↦ (h s t hst A hA).1, fun s t hst A hA ↦ (h s t hst A hA).2⟩,
    fun h s t hst A hA ↦ ⟨h.1 s t hst A hA, h.2 s t hst A hA⟩⟩

/-- A function known at time `0`, for a trivial initial σ-algebra, is constant. -/
theorem eq_of_stronglyMeasurable_of_trivial
    (h0 : ∀ s, MeasurableSet[ℱ 0] s → s = ∅ ∨ s = univ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ 0] g) (ω ω' : Ω) : g ω' = g ω := by
  rcases h0 _ (hg.measurable (measurableSet_singleton (g ω))) with h | h
  · exact absurd (h ▸ (rfl : g ω = g ω) : ω ∈ (∅ : Set Ω)) (notMem_empty ω)
  · have : ω' ∈ g ⁻¹' {g ω} := h ▸ mem_univ ω'
    exact this

/-- If adding a price process of `f` starting at `a` leaves the market free of arbitrage, then
`a` is the mean of `f` under some equivalent martingale measure. -/
theorem exists_integral_eq_of_noArbitrage_snoc [Finite Ω] [IsProbabilityMeasure P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) {f : Ω → ℝ} {a : ℝ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t)) (hY0 : Y 0 = fun _ ↦ a) (hYT : Y T = f)
    (hNA : NoArbitrage P ℱ (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) T) :
    ∃ Q ∈ equivMartingaleMeasures P ℱ X T, ∫ ω, f ω ∂Q = a := by
  have hXm : StronglyAdapted ℱ fun t ↦ X (min t T) := fun t ↦
    (hX _ (min_le_right t T)).mono (ℱ.mono (min_le_left t T))
  have hXY : ∀ t ≤ T, StronglyMeasurable[ℱ t]
      (fun ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) := fun t ht ↦
    stronglyMeasurable_finSnoc (hX t ht) (hY t ht)
  obtain ⟨Q, hQ⟩ := (noArbitrage_iff_nonempty_equivMartingaleMeasures hXY).1 hNA
  obtain ⟨hQm', hPQ⟩ := mem_equivMartingaleMeasures_iff.1 hQ
  obtain ⟨hQp, hQP, hQm⟩ := mem_martingaleMeasures_iff.1 hQm'
  have hYm : StronglyAdapted ℱ fun t ↦ Y (min t T) := fun t ↦
    (hY _ (min_le_right t T)).mono (ℱ.mono (min_le_left t T))
  obtain ⟨hXQ, hYQ⟩ := (martingale_snoc_iff hXm hYm).1 hQm
  refine ⟨Q, mem_equivMartingaleMeasures_iff.2 ⟨mem_martingaleMeasures_iff.2 ⟨hQp, hQP, hXQ⟩,
    hPQ⟩, ?_⟩
  have h := hYQ.setIntegral_eq (Nat.zero_le T) (MeasurableSet.univ (m := ℱ 0))
  simp only [setIntegral_univ, Nat.zero_min, min_self, hY0, hYT] at h
  rw [← h, integral_const]
  simp

/-- If `a` is the mean of `f` under an equivalent martingale measure `Q`, then the conditional
expectations of `f` under `Q` are a price process of `f` starting at `a` whose addition leaves
the market free of arbitrage. -/
theorem exists_noArbitrage_snoc_of_integral_eq [Finite Ω] [IsProbabilityMeasure P]
    (hX : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (h0 : ∀ s, MeasurableSet[ℱ 0] s → s = ∅ ∨ s = univ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[ℱ T] f) {a : ℝ} {Q : Measure Ω}
    (hQ : Q ∈ equivMartingaleMeasures P ℱ X T) (hQf : ∫ ω, f ω ∂Q = a) :
    ∃ Y : ℕ → Ω → ℝ, (∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t)) ∧ Y 0 = (fun _ ↦ a) ∧ Y T = f ∧
      NoArbitrage P ℱ (fun t ω ↦ (Fin.snoc (X t ω) (Y t ω) : Fin (d + 1) → ℝ)) T := by
  have hXm : StronglyAdapted ℱ fun t ↦ X (min t T) := fun t ↦
    (hX _ (min_le_right t T)).mono (ℱ.mono (min_le_left t T))
  have hQm := equivMartingaleMeasures_subset_martingaleMeasures hQ
  have := isProbabilityMeasure_of_mem_martingaleMeasures hQm
  have hfi : Integrable f Q := (hf.mono (ℱ.le T)).aestronglyMeasurable.integrable_of_finite
  set Y : ℕ → Ω → ℝ := fun t ↦ Q[f | ℱ t]
  have hYT : ∀ t, T ≤ t → Y t = f := fun t ht ↦
    condExp_of_stronglyMeasurable (ℱ.le t) (hf.mono (ℱ.mono ht)) hfi
  have hY0 : Y 0 = fun _ ↦ a := by
    funext ω
    have hc := eq_of_stronglyMeasurable_of_trivial h0 (stronglyMeasurable_condExp (f := f)
      (m := ℱ 0) (μ := Q)) ω
    have hint : ∫ ω', Y 0 ω' ∂Q = ∫ ω', f ω' ∂Q := integral_condExp (ℱ.le 0)
    simp only [Y, hc, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    rw [← hQf, ← hint]
  have hYmin : (fun t ↦ Y (min t T)) = fun t ↦ Q[f | ℱ t] := by
    funext t
    rcases le_total t T with ht | ht
    · simp [min_eq_left ht, Y]
    · rw [min_eq_right ht, hYT T le_rfl]
      exact (hYT t ht).symm
  have hYm : StronglyAdapted ℱ fun t ↦ Y (min t T) := by
    rw [hYmin]
    exact fun t ↦ stronglyMeasurable_condExp
  refine ⟨Y, fun t _ ↦ stronglyMeasurable_condExp, hY0, hYT T le_rfl, ?_⟩
  refine noArbitrage_of_mem_equivMartingaleMeasures (Q := Q)
    (mem_equivMartingaleMeasures_iff.2 ⟨mem_martingaleMeasures_iff.2 ⟨this, ?_, ?_⟩, ?_⟩)
  · exact absolutelyContinuous_of_mem_martingaleMeasures hQm
  · refine (martingale_snoc_iff hXm hYm).2 ⟨martingale_of_mem_martingaleMeasures hQm, ?_⟩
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
    exact exists_noArbitrage_snoc_of_integral_eq hX h0 hf hQ hQf

end TauCeti.Finance
