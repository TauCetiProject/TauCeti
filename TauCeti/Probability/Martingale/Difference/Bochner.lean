/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued

/-!
# Sections of Bochner-valued martingale differences

On a space with finitely many points, the representatives of an Lᵖ-valued
martingale difference sequence are almost everywhere martingale differences in the fibre.
The measure of the Bochner variable is arbitrary. This permits finite randomized martingale
estimates to pass to Bochner spaces at the matching exponent.

The argument extends the finite-space section argument for
`MeasureTheory.Martingale.ae_martingale_coeFn` to a.e. adapted difference sequences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {S T E : Type*} [Finite S] {mS : MeasurableSpace S} [MeasurableSpace T]
  {μ : Measure S} {ν : Measure T}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Filtration ℕ mS} {n : ℕ}
  {d : Fin n → S → Lp E p ν}

/-- Evaluating a finite-space Lᵖ-valued difference sequence gives a fibre-valued difference
sequence almost everywhere, without a σ-finiteness assumption on the Bochner measure. -/
theorem LpDifferences.ae_coeFn (hd : LpDifferences μ F p d) :
    ∀ᵐ t ∂ν, LpDifferences μ F p (fun i ω ↦ d i ω t) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have : IsFiniteMeasure μ := ⟨by
    rw [← trim_measurableSet_eq (F.le 0) MeasurableSet.univ]
    exact Set.finite_univ.measure_lt_top_of_sigmaFinite⟩
  rw [lpDifferences_iff] at hd
  have hsm (i : Fin n) (t : T) : AEStronglyMeasurable[F (i.val + 1)]
      (fun ω ↦ d i ω t) μ := by
    obtain ⟨g, hg, hfg⟩ := (hd i).1
    exact ⟨fun ω ↦ g ω t,
      hg.comp_of_countable_range (Set.finite_range _).countable (fun z ↦ z t),
      hfg.mono fun ω hω ↦ congrArg (fun z : Lp E p ν ↦ z t) hω⟩
  have hzero (i : Fin n) (A : Set S) (hA : MeasurableSet[F i.val] A) :
      ∀ᵐ t ∂ν, ∫ ω in A, d i ω t ∂μ = 0 := by
    obtain ⟨g, hg, hfg⟩ := (hd i).1
    have hφ := SimpleFunc.coeFn_integral_Lp (μ := μ.restrict A)
      ((hg.mono (F.le _)).toSimpleFunc (Set.finite_range _))
      (SimpleFunc.integrable_of_isFiniteMeasure _)
    simp only [StronglyMeasurable.coe_toSimpleFunc] at hφ
    have hgzero : ∫ ω in A, g ω ∂μ = 0 := by
      rw [← integral_congr_ae (ae_restrict_of_ae hfg)]
      exact ((hd i).2.2 A hA (measure_lt_top _ _)).2
    filter_upwards [hφ, Lp.coeFn_zero E p ν] with t ht ht0
    calc
      ∫ ω in A, d i ω t ∂μ = ∫ ω in A, g ω t ∂μ :=
        integral_congr_ae (ae_restrict_of_ae
          (hfg.mono fun ω hω ↦ congrArg (fun z : Lp E p ν ↦ z t) hω))
      _ = 0 := by rw [← ht, hgzero]; exact ht0
  have hall : ∀ᵐ t ∂ν, ∀ i A, MeasurableSet[F i.val] A →
      ∫ ω in A, d i ω t ∂μ = 0 := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun A ↦ ?_
    by_cases hA : MeasurableSet[F i.val] A
    · exact (hzero i A hA).mono fun _ ht _ ↦ ht
    · exact .of_forall fun _ h ↦ absurd h hA
  filter_upwards [hall] with t ht
  rw [lpDifferences_iff]
  intro i
  obtain ⟨C, hC⟩ := Finite.exists_le (fun ω ↦ ‖d i ω t‖)
  have hmem : MemLp (fun ω ↦ d i ω t) p μ :=
    .of_bound ((hsm i t).mono (F.le _)) C (.of_forall hC)
  exact ⟨hsm i t, hmem, fun A hA _ ↦
    ⟨(hmem.integrable Fact.out).integrableOn, ht i A hA⟩⟩

end TauCeti
