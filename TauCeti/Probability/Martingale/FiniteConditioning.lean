/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Approximation by finite conditioning algebras

On a finite measure space, finitely many conditional expectations of a Bochner `Lᵖ`
function can be approximated simultaneously by conditioning the same function on a
coarser filtration with finitely many measurable sets at each level. The approximants
are conditional expectations of the original function, so they retain its norm bounds
at every exponent at least one, including infinity.

This form of approximation is useful for reducing inequalities involving bounded
coefficient functions to finite probability models: conditioning all coefficients on
the final finite algebra preserves the essential bound on their vector-valued sum.

The construction uses
`TauCeti.MartingaleOnCover.exists_simple_martingale_restrict_eLpNorm_sub_lt` and
`MeasureTheory.Martingale.exists_fin_factor_of_finite_range`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.6 and §4.3.
* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Definition 3.1.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Filtration

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]

/-- On a finite measure space, conditional expectations up to any finite horizon can be
approximated in `Lᵖ`, `1 ≤ p < ∞`, by conditioning the original function on a coarser
filtration with finitely many measurable sets at each level. Prescribed finite
subalgebras may be retained, and the same original function is used at every level. -/
theorem exists_finite_eLpNorm_condExp_sub_lt (F : Filtration ℕ m) {f : Ω → E} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ)
    (A : ℕ → MeasurableSpace Ω) (hA : ∀ j ≤ n, A j ≤ F j)
    (hAfin : ∀ j ≤ n, {s | MeasurableSet[A j] s}.Finite)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ G : Filtration ℕ m, (∀ j, G j ≤ F j) ∧ (∀ j ≤ n, A j ≤ G j) ∧
      (∀ j, {s | MeasurableSet[G j] s}.Finite) ∧
      ∀ j ≤ n, eLpNorm (μ[f | F j] - μ[f | G j]) p μ < ε := by
  have hδ : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, by simp⟩
  have hM : TauCeti.MartingaleOnCover (fun j ↦ μ[f | F j]) F μ :=
    (martingale_condExp f F μ).martingaleOnCover
  obtain ⟨G, g, hg, hGF, hAG, -, hGfin, -, hfg, -⟩ :=
    hM.exists_simple_martingale_restrict_eLpNorm_sub_lt
      (s := univ) (MeasurableSet.univ) (measure_ne_top μ _) hp hp_top
      (fun j _ ↦ by simpa only [Measure.restrict_univ] using hf.condExp (m := F j) hp)
      A hA hAfin hδ
  simp only [Measure.restrict_univ] at hg hfg
  refine ⟨G, hGF, hAG, hGfin, fun j hj ↦ ?_⟩
  have heq : μ[f | F j] - μ[f | G j] =ᵐ[μ]
      (μ[f | F j] - g j) - μ[μ[f | F j] - g j | G j] := by
    have hsub := condExp_sub (μ := μ) (m := G j) (f := μ[f | F j])
      integrable_condExp (hg.integrable j)
    rw [condExp_of_stronglyMeasurable (G.le j) (hg.stronglyAdapted j)
      (hg.integrable j)] at hsub
    filter_upwards [hsub, condExp_condExp_of_le (hGF j) (F.le j) (f := f)] with ω hs ht
    simp only [Pi.sub_apply] at hs ⊢
    rw [hs, ht]
    abel
  calc
    _ = eLpNorm ((μ[f | F j] - g j) - μ[μ[f | F j] - g j | G j]) p μ :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (μ[f | F j] - g j) p μ +
        eLpNorm (μ[μ[f | F j] - g j | G j]) p μ := eLpNorm_sub_le hp
    _ ≤ eLpNorm (μ[f | F j] - g j) p μ + eLpNorm (μ[f | F j] - g j) p μ :=
      add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm (m := G j) (μ[f | F j] - g j) hp)
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hfg j hj) (hfg j hj)
    _ = ε := ENNReal.add_halves ε

/-- Conditional expectations on a finite measure space admit a finite measure model
up to any finite horizon, with arbitrarily small `Lᵖ` error. The model's terminal
function is itself a conditional expectation of the original function, pulled back
along the measurable map to the finite space. Thus bounds on linear images are
preserved as well. Its seminorm at every exponent `q ≥ 1`, including `q = ∞`,
is at most that of the original function. If the original measure is a probability
measure, so is its pushforward to the finite space. -/
theorem exists_fin_eLpNorm_condExp_sub_lt (F : Filtration ℕ m) {f : Ω → E} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (N : ℕ) (π : Ω → Fin N)
      (H : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (v : Fin N → E),
      Measurable π ∧
      (∃ a : MeasurableSpace Ω, a ≤ m ∧ {s | MeasurableSet[a] s}.Finite ∧
        v ∘ π = μ[f | a]) ∧
      (∀ j ≤ n, eLpNorm (μ[f | F j] - (μ.map π)[v | H j] ∘ π) p μ < ε) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → eLpNorm v q (μ.map π) ≤ eLpNorm f q μ := by
  obtain ⟨G, -, -, hGfin, hfg⟩ := F.exists_finite_eLpNorm_condExp_sub_lt hf hp hp_top n
    (fun _ ↦ ⊥) (fun _ _ ↦ bot_le) (fun _ _ ↦ by
      simp only [MeasurableSpace.measurableSet_bot_iff]
      exact (finite_singleton ∅).union (finite_singleton univ)) hε
  have hfin (j : ℕ) : (range (μ[f | G j])).Finite :=
    (stronglyMeasurable_condExp (m := G j) (μ := μ) (f := f)).finite_range_of_finite_measurableSet
      (hGfin j)
  obtain ⟨N, π, H, u, hπ, hu, huf⟩ :=
    (martingale_condExp f G μ).exists_fin_factor_of_finite_range (fun j _ ↦ hfin j) (n := n)
  refine ⟨N, π, H, u n, hπ, ⟨G n, G.le n, hGfin n, huf n le_rfl⟩,
    fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · have hcond : (μ.map π)[u n | H j] =ᵐ[μ.map π] u j := hu.condExp_ae_eq hj
    have hpull : (μ.map π)[u n | H j] ∘ π =ᵐ[μ] u j ∘ π :=
      ae_of_ae_map hπ.aemeasurable hcond
    have heq : (μ.map π)[u n | H j] ∘ π =ᵐ[μ] μ[f | G j] :=
      hpull.trans (Filter.Eventually.of_forall fun ω ↦ congrFun (huf j hj) ω)
    exact lt_of_eq_of_lt (eLpNorm_congr_ae ((Filter.EventuallyEq.rfl).sub heq)) (hfg j hj)
  · rw [eLpNorm_map_measure .of_discrete hπ.aemeasurable, huf n le_rfl]
    exact eLpNorm_condExp_le_eLpNorm f hq

end MeasureTheory.Filtration
