/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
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

For a finite family of inputs, a single model approximates each conditional expectation
at every time up to a common finite horizon. The same model contracts every continuous
linear image of the joint input, including linear combinations in an incomplete target space.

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
  calc
    _ ≤ 2 * eLpNorm (μ[f | F j] - g j) p μ :=
      TauCeti.MeasureTheory.eLpNorm_sub_le_two_mul_of_ae_eq_condExp (G.le j)
        integrable_condExp (hg.integrable j) (hg.stronglyAdapted j).aestronglyMeasurable
        (condExp_condExp_of_le (hGF j) (F.le j)).symm hp
    _ = eLpNorm (μ[f | F j] - g j) p μ + eLpNorm (μ[f | F j] - g j) p μ := two_mul _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hfg j hj) (hfg j hj)
    _ = ε := ENNReal.add_halves ε

/-- Conditional expectations on a finite measure space admit a finite measure model
up to any finite horizon, with arbitrarily small `Lᵖ` error. The model's terminal
function pulls back along the measurable map to a conditional expectation of the
original function. Thus bounds on continuous linear images are preserved as well.
Its seminorm at every exponent `q ≥ 1`, including `q = ∞`,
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

/-- A common finite model approximates the conditional expectations of every member of a
finite family at every time up to `n`.
For every continuous real-linear image of the joint input and every `1 ≤ q ≤ ∞`, the
`L^q` norm of the image does not increase. In particular, linear relations among the
inputs are preserved almost everywhere. -/
theorem exists_fin_eLpNorm_condExp_sub_lt_of_family (F : Filtration ℕ m)
    {κ : Type*} [Finite κ] {a : κ → Ω → E} {p : ℝ≥0∞}
    (ha : ∀ k, MemLp (a k) p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (N : ℕ) (π : Ω → Fin N)
      (H : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (b : κ → Fin N → E),
      Measurable π ∧
      (∀ k, ∀ j ≤ n, eLpNorm (μ[a k | F j] - (μ.map π)[b k | H j] ∘ π) p μ < ε) ∧
      ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
        (T : (κ → E) →L[ℝ] G) (q : ℝ≥0∞), 1 ≤ q →
        eLpNorm (fun z ↦ T (fun k ↦ b k z)) q (μ.map π) ≤
          eLpNorm (fun ω ↦ T (fun k ↦ a k ω)) q μ := by
  let := Fintype.ofFinite κ
  let f : Ω → κ → E := fun ω k ↦ a k ω
  have hf : MemLp f p μ := memLp_pi_iff.mpr ha
  obtain ⟨N, π, H, v, hπ, ⟨A, -, -, hv⟩, happrox, -⟩ :=
    F.exists_fin_eLpNorm_condExp_sub_lt hf hp hp_top n hε
  -- Keep the ambient σ-algebra in scope after naming the terminal algebra A.
  let := m
  refine ⟨N, π, H, fun k z ↦ v z k, hπ, fun k j hj ↦ ?_, fun {G} _ _ T q hq ↦ ?_⟩
  · let P : (κ → E) →L[ℝ] E := ContinuousLinearMap.proj k
    have h₁ : P ∘ μ[f | F j] =ᵐ[μ] μ[a k | F j] :=
      P.comp_condExp_comm (hf.integrable hp)
    have h₂ : P ∘ (μ.map π)[v | H j] =ᵐ[μ.map π] (μ.map π)[fun z ↦ v z k | H j] :=
      P.comp_condExp_comm (f := v) .of_finite
    refine lt_of_le_of_lt (eLpNorm_mono_ae ?_ ?_) (happrox j hj)
    · exact integrable_condExp.aestronglyMeasurable.sub
        (StronglyMeasurable.of_discrete.comp_measurable hπ).aestronglyMeasurable
    · filter_upwards [h₁, ae_of_ae_map hπ.aemeasurable h₂] with ω hω hω'
      simp only [Function.comp_apply, P, ContinuousLinearMap.proj_apply] at hω hω'
      simp only [Pi.sub_apply, Function.comp_apply, ← hω, ← hω']
      exact norm_le_pi_norm (μ[f | F j] ω - (μ.map π)[v | H j] (π ω)) k
  · -- Pass to the completion only for the conditional expectation of the image.
    let J : G →ₗᵢ[ℝ] UniformSpace.Completion G := UniformSpace.Completion.toComplₗᵢ
    let L := J.toContinuousLinearMap.comp T
    have hcond := L.comp_condExp_comm (m := A) (hf.integrable hp)
    rw [eLpNorm_map_measure .of_discrete hπ.aemeasurable]
    calc
      _ = eLpNorm (L ∘ μ[f | A]) q μ := by
        rw [← hv]
        exact (J.eLpNorm_comp (fun ω ↦ T (v (π ω))) q μ).symm
      _ = eLpNorm (μ[L ∘ f | A]) q μ := eLpNorm_congr_ae hcond
      _ ≤ eLpNorm (L ∘ f) q μ := eLpNorm_condExp_le_eLpNorm _ hq
      _ = _ := J.eLpNorm_comp (fun ω ↦ T (f ω)) q μ

end MeasureTheory.Filtration
