/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# `W^{k,p}` on the whole space through tempered derivatives

Let `E` be a finite-dimensional real inner product space, `X` a complex Banach space and
`1 ≤ p ≤ ∞`. An `Lᵖ` function `f : E → X` lies in the weak-derivative Sobolev space
`W^{k,p}(E; X)` (`TauCeti.MemWkp` on the whole space) exactly when each of its iterated tempered
derivatives `∂^{v} f` of order at most `k` lies in `H^{0,p}(E, X) = Lᵖ(E; X)`
(`TauCeti.memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp`). This is the form in which the
weak-derivative spaces are compared with Mathlib's Bessel-potential spaces `H^{s,p}(E, X)`:
iterated weak derivatives on the whole space are the iterated tempered derivatives
(`TauCeti.hasWeakIteratedLineDerivOn_iff_iteratedLineDerivOp_toTemperedDistribution_eq`).

For the first-order space `W^{1,p}(μ; F)` realized as a weak-derivative graph
(`TauCeti.WeakDerivStep`), the tempered derivatives of the field of `u` are the values of the weak
derivative of `u` (`TauCeti.WeakDerivStep.lineDerivOp_toTemperedDistribution_topBaseL`), and a
function in `Lᵖ` whose tempered derivatives along a basis are functions in `Lᵖ` is the field of an
element of `W^{1,p}` (`TauCeti.WeakDerivStep.exists_topBaseL_eq_of_lineDerivOp_eq`).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace LineDeriv
open scoped ENNReal SchwartzMap

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Membership in `W^{k,p}` through tempered derivatives.** An `Lᵖ` function on the whole space
lies in `W^{k,p}(E; X)` exactly when each of its iterated tempered derivatives `∂^{v} f` of order at
most `k` is an `Lᵖ` function, that is, lies in `H^{0,p}(E, X)`. This holds for every complex Banach
space `X` and every `1 ≤ p ≤ ∞`. -/
theorem memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp {k : ℕ}
    {f : Lp X p (volume : Measure E)} :
    MemWkp k p ⊤ f ↔ ∀ n ≤ k, ∀ v : Fin n → E, MemSobolev 0 p (∂^{v} (f : 𝓢'(E, X))) := by
  refine ⟨fun hf n hn v ↦ ?_, fun h ↦ memWkp_iff.2 ⟨?_, fun n hn v ↦ ?_⟩⟩
  · obtain ⟨u', hu', hd⟩ := hf.exists_hasWeakIteratedLineDerivOn hn v
    rw [Measure.restrict_coe_opens_top] at hu'
    have hd' : HasWeakIteratedLineDerivOn volume ⊤ f (hu'.toLp u') v :=
      hd.congr_ae_deriv (by rw [Measure.restrict_coe_opens_top]; exact hu'.coeFn_toLp.symm)
    exact memSobolev_zero_iff.2 ⟨_, hd'.iteratedLineDerivOp_toTemperedDistribution_eq⟩
  · rw [Measure.restrict_coe_opens_top]
    exact Lp.memLp f
  · obtain ⟨g, hg⟩ := memSobolev_zero_iff.1 (h n hn v)
    refine ⟨g, by rw [Measure.restrict_coe_opens_top]; exact Lp.memLp g, ?_⟩
    exact hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq hg

namespace WeakDerivStep

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The directional derivative of the field selected by `base`, as a tempered distribution, is
the `Lᵖ` function obtained by evaluating the weak derivative of that field. -/
theorem lineDerivOp_toTemperedDistribution_topBaseL
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) (u : WeakDerivStep μ ⊤ p base) (v : E) :
    ∂_{v} (topBaseL base u : 𝓢'(E, F)) =
      ((ContinuousLinearMap.apply ℝ F v).compLp (topWeakFDerivL base u) : Lp F p μ) := by
  refine HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq <|
    ((hasWeakFDerivOn_topBaseL _ u).hasWeakLineDerivOn v).congr_ae_deriv (ae_restrict_of_ae ?_)
  filter_upwards [(ContinuousLinearMap.apply ℝ F v).coeFn_compLp (topWeakFDerivL _ u)] with x hx
  rw [hx, ContinuousLinearMap.apply_apply]

/-- If `f ∈ Lᵖ` has partial derivatives `g i ∈ Lᵖ` along a basis in the sense of tempered
distributions, then `f` is the field of an element of `W^{1,p}`. -/
theorem exists_topBaseL_eq_of_lineDerivOp_eq {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E)
    {f : Lp F p μ} {g : ι → Lp F p μ} (h : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = g i) :
    ∃ u : WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      topBaseL _ u = f := by
  have := Fintype.ofFinite ι
  have hD := b.memLp_sum_smulRight fun i ↦ Lp.memLp (g i)
  have hf : LocallyIntegrableOn f (⊤ : Opens E) μ :=
    ((Lp.memLp f).locallyIntegrable Fact.out).locallyIntegrableOn _
  exact ⟨mkTop f (hD.toLp _) <| (b.hasWeakFDerivOn_sum_smulRight hf fun i ↦
    hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (h i)).congr_ae_deriv
      (ae_restrict_of_ae hD.coeFn_toLp.symm), topBaseL_mkTop _ _ _⟩

end WeakDerivStep

end TauCeti
