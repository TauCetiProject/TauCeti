/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Inclusions between Sobolev sections are bounded

Let `C : TauCeti.SectionChartData E F S` be chart data whose Sobolev sections
`C.sobolevSections μ p k` are Banach spaces, as they are when the chart transitions preserve null
sets (`TauCeti.SectionChartData.completeSpace_sobolevSections`). This file proves the closed graph
form of a Sobolev inclusion: if every element of `C.sobolevSections μ p k` has the chart data of an
element of `C.sobolevSections μ q k'`, then the inclusion is a bounded operator
(`TauCeti.SectionChartData.exists_continuousLinearMap_chartValueL_ae_eq_of_forall_exists`).

So a set-theoretic inclusion between two Sobolev spaces of sections already comes with a norm
bound. Contrapositively, to show that `W^{k,p}` sections are not all in `W^{k',q}`, it suffices to
show that no bounded operator `W^{k,p} → W^{k',q}` keeps the chart data, which is a statement about
norms.

The chart data of the two spaces are `Lᵖ` and `L^q` functions on the chart images. A sequence
converging in both spaces converges in measure in both, so the two limits agree almost everywhere
(`MeasureTheory.tendstoInMeasure_ae_unique`), which is the closed graph condition of
`LinearMap.continuous_of_seq_closed_graph`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S] {C : SectionChartData E F S}
  {μ : Measure E} [μ.IsAddHaarMeasure] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k k' : ℕ}

/-- **Inclusions between Sobolev sections are bounded.** For chart data whose Sobolev sections of
order `k` and exponent `p` and of order `k'` and exponent `q` are complete, if every element of the
former has the chart data of an element of the latter, then there is a bounded operator between
them keeping the chart data. -/
theorem exists_continuousLinearMap_chartValueL_ae_eq_of_forall_exists
    [CompleteSpace (C.sobolevSections μ p k)] [CompleteSpace (C.sobolevSections μ q k')]
    (h : ∀ w : C.sobolevSections μ p k, ∃ v : C.sobolevSections μ q k', ∀ i,
      C.chartValueL μ q k' i v =ᵐ[μ.restrict (C.image i)] C.chartValueL μ p k i w) :
    ∃ T : C.sobolevSections μ p k →L[ℝ] C.sobolevSections μ q k',
      ∀ w i, C.chartValueL μ q k' i (T w) =ᵐ[μ.restrict (C.image i)] C.chartValueL μ p k i w := by
  choose f hf using h
  -- The choice `f` is linear, since elements of the Sobolev sections are determined by their
  -- chart data.
  let L : C.sobolevSections μ p k →ₗ[ℝ] C.sobolevSections μ q k' :=
    { toFun := f
      map_add' := fun w w' ↦ eq_of_chartValueL_ae_eq fun i ↦ by
        filter_upwards [hf (w + w') i, hf w i, hf w' i,
          Lp.coeFn_add (C.chartValueL μ q k' i (f w)) (C.chartValueL μ q k' i (f w')),
          Lp.coeFn_add (C.chartValueL μ p k i w) (C.chartValueL μ p k i w')] with y h₁ h₂ h₃ h₄ h₅
        simp only [Submodule.coe_add, map_add] at h₁ ⊢
        rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃]
      map_smul' := fun c w ↦ eq_of_chartValueL_ae_eq fun i ↦ by
        filter_upwards [hf (c • w) i, hf w i,
          Lp.coeFn_smul c (C.chartValueL μ q k' i (f w)),
          Lp.coeFn_smul c (C.chartValueL μ p k i w)] with y h₁ h₂ h₃ h₄
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply] at h₁ ⊢
        rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂] }
  -- The graph of `f` is closed: limits in both spaces converge in measure on every chart image,
  -- where the chart data of the two sequences agree.
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun u w v hu hv ↦
    eq_of_chartValueL_ae_eq fun i ↦ ?_⟩, hf⟩
  have h₁ : TendstoInMeasure (μ.restrict (C.image i))
      (fun n ↦ C.chartValueL μ p k i (u n)) atTop (C.chartValueL μ p k i w) :=
    tendstoInMeasure_of_tendsto_Lp
      ((((C.chartValueL μ p k i).continuous.comp continuous_subtypeVal).tendsto w).comp hu)
  have h₂ : TendstoInMeasure (μ.restrict (C.image i))
      (fun n ↦ C.chartValueL μ p k i (u n)) atTop (C.chartValueL μ q k' i v) :=
    (tendstoInMeasure_of_tendsto_Lp
      ((((C.chartValueL μ q k' i).continuous.comp continuous_subtypeVal).tendsto v).comp
        hv)).congr_left fun n ↦ hf (u n) i
  exact (tendstoInMeasure_ae_unique h₂ h₁).trans (hf w i).symm

end SectionChartData

end TauCeti
