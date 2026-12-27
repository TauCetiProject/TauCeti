/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Unconditional tensor series on product spaces

A series of elementary tensors converging in iterated Bochner Lᵖ also converges in
the product Lᵖ norm. The formula uses prescribed representatives of the scalar
coefficients so that random series can be evaluated with their original variables.
For a family of operators, `HasPhaseSeriesBounds` records this convergence for each
input together with upper and lower bounds on the norm of the limit.
-/

public noncomputable section

open MeasureTheory Filter TauCeti
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ι Ω α 𝕜 X : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The series of operator outputs weighted by scalar phases converges over finite subsets
in the joint Lᵖ norm and its limit controls the input norm in both directions. -/
def HasPhaseSeriesBounds (T : ι → Lp X q μ →L[𝕜] Lp X q μ)
    (ν : Measure Ω) (r : ι → Ω → 𝕜) (A B : ℝ≥0) : Prop :=
  ∀ f, ∃ g : Lp X q (ν.prod μ),
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • T i f z.2) - g z)
      q (ν.prod μ)) atTop (𝓝 0) ∧
    ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖

/-- Characterization of the phase series bounds by convergence and the two norm inequalities. -/
theorem hasPhaseSeriesBounds_iff (T : ι → Lp X q μ →L[𝕜] Lp X q μ)
    {ν : Measure Ω} {r : ι → Ω → 𝕜} {A B : ℝ≥0} :
    HasPhaseSeriesBounds T ν r A B ↔
      ∀ f, ∃ g : Lp X q (ν.prod μ),
        Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
          (∑ i ∈ s, r i z.1 • T i f z.2) - g z)
          q (ν.prod μ)) atTop (𝓝 0) ∧
        ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖ := Iff.rfl

end TauCeti

namespace HasSum

variable {ι Ω α 𝕜 X : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {ν : Measure Ω} {μ : Measure α} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Convergence of a series of Lᵖ-valued elementary tensors in the product norm,
with the limit given by the inverse Fubini isometry. -/
theorem tendsto_eLpNorm_sum_smul_sub_curryEquiv_symm
    {a : ι → Lp 𝕜 p ν} {f : ι → Lp X p μ} {g : Lp (Lp X p μ) p ν}
    (h : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)) g)
    (hp : p ≠ ∞) {r : ι → Ω → 𝕜} (ha : ∀ i, ⇑(a i) =ᵐ[ν] r i) :
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - (Lp.curryEquiv 𝕜 X ν μ hp).symm g z)
        p (ν.prod μ)) atTop (𝓝 0) := by
  let S (s : Finset ι) := ∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)
  have ht : Tendsto S atTop (𝓝 g) := h
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' S g).mp ht).congr fun s ↦ ?_
  have hm (i) := (Lp.aestronglyMeasurable (a i)).congr (ha i)
  have hs : AEStronglyMeasurable (fun z : Ω × α ↦ ∑ i ∈ s, r i z.1 • f i z.2) (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hm i).comp_fst.smul (Lp.aestronglyMeasurable (f i)).comp_snd
  have hsub : AEStronglyMeasurable (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - (Lp.curryEquiv 𝕜 X ν μ hp).symm g z) (ν.prod μ) :=
    hs.sub (Lp.aestronglyMeasurable _)
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hsub,
    ← eLpNorm_eNorm _ ((Lp.aestronglyMeasurable (S s)).sub (Lp.aestronglyMeasurable g))]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp s a f,
    (eventually_all_finset s).mpr (fun i _ ↦ ha i),
    Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp g] with ω hω hr hg
  unfold S
  rw [Pi.sub_apply, hω, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  have he := (Lp.coeFn_finsetSum s (fun i ↦ a i ω • f i)).trans
    (eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul (a i ω) (f i))
  refine eLpNorm_congr_ae ?_
  filter_upwards [he, hg] with x hx hxg
  simp only [Pi.sub_apply, hx, Finset.sum_apply, Pi.smul_apply, hxg]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i hi ↦ by rw [hr i hi])

end HasSum
