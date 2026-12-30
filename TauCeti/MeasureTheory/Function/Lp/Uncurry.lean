/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Uncurrying series of elementary tensors

An unconditional expansion in an iterated Bochner space gives convergence of the
pointwise finite sums in the product norm. This lets one work with scalar random
coefficients as classes until the final convergence statement.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

/-- An iterated Bochner sum of scalar-vector tensors converges in the product norm
to the uncurried sum. Each scalar coefficient may be given by any representative. -/
theorem HasSum.tendsto_eLpNorm_sum_smul_prod {ι Ω α 𝕜 E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ν : Measure Ω} {μ : Measure α} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ι → Lp 𝕜 p ν} {f : ι → Lp E p μ} {F : Lp (Lp E p μ) p ν}
    (h : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)) F)
    (hp : p ≠ ∞) {r : ι → Ω → 𝕜} (ha : ∀ i, ⇑(a i) =ᵐ[ν] r i) :
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - (Lp.curryEquiv 𝕜 E ν μ hp).symm F z)
        p (ν.prod μ)) atTop (𝓝 0) := by
  let G := (Lp.curryEquiv 𝕜 E ν μ hp).symm F
  refine (tendsto_iff_eNorm_sub_tendsto_zero.mp h).congr' (.of_forall fun s ↦ ?_)
  have hm : AEStronglyMeasurable (fun z : Ω × α ↦ ∑ i ∈ s, r i z.1 • f i z.2)
      (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((Lp.aestronglyMeasurable (a i)).congr (ha i)).comp_fst.smul
        (Lp.aestronglyMeasurable (f i)).comp_snd
  have hm' : AEStronglyMeasurable (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - G z) (ν.prod μ) := hm.sub (Lp.aestronglyMeasurable G)
  dsimp only
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _),
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm']
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub
    (∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)) F,
    Lp.coeFn_sum_toSpanSingleton_compLp s a f,
    (eventually_all_finset s).mpr (fun i _ ↦ ha i), Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp F]
    with ω hsub hsum hω hF
  rw [hsub, Pi.sub_apply, hsum, Finset.sum_congr rfl
    (fun i hi ↦ congrArg (· • f i) (hω i hi)), Lp.eNorm_def]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
    ((Lp.coeFn_finsetSum_smul s (fun i ↦ r i ω) f).sub hF))
