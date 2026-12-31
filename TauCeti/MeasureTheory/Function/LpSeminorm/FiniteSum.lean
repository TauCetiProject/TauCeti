/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.LpSeminorm.DominatedConvergence

/-!
# The `Lᵖ` seminorm of a finite sum as a function of its vectors

For finitely many scalar functions `φ i` in `Lᵖ(μ)`, the `Lᵖ` seminorm of the vector-valued
function `ω ↦ ∑ i, φ i ω • x i` is continuous in the vectors `x i`
(`TauCeti.continuous_eLpNorm_sum_smul`). The measure and the exponent `0 ≤ p ≤ ∞` are arbitrary, so
this includes the exponents `p < 1`, where `eLpNorm` is not a seminorm.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕜 E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {φ : ι → Ω → 𝕜}

private theorem aestronglyMeasurable_sum_smul (hφ : ∀ i, MemLp (φ i) p μ) (y : ι → E) :
    AEStronglyMeasurable (fun ω ↦ ∑ i, φ i ω • y i) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hφ i).aestronglyMeasurable.smul_const (y i)

/-- At `p = ∞` the essential bounds of the `φ i` make the seminorm Lipschitz in the vectors, by the
triangle inequality. -/
private theorem continuous_eLpNorm_top_sum_smul (hφ : ∀ i, MemLp (φ i) ∞ μ) :
    Continuous fun x : ι → E ↦ eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) ∞ μ := by
  have hb : ∀ᵐ ω ∂μ, ∀ i, ‖φ i ω‖ₑ ≤ eLpNorm (φ i) ∞ μ :=
    ae_all_iff.2 fun i ↦ by
      rw [eLpNorm_exponent_top (hφ i).aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
  have hle (y : ι → E) : eLpNorm (fun ω ↦ ∑ i, φ i ω • y i) ∞ μ ≤
      ∑ i, eLpNorm (φ i) ∞ μ * ‖y i‖ₑ := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_sum_smul hφ y)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hb.mono fun ω hω ↦ ?_)
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [eNorm_smul]
    exact mul_le_mul_left (hω i) _
  refine continuous_of_le_add_edist (∑ i, eLpNorm (φ i) ∞ μ)
    (ENNReal.sum_ne_top.2 fun i _ ↦ (hφ i).eLpNorm_ne_top) fun x y ↦ ?_
  calc eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) ∞ μ
      = eLpNorm ((fun ω ↦ ∑ i, φ i ω • y i) + fun ω ↦ ∑ i, φ i ω • (x - y) i) ∞ μ := by
        congr 1
        funext ω
        simp only [Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, ← smul_add,
          add_sub_cancel]
    _ ≤ eLpNorm (fun ω ↦ ∑ i, φ i ω • y i) ∞ μ +
        eLpNorm (fun ω ↦ ∑ i, φ i ω • (x - y) i) ∞ μ := eLpNorm_add_le le_top
    _ ≤ eLpNorm (fun ω ↦ ∑ i, φ i ω • y i) ∞ μ + (∑ i, eLpNorm (φ i) ∞ μ) * edist x y := by
        rw [Finset.sum_mul]
        gcongr
        refine (hle _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Pi.sub_apply, ← eDist_eq_eNorm_sub]
        gcongr
        exact edist_le_pi_edist x y i

/-- For finitely many scalar functions `φ i` in `Lᵖ`, the `Lᵖ` seminorm of `∑ i, φ i • x i` is
continuous in the vectors `x i`. The exponent is arbitrary, including `p < 1` and `p = ∞`. -/
theorem continuous_eLpNorm_sum_smul (hφ : ∀ i, MemLp (φ i) p μ) :
    Continuous fun x : ι → E ↦ eLpNorm (fun ω ↦ ∑ i, φ i ω • x i) p μ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact continuous_eLpNorm_top_sum_smul hφ
  have hm (y : ι → E) := aestronglyMeasurable_sum_smul hφ y
  -- At a finite exponent, use dominated convergence along a convergent, hence bounded, sequence.
  refine continuous_iff_seqContinuous.2 fun u x hu ↦ ?_
  obtain ⟨R, hR⟩ := hu.norm.bddAbove_range
  have hG : MemLp (fun ω ↦ ∑ i, ‖φ i ω‖ * R) p μ :=
    memLp_finsetSum _ fun i _ ↦ (hφ i).norm.mul_const R
  have h := tendsto_eLpNorm_of_ae_tendsto (l := atTop) hp
    (e := fun n ω ↦ ‖∑ i, φ i ω • u n i‖ₑ) (g := fun ω ↦ ‖∑ i, φ i ω • x i‖ₑ)
    (G := fun ω ↦ ‖∑ i, ‖φ i ω‖ * R‖ₑ) (fun n ↦ (hm (u n)).eNorm)
    (by rw [eLpNorm_eNorm _ hG.aestronglyMeasurable]; exact hG.eLpNorm_lt_top)
    (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · simpa only [Function.comp_def, eLpNorm_eNorm _ (hm _)] using h
  · refine eNorm_le_iff_norm_le.2 ((norm_sum_le_of_le _ fun i _ ↦ ?_).trans (le_abs_self _))
    rw [norm_smul]
    gcongr
    exact (norm_le_pi_norm (u n) i).trans (hR ⟨n, rfl⟩)
  · have hω : Continuous fun y : ι → E ↦ ∑ i, φ i ω • y i := by fun_prop
    exact ((hω.tendsto x).comp hu).eNorm

end TauCeti
