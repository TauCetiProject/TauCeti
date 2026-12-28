/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinConstant
import TauCeti.Probability.Martingale.FiniteConditioning
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Finite probability tests for Stein constants

A Stein bound can be tested on finite discrete probability spaces with arbitrary atom
masses. The finite tests need no boundedness or measurability assumptions on the
coefficients. The reduction also applies to the bound `∞`, where cancellation in the
unconditioned sum still forces cancellation in the conditioned sum.

The common model of `MeasureTheory.Filtration.exists_fin_eLpNorm_condExp_sub_lt_of_family`
approximates the conditioned coefficients in `L¹`. Its contraction property for the
linear map sending coefficients to their vector sum controls the `L∞` denominator
even when the individual coefficients are large compared with that sum.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Definition 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 ι E : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : ι → E} {C : ℝ≥0∞}

/-- A family admits the Stein bound `C` if and only if it passes every test on a finite
probability space, with arbitrary masses, filtration and ordering of distinct indices. -/
theorem steinBound_iff_fin :
    SteinBound 𝕜 x C ↔
      ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
        (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
        (i : Fin n ↪ ι) (a : Fin n → Fin N → 𝕜),
        eLpNorm (fun ω ↦ ∑ j : Fin n, μ[a j | F j.val] ω • x (i j)) 1 μ ≤
          C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := by
  rw [steinBound_iff]
  refine ⟨fun h N μ _ F n i a ↦ h _ μ F n i a (fun _ ↦ .of_discrete), ?_⟩
  intro h Ω m μ _ F n i a ha
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let T : (Fin n → 𝕜) →L[ℝ] E :=
    ∑ j, (ContinuousLinearMap.proj j : (Fin n → 𝕜) →L[ℝ] 𝕜).smulRight (x (i j))
  have hT (c : Fin n → 𝕜) : T c = ∑ j, c j • x (i j) := by simp [T]
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := ∑ j, ‖x (i j)‖ₑ)
    (ENNReal.sum_ne_top.mpr fun _ _ ↦ eNorm_ne_top) fun ε hε ↦ ?_
  obtain ⟨N, π, H, b, hπ, hb, hcontract⟩ :=
    F.exists_fin_eLpNorm_condExp_sub_lt_of_family
      (fun j ↦ (ha j).mono_exponent le_top) le_rfl ENNReal.one_ne_top n
      (ENNReal.ofReal_pos.mpr hε).ne'
  have : IsProbabilityMeasure (μ.map π) := (Measure.isProbabilityMeasure_map_iff
    hπ.aemeasurable).mpr inferInstance
  let g := fun z ↦ ∑ j : Fin n, (μ.map π)[b j | H j.val] z • x (i j)
  let d := fun j : Fin n ↦ μ[a j | F j.val] - (μ.map π)[b j | H j.val] ∘ π
  have heq : (fun ω ↦ ∑ j : Fin n, μ[a j | F j.val] ω • x (i j)) =
      g ∘ π + ∑ j, fun ω ↦ d j ω • x (i j) := by
    funext ω
    simp [g, d, Finset.sum_apply, sub_smul, Finset.sum_sub_distrib]
  rw [heq]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · rw [← eLpNorm_map_measure .of_discrete hπ.aemeasurable]
    refine (h N (μ.map π) H n i b).trans (mul_le_mul_right ?_ _)
    simpa only [hT] using hcontract T ∞ le_top
  · rw [Finset.mul_sum]
    refine (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hbj := hb j j.val j.isLt.le
    have hd : AEStronglyMeasurable (d j) μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_lt hbj)
    rw [hd.eLpNorm_smul_const]
    exact mul_le_mul_left hbj.le _

end TauCeti
