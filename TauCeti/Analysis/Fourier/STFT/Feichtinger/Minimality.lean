/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Synthesis
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator

/-!
# Minimality of Feichtinger's algebra

An essentially bounded measurable lift of a single nonzero shift orbit to a Banach space
suffices to lift every Feichtinger signal by integration. This is the L² version of
Faulhuber, *Time-Frequency Analysis*, Theorem 8.22, with explicit orbit hypotheses.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "S₀" => FeichtingerAlgebra E

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- If the shifts of a nonzero Feichtinger window have an essentially bounded measurable lift along
`j`, then all Feichtinger signals lift by a continuous linear injection. For injective
`j` this identifies the algebra with a subspace of `B` inside L². -/
theorem exists_injective_lift_of_memLp_of_ae_map_eq_shift (j : B →L[ℂ] H) {g : S₀} (hg : g ≠ 0)
    {v : E × E → B} (hv : MemLp v ∞ volume)
    (hj : ∀ᵐ z ∂volume, j (v z) = TimeFrequencyAnalysis.shift z g.toL2) :
    ∃ T : S₀ →L[ℂ] B, Function.Injective T ∧ ∀ f, j (T f) = f.toL2 := by
  let c := (‖g.toL2‖ ^ 2 : ℂ)
  have hc : c ≠ 0 := by
    have hn : g.toL2 ≠ 0 := mt toL2_eq_zero.mp hg
    simp [c, hn]
  let T := c⁻¹ • (representableOperatorMap ℂ (hv.toLp v)).comp (analysisL1 g)
  have he (f : S₀) : j (T f) = f.toL2 := by
    have hi : Integrable fun z ↦ analysisL1 g f z • v z :=
      (L1.integrable_coeFn _).smul_of_top_left hv
    have hm : (∫ z, j (analysisL1 g f z • v z)) = c • f.toL2 := by
      have h := integral_stft_smul_shift (integrable_stft_toL2 g f) g.toL2
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards [hj, coeFn_analysisL1 g f] with z hz ha
      simp only [map_smul, hz, ha]
    rw [j.integral_comp_comm hi] at hm
    simp [T, representableOperatorMap_toLp, hm, hc]
  exact ⟨T, fun f h e ↦ toL2_injective ((he f).symm.trans ((congrArg j e).trans (he h))), he⟩

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
