/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Analysis.Normed.Module.UMD.Martingale
import TauCeti.Probability.Martingale.Difference.Localization
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration

/-!
# Sharp UMD tests on a fixed measure space

The difference-only test, the test with the initial value only in the denominator,
and the test transforming the initial value all characterize the same admissible
constants. To recover the cube bound it suffices to test all filtrations on a single
nonzero atomless σ-finite space. A positive event of finite measure carries each
uniform Boolean cube. Pull back `lpDifferences_paleyWalshIncrement_finiteWordBits`
and extend by zero to get the same scaling factor on both sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.UMD
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {p : ℝ≥0∞} {C : ℝ≥0}

/-- Testing all finite Lᵖ difference sequences on one nonzero atomless σ-finite
space detects exactly the admissible cube constants. -/
theorem cubeBound_iff_lpDifferences [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure Ω) [SigmaFinite μ] [NeZero μ] [NoAtoms μ] (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    CubeBound 𝕜 E p C ↔ ∀ (F : Filtration ℕ m) (n : ℕ) (d : Fin n → Ω → E),
      LpDifferences μ F p d → ∀ c : Fin n → 𝕜, (∀ i, ‖c i‖ = 1) →
        eLpNorm (fun ω ↦ ∑ i, c i • d i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  refine ⟨fun h _ _ _ hd c hc ↦ h.eLpNorm_sum_smul_le_of_lpDifferences hd hp hptop c hc, ?_⟩
  intro h
  refine cubeBound_iff.mpr fun n v c hc ↦ ?_
  obtain ⟨G, e, k, he, hk₀, hk, hnorm⟩ :=
    (lpDifferences_paleyWalshIncrement_finiteWordBits n v p).exists_lpDifferences_of_noAtoms μ 𝕜
  have ht := h G n e he (fun i ↦ c i) (fun i ↦ hc i)
  have hplain := hnorm 1
  simp only [Pi.one_apply, one_smul] at hplain
  rw [hnorm (fun i ↦ c i), hplain, mul_left_comm] at ht
  rw [paleyWalshCube_zero_smul_eq_sum, ← paleyWalshProcess_finiteWordBits,
    paleyWalshProcess_zero_eq_sum]
  exact (ENNReal.mul_le_mul_iff_right hk₀ hk).mp ht

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- The same constants are detected with any fixed initial coefficient in the unit
disk. Taking `a = 0` gives the terminal-denominator test, and taking any scalar sign
gives the test transforming the initial value. -/
theorem cubeBound_iff_lpDifferences_with_initial_value (μ : Measure Ω)
    [SigmaFinite μ] [NeZero μ] [NoAtoms μ] (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {a : 𝕜} (ha : ‖a‖ ≤ 1) :
    CubeBound 𝕜 E p C ↔ ∀ (F : Filtration ℕ m) (n : ℕ) (d : Fin n → Ω → E),
      LpDifferences μ F p d → ∀ x : Ω → E, AEStronglyMeasurable[F 0] x μ →
        ∀ c : Fin n → 𝕜, (∀ i, ‖c i‖ = 1) →
          eLpNorm (fun ω ↦ a • x ω + ∑ i, c i • d i ω) p μ ≤
            C * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ := by
  refine ⟨fun h _ _ _ hd _ hx c hc ↦
    h.eLpNorm_smul_add_sum_smul_le_of_lpDifferences hd hp hptop hx a ha c (fun i ↦ (hc i).le),
    fun h ↦ (μ.cubeBound_iff_lpDifferences hp hptop).mpr fun F n d hd c hc ↦ ?_⟩
  simpa only [smul_zero, zero_add] using
    h F n d hd (fun _ ↦ 0) aestronglyMeasurable_const c hc

end MeasureTheory.Measure
