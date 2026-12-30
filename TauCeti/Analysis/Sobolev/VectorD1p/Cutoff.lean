/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Cutoffs of local Sobolev functions

Multiplying a function of class `W^{1,p}_loc(Ω) ∩ L^q_loc(Ω)` by a test function on `Ω` gives a
function in the homogeneous Sobolev space `D^{1,p}` of the whole space
(`TauCeti.MemW1pLoc.memD1p_testFunction_smul`). This turns statements about global members of
`D^{1,p}` into local ones.

## References

* L. C. Evans, *Partial Differential Equations*, second edition, Section 5.2.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {q p : ℝ≥0∞} {u : E → V}

/-- **Cutoffs.** If `u` is of class `W^{1,p}_loc(Ω)` and `L^q_loc(Ω)`, and `χ` is a test function on
`Ω`, then `χ u` lies in `L^q` and has a weak derivative in `Lᵖ` on the whole space. -/
theorem MemW1pLoc.memD1p_testFunction_smul (hu : MemW1pLoc p Ω u μ) (huq : MemLpLoc q Ω u μ)
    (χ : 𝓓(Ω, ℝ)) : MemD1p q p ⊤ (fun x => χ x • u x) μ := by
  set K := tsupport (χ : E → ℝ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hKm : NullMeasurableSet K μ := hK.measurableSet.nullMeasurableSet
  obtain ⟨hup, D, hD, hDp⟩ := memW1pLoc_iff.1 hu
  have hχ : MemLp (χ : E → ℝ) ∞ (μ.restrict K) :=
    (χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport).restrict _
  have hdχ : MemLp (fderiv ℝ (χ : E → ℝ)) ∞ (μ.restrict K) :=
    ((χ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (χ.hasCompactSupport.fderiv (𝕜 := ℝ))).restrict _
  have hu0 (x : E) (hx : x ∉ K) : χ x • u x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hG0 (x : E) (hx : x ∉ K) : χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
    ext v
    simp
  -- The product and its derivative, given by the Leibniz rule, vanish off the support of `χ`.
  have hu1 : K.indicator (fun x => χ x • u x) = fun x => χ x • u x :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (hu0 x h)
  have hG1 : K.indicator (fun x => χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x)) =
      fun x => χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x) :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (hG0 x h)
  refine memD1p_top_iff.2 ⟨?_, fun x => χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x),
    ?_, ?_⟩
  · rw [← hu1, memLp_indicator_iff_restrict hKm]
    exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin q hχ
      (memLpLoc_iff.1 huq K χ.tsupport_subset hK)
  · have h := (hD.contDiff_smul χ.contDiff).indicator_of_isCompact hK χ.tsupport_subset
      (.of_forall hu0) (.of_forall hG0)
    rwa [indicator_eq_self.2 ((indicator_eq_self.1 hu1).trans χ.tsupport_subset),
      indicator_eq_self.2 ((indicator_eq_self.1 hG1).trans χ.tsupport_subset)] at h
  · have h : MemLp (fun x => χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x)) p
        (μ.restrict K) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] V) →L[ℝ] E →L[ℝ] V).memLp_of_bilin p
        hχ (memLpLoc_iff.1 hDp K χ.tsupport_subset hK)).add
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E V).memLp_of_bilin p hdχ
            (memLpLoc_iff.1 hup K χ.tsupport_subset hK))
    rw [← hG1]
    exact (memLp_indicator_iff_restrict hKm).2 h

end TauCeti
