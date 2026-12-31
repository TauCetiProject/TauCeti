/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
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
  obtain ⟨hup, D, hD, hDp⟩ := memW1pLoc_iff.1 hu
  -- The product and its derivative, given by the Leibniz rule, vanish off the support of `χ`.
  have hu0 (x : E) (hx : x ∉ K) : χ x • u x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hG0 (x : E) (hx : x ∉ K) : χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
    ext v
    simp
  refine memD1p_top_iff.2
    ⟨huq.memLp_smul_of_hasCompactSupport χ.continuous χ.hasCompactSupport χ.tsupport_subset,
      fun x => χ x • D x + (fderiv ℝ (χ : E → ℝ) x).smulRight (u x), ?_, ?_⟩
  · have h := (hD.contDiff_smul χ.contDiff).indicator_of_isCompact hK χ.tsupport_subset
      (.of_forall hu0) (.of_forall hG0)
    rwa [indicator_eq_self.2 fun x hx => χ.tsupport_subset (by_contra fun h => hx (hu0 x h)),
      indicator_eq_self.2 fun x hx => χ.tsupport_subset (by_contra fun h => hx (hG0 x h))] at h
  · have hdχ : MemLpLoc ∞ Ω
        (fun x => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E V (fderiv ℝ (χ : E → ℝ) x)) μ :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E V).continuous.comp
        (χ.contDiff.continuous_fderiv (by simp))).memLpLoc
    exact ((hDp.continuousOn_smul χ.continuous.continuousOn).add
      (hdχ.clm_apply hup)).memLp_of_forall_notMem_eq_zero hK χ.tsupport_subset hG0

end TauCeti
