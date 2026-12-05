/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Norm powers in the first-order local Sobolev class

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `d`, with a Borel
additive Haar measure. For `1 ≤ p < ∞` and `s ≠ 0`, the norm power `x ↦ ‖x‖ ^ s` is in
`TauCeti.MemW1pLoc p Ω` for an open `Ω` containing the origin exactly when `(s - 1) p > -d`
(`TauCeti.memW1pLoc_norm_rpow_iff`). When the exponent condition holds, the function is in the
class on every open set (`TauCeti.memW1pLoc_norm_rpow`), with weak derivative its classical
derivative `s ‖x‖ ^ (s - 2) ⟪x, ·⟫` (`TauCeti.hasWeakFDerivOn_norm_rpow`), of norm
`|s| ‖x‖ ^ (s - 1)`. When it fails, the function is in the class on no open set containing the
origin (`TauCeti.not_memW1pLoc_norm_rpow`).

## References

* L. C. Evans, *Partial Differential Equations*, second edition, Section 5.2 (the example
  `|x| ^ (-α)` on the unit ball).
-/

public section

open MeasureTheory Metric Module TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {s : ℝ}

/-- For `1 ≤ p < ∞`, the norm power `x ↦ ‖x‖ ^ s` is in `W^{1,p}_loc` on every open set when
`(s - 1) p > -d`, `d` the dimension. -/
theorem memW1pLoc_norm_rpow (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hs : -(finrank ℝ E : ℝ) < (s - 1) * p.toReal) (Ω : Opens E) :
    MemW1pLoc p Ω (fun x : E ↦ ‖x‖ ^ s) μ := by
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  -- The exponent condition gives `s > 1 - d`, so the weak derivative is the classical one.
  have hs1 : 1 - (finrank ℝ E : ℝ) < s := by
    by_contra! h
    have h' : s - 1 ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonpos_left hpr h']
  refine memW1pLoc_iff.2 ⟨memLpLoc_iff.2 fun K _ hK ↦
    hK.isBounded.memLp_norm_rpow_restrict hp (by nlinarith), _, hasWeakFDerivOn_norm_rpow hs1 Ω,
    memLpLoc_iff.2 fun K _ hK ↦ ?_⟩
  refine ((hK.isBounded.memLp_norm_rpow_restrict (mu := μ) hp hs).const_mul |s|).of_le
    (locallyIntegrable_norm_rpow_smul_innerSL hs1).aestronglyMeasurable.restrict
    (ae_of_all _ fun x ↦ (norm_rpow_smul_innerSL_le s x).trans (le_of_eq ?_))
  rw [Real.norm_of_nonneg (by positivity)]

/-- For `s ≠ 0`, if `(s - 1) p ≤ -d`, `d` the dimension of a nontrivial space, then
`x ↦ ‖x‖ ^ s` is not in `W^{1,p}_loc` on any open set containing the origin. The hypothesis
forces `0 < p < ∞`. -/
theorem not_memW1pLoc_norm_rpow [Nontrivial E] {Ω : Opens E} (h0 : (0 : E) ∈ Ω) (hs0 : s ≠ 0)
    (hs : (s - 1) * p.toReal ≤ -(finrank ℝ E : ℝ)) :
    ¬ MemW1pLoc p Ω (fun x : E ↦ ‖x‖ ^ s) μ := by
  intro h
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp only [ENNReal.toReal_zero, mul_zero] at hs
    linarith
  have hp : p ≠ ∞ := by
    rintro rfl
    simp only [ENNReal.toReal_top, mul_zero] at hs
    linarith
  obtain ⟨_, D, hD, hDp⟩ := memW1pLoc_iff.1 h
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds h0)
  -- The weak derivative is `p`-integrable on a closed ball about the origin inside `Ω`.
  have hint := (memLpLoc_iff.1 hDp _ hrΩ (isCompact_closedBall 0 r)).integrable_norm_rpow hp0 hp
  exact hs.not_gt <| hD.neg_finrank_lt_sub_one_mul_of_integrableOn hs0 hr
    (ball_subset_closedBall.trans hrΩ) (IntegrableOn.mono_set hint ball_subset_closedBall)

/-- **Local `W^{1,p}` membership of a norm power.** For `1 ≤ p < ∞`, `s ≠ 0` and an open `Ω`
containing the origin of a nontrivial space of dimension `d`, `x ↦ ‖x‖ ^ s` is in `W^{1,p}_loc`
on `Ω` exactly when `(s - 1) p > -d`. -/
theorem memW1pLoc_norm_rpow_iff [Nontrivial E] (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Ω : Opens E}
    (h0 : (0 : E) ∈ Ω) (hs0 : s ≠ 0) :
    MemW1pLoc p Ω (fun x : E ↦ ‖x‖ ^ s) μ ↔ -(finrank ℝ E : ℝ) < (s - 1) * p.toReal :=
  ⟨fun h ↦ not_le.1 fun hs ↦ not_memW1pLoc_norm_rpow h0 hs0 hs h,
    fun hs ↦ memW1pLoc_norm_rpow hp1 hp hs Ω⟩

end TauCeti
