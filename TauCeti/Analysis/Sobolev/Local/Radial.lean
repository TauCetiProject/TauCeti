/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Critical radial singularity in local Sobolev classes

On a finite-dimensional real inner product space of dimension `d ≥ 2`, the normalized radial map
`NormedSpace.normalize : E → E` (`x ↦ ‖x‖⁻¹ • x`) belongs to `TauCeti.MemWkpLoc p U 1` on any
set `U` whose interior contains the origin if and only if `p < d`
(`TauCeti.memWkpLoc_one_normalize_iff`), and lies in `TauCeti.MemWkpLoc p U 1` on every set for
`p < d` (`TauCeti.memWkpLoc_one_normalize`).

## Main declarations

* `TauCeti.memWkpLoc_one_normalize`: `NormedSpace.normalize` is in `W^{1,p}_loc` everywhere for
  `p < dim E` when `1 < dim E`.
* `TauCeti.memWkpLoc_one_normalize_iff`: sharpness on `NormedSpace.normalize` in `MemWkpLoc p U 1`.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

section RadialSingularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- In dimension `d ≥ 2`, the normalized radial map `NormedSpace.normalize` (`x ↦ ‖x‖⁻¹ • x`)
lies in `MemWkpLoc p U 1` on every set whenever `p < d`. -/
theorem memWkpLoc_one_normalize {p : ℝ≥0∞} {U : Set E} (hd : 1 < Module.finrank ℝ E)
    (hp : p < Module.finrank ℝ E) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hd)
  let D : E → E →L[ℝ] E := fun x => ‖x‖ ^ (-1 : ℝ) • ContinuousLinearMap.id ℝ E +
    ((-1 * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x).smulRight x
  have hweak : HasWeakFDerivOn volume (⊤ : Opens E) (NormedSpace.normalize : E → E) D := by
    have hp' : -max 1 (Module.finrank ℝ E : ℝ) < -1 := by
      have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
      linarith [le_max_right (1 : ℝ) (Module.finrank ℝ E)]
    convert hasWeakFDerivOn_norm_rpow_smul_self (μ := volume) hp' ⊤ using 1
    funext x
    rw [Real.rpow_neg_one]
    rfl
  refine (memWkpLoc_succ_iff_of_isOpen.2 ⟨memLpLoc_iff.2 fun K _ hK => ?_, D, hweak,
    memWkpLoc_zero_iff.2 (memLpLoc_iff.2 fun K _ hK => ?_)⟩).mono
      ((Set.subset_univ U).trans_eq Opens.coe_top.symm)
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    refine MemLp.of_bound
      (by unfold NormedSpace.normalize; fun_prop : Measurable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [NormedSpace.normalize, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · have hd_r : -(Module.finrank ℝ E : ℝ) < -1 := by
      have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
      linarith
    have hDmeas : AEStronglyMeasurable D (volume.restrict K) :=
      (locallyIntegrable_rpow_smul_id_add_smulRight (μ := volume) hd_r)
        |>.aestronglyMeasurable.restrict
    refine ((hK.isBounded.memLp_norm_inv_restrict (mu := volume) hp).const_mul
      (1 + |(-1 : ℝ)|)).of_le hDmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
    exact norm_rpow_smul_id_add_smulRight_le (-1) x

/-- **Sharpness on the unit radial map.** On a finite-dimensional real inner product space `E` of
dimension `d ≥ 2` and a set `U` whose interior contains `0`, the normalized radial map
`NormedSpace.normalize` (`x ↦ ‖x‖⁻¹ • x`) belongs to `MemWkpLoc p U 1` if and only if
`p < Module.finrank ℝ E`. -/
theorem memWkpLoc_one_normalize_iff {p : ℝ≥0∞} {U : Set E} (hd : 1 < Module.finrank ℝ E)
    (h0 : (0 : E) ∈ interior U) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) ↔ p < Module.finrank ℝ E := by
  refine ⟨fun hu => ?_, memWkpLoc_one_normalize hd⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hd)
  let D : E → E →L[ℝ] E := fun x => ‖x‖ ^ (-1 : ℝ) • ContinuousLinearMap.id ℝ E +
    ((-1 * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x).smulRight x
  have hweak : HasWeakFDerivOn volume (Opens.interior U) (NormedSpace.normalize : E → E) D := by
    have hp' : -max 1 (Module.finrank ℝ E : ℝ) < -1 := by
      have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
      linarith [le_max_right (1 : ℝ) (Module.finrank ℝ E)]
    convert hasWeakFDerivOn_norm_rpow_smul_self (μ := volume) hp' (Opens.interior U) using 1
    funext x
    rw [Real.rpow_neg_one]
    rfl
  have hDLp : MemLpLoc p (Opens.interior U) D :=
    (hu.mono interior_subset).memLpLoc_of_hasWeakFDerivOn hweak
  have htr : (fun x => traceCLM ℝ E (D x)) =
      fun x : E => ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖⁻¹ := by
    funext x
    rw [traceCLM_apply, trace_rpow_smul_id_add_smulRight, Real.rpow_neg_one, ← sub_eq_add_neg]
  have hscLp :
      MemLpLoc p (Opens.interior U) (fun x : E => ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖⁻¹) :=
    htr ▸ hDLp.clm_comp (traceCLM ℝ E)
  have hc_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hinvLp : MemLpLoc p (Opens.interior U) (fun x : E => ‖x‖⁻¹) := by
    simpa [Pi.smul_def, smul_eq_mul, inv_mul_cancel_left₀ hc_ne] using
      hscLp.const_smul ((Module.finrank ℝ E : ℝ) - 1)⁻¹
  exact (memLpLoc_norm_inv_iff_lt_finrank (isOpen_interior.mem_nhds h0)).1 hinvLp

end RadialSingularity

end TauCeti
