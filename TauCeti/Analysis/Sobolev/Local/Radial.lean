/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Comparison
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Critical inverse-norm and radial singularities in local Sobolev classes

On a finite-dimensional real inner product space of dimension `d ≥ 2`, the normalized radial map
`NormedSpace.normalize : E → E` (`x ↦ ‖x‖⁻¹ • x`) belongs to `TauCeti.MemW1pLoc p Ω` near the
origin if and only if `p < d` (`TauCeti.memW1pLoc_norm_inv_smul_iff`). Passing through
`TauCeti.memWkpLoc_one_iff_memW1pLoc`, `NormedSpace.normalize` lies in `TauCeti.MemWkpLoc p U 1`
near the origin if and only if `p < d` (`TauCeti.memWkpLoc_one_normalize_iff`), and lies in
`TauCeti.MemWkpLoc p U 1` on every set for `p < d` (`TauCeti.memWkpLoc_one_normalize`).

## Main declarations

* `TauCeti.memW1pLoc_norm_inv_smul_iff`: sharpness on the unit radial map `x ↦ ‖x‖⁻¹ • x` in
  `MemW1pLoc p Ω`.
* `TauCeti.memWkpLoc_one_normalize`: `NormedSpace.normalize` is in `W^{1,p}_loc` everywhere for
  `p < dim E` when `1 < dim E`.
* `TauCeti.memWkpLoc_one_normalize_iff`: characterization `MemWkpLoc p U 1 NormedSpace.normalize ↔
  p < dim E` near the origin for `1 < dim E`.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

section RadialSingularity

/-- **Sharpness on the unit radial map.** On a finite-dimensional real inner product space `E` of
dimension `d ≥ 2` and an open set `Ω` containing `0`, the unit radial map `x ↦ ‖x‖⁻¹ • x` belongs
to `MemW1pLoc p Ω` if and only if `p < Module.finrank ℝ E`. -/
theorem memW1pLoc_norm_inv_smul_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} {Ω : Opens E} (hd : 2 ≤ Module.finrank ℝ E) (h0 : (0 : E) ∈ Ω) :
    MemW1pLoc p Ω (fun x : E => ‖x‖⁻¹ • x) μ ↔ p < Module.finrank ℝ E := by
  have hd1 : 1 < Module.finrank ℝ E := lt_of_lt_of_le one_lt_two hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hd1)
  let D : E → E →L[ℝ] E := fun x => ‖x‖ ^ (-1 : ℝ) • ContinuousLinearMap.id ℝ E +
    ((-1 * ‖x‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ x).smulRight x
  have hweak : HasWeakFDerivOn μ Ω (fun x : E => ‖x‖⁻¹ • x) D := by
    have hp : -max 1 (Module.finrank ℝ E : ℝ) < -1 := by
      have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd1
      linarith [le_max_right (1 : ℝ) (Module.finrank ℝ E)]
    convert hasWeakFDerivOn_norm_rpow_smul_self (μ := μ) hp Ω using 1
    funext x
    rw [Real.rpow_neg_one]
  constructor
  · intro hu
    have hDLp : MemLpLoc p Ω D μ := hu.memLpLoc_of_hasWeakFDerivOn hweak
    have htr : (fun x => traceCLM ℝ E (D x)) =
        fun x : E => ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖⁻¹ := by
      funext x
      rw [traceCLM_apply, trace_rpow_smul_id_add_smulRight, Real.rpow_neg_one, ← sub_eq_add_neg]
    have hscLp : MemLpLoc p Ω (fun x : E => ((Module.finrank ℝ E : ℝ) - 1) * ‖x‖⁻¹) μ :=
      htr ▸ hDLp.clm_comp (traceCLM ℝ E)
    have hc_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.2 hd
      linarith
    have hinvLp : MemLpLoc p Ω (fun x : E => ‖x‖⁻¹) μ := by
      simpa [Pi.smul_def, smul_eq_mul, inv_mul_cancel_left₀ hc_ne] using
        hscLp.const_smul ((Module.finrank ℝ E : ℝ) - 1)⁻¹
    exact (memLpLoc_norm_inv_iff_lt_finrank (Ω.isOpen.mem_nhds h0)).1 hinvLp
  · intro hp
    refine memW1pLoc_iff.2 ⟨memLpLoc_iff.2 fun K _ hK => ?_, D, hweak,
      memLpLoc_iff.2 fun K _ hK => ?_⟩
    · have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      refine MemLp.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    · have hd_r : -(Module.finrank ℝ E : ℝ) < -1 := by
        have : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.2 hd
        linarith
      have hDmeas : AEStronglyMeasurable D (μ.restrict K) :=
        (locallyIntegrable_rpow_smul_id_add_smulRight (μ := μ) hd_r).aestronglyMeasurable.restrict
      refine ((hK.isBounded.memLp_norm_inv_restrict (mu := μ) hp).const_mul
        (1 + |(-1 : ℝ)|)).of_le hDmeas (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
      exact norm_rpow_smul_id_add_smulRight_le (-1) x

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {p : ENNReal} {U : Set E}

/-- In dimension `d ≥ 2`, the normalized radial map `NormedSpace.normalize` (`x ↦ ‖x‖⁻¹ • x`)
lies in `MemWkpLoc p U 1` on every set whenever `p < d`. -/
theorem memWkpLoc_one_normalize (hd : 1 < Module.finrank ℝ E) (hp : p < Module.finrank ℝ E) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) :=
  (memWkpLoc_one_iff_memW1pLoc.2 <|
    (memW1pLoc_norm_inv_smul_iff (μ := volume) (Ω := (⊤ : Opens E)) hd
      (Set.mem_univ 0)).2 hp).mono (Set.subset_univ U)

/-- **Critical exponent for `NormedSpace.normalize`.** On a finite-dimensional real inner product
space of dimension `d ≥ 2`, `NormedSpace.normalize` lies in `MemWkpLoc p U 1` on any set whose
interior contains the origin iff `p < d`. -/
theorem memWkpLoc_one_normalize_iff (hd : 1 < Module.finrank ℝ E) (h0 : (0 : E) ∈ interior U) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) ↔ p < Module.finrank ℝ E :=
  ⟨fun h => (memW1pLoc_norm_inv_smul_iff (μ := volume) (Ω := Opens.interior U) hd h0).1
      (memWkpLoc_one_iff_memW1pLoc.1 (h.mono interior_subset)),
    fun hp => memWkpLoc_one_normalize hd hp⟩

end Normalize

end RadialSingularity

end TauCeti
