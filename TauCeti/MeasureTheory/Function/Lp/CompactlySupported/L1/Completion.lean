/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.L1.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Completion equivalence between `CompactlySupportedL1` and Bochner `L¹`

This file isolates the density and completion identification for
`TauCeti.CompactlySupportedL1 tag E μ` so users of the basic `L¹` wrapper or `liftCLM` do not have
to import Urysohn's lemma and `Lᵖ` density theory.

On a weakly locally compact `R₁` Borel space `X` equipped with a measure `μ` that is finite on
compact sets and inner regular with respect to compact sets on sets of finite measure,
`CompactlySupportedL1.toL1 𝕜` has dense range in `Lp E 1 μ` (`denseRange_toL1`,
`denseRange_toL1LI`) whenever `E` is a real normed space, and extends for any normed scalar ring
`𝕜` and complete target `E` to a `𝕜`-linear isometric equivalence
`CompactlySupportedL1.completionEquivL1 tag E μ 𝕜` between
`UniformSpace.Completion (CompactlySupportedL1 tag E μ)` and `Lp E 1 μ`, commuting with
retagging equivalences `(retagLIE tag tag' E μ 𝕜).completion`.
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CompactlySupported

namespace TauCeti.CompactlySupportedL1

section CompletionEquiv

variable {ι : Type*} {tag : ι} {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ] [R1Space X] [WeaklyLocallyCompactSpace X] [BorelSpace X]
  [NormedSpace ℝ E] [μ.InnerRegularCompactLTTop]

section DenseRange

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- `CompactlySupportedL1` has dense image in `Lp E 1 μ` on a weakly locally compact `R₁` Borel
space for a real normed space `E` and a measure finite on compact sets and inner regular for
compact sets on sets of finite measure. -/
theorem denseRange_toL1 : DenseRange (toL1 (tag := tag) (E := E) (μ := μ) 𝕜) := by
  refine (CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ 𝕜).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨ofFun f, toL1_eq_toLp 𝕜 (ofFun f)⟩

/-- `toL1LI` has dense range in `Lp E 1 μ`. -/
theorem denseRange_toL1LI : DenseRange (toL1LI tag E μ 𝕜) := by
  have hfun : (⇑(toL1LI tag E μ 𝕜)) = ⇑(toL1 (tag := tag) (E := E) (μ := μ) 𝕜) :=
    funext fun f => toL1LI_apply 𝕜 f
  rw [DenseRange, hfun]
  exact denseRange_toL1 𝕜

end DenseRange

section Complete

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [CompleteSpace E]

variable (tag E μ) in
/-- **Identification of the abstract `L¹` completion with Bochner `L¹`**: `toL1` extends to a
`𝕜`-linear isometric equivalence between `UniformSpace.Completion (CompactlySupportedL1 tag E μ)`
and `Lp E 1 μ`, valid over any normed ring of scalars `𝕜`. -/
def completionEquivL1 : Completion (CompactlySupportedL1 tag E μ) ≃ₗᵢ[𝕜] Lp E 1 μ :=
  LinearIsometryEquiv.ofSurjective (toL1LI tag E μ 𝕜).fromCompletion
    ((toL1LI tag E μ 𝕜).fromCompletion_surjective_of_denseRange (denseRange_toL1LI 𝕜))

@[simp]
theorem completionEquivL1_coe (f : CompactlySupportedL1 tag E μ) :
    completionEquivL1 tag E μ 𝕜 f = toL1 𝕜 f := by
  rw [completionEquivL1, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe, toL1LI_apply]

@[simp]
theorem completionEquivL1_symm_toL1 (f : CompactlySupportedL1 tag E μ) :
    (completionEquivL1 tag E μ 𝕜).symm (toL1 𝕜 f) = f := by
  apply (completionEquivL1 tag E μ 𝕜).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_coe]

@[simp]
theorem completionEquivL1_symm_toLp (f : C_c(X, E)) :
    (completionEquivL1 tag E μ 𝕜).symm (CompactlySupportedContinuousMap.toLp 1 μ 𝕜 f) =
      ((ofFun f : CompactlySupportedL1 tag E μ) : Completion (CompactlySupportedL1 tag E μ)) := by
  rw [← toL1_eq_toLp 𝕜 (ofFun f), completionEquivL1_symm_toL1]

section Retag

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- `Completion.map (retagLIE tag tag' E μ 𝕜)` commutes with `completionEquivL1`, acting as the
identity on Bochner `Lp E 1 μ`. -/
@[simp]
theorem completionEquivL1_map_retagLIE {ι' : Type*} (tag' : ι')
    (x : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag' E μ 𝕜 (Completion.map (retagLIE tag tag' E μ 𝕜) x) =
      completionEquivL1 tag E μ 𝕜 x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    simp only [Completion.map_coe (retagLIE tag tag' E μ 𝕜).isometry.uniformContinuous,
      completionEquivL1_coe, toL1_eq_toLp 𝕜, toFun_retagLIE]

/-- `(retagLIE tag tag' E μ 𝕜).completion` commutes with `completionEquivL1`, acting as the
identity on Bochner `Lp E 1 μ`. -/
theorem completionEquivL1_retagLIE_completion {ι' : Type*} (tag' : ι')
    (x : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag' E μ 𝕜 ((retagLIE tag tag' E μ 𝕜).completion x) =
      completionEquivL1 tag E μ 𝕜 x := by
  simpa only [LinearIsometryEquiv.coe_completion] using completionEquivL1_map_retagLIE tag' x

/-- `Completion.map (retagLIE tag tag' E μ 𝕜).symm` commutes with `completionEquivL1`. -/
@[simp]
theorem completionEquivL1_map_retagLIE_symm {ι' : Type*} (tag' : ι')
    (y : Completion (CompactlySupportedL1 tag' E μ)) :
    completionEquivL1 tag E μ 𝕜 (Completion.map (retagLIE tag tag' E μ 𝕜).symm y) =
      completionEquivL1 tag' E μ 𝕜 y := by
  calc
    completionEquivL1 tag E μ 𝕜 (Completion.map (retagLIE tag tag' E μ 𝕜).symm y)
      = completionEquivL1 tag' E μ 𝕜
          (Completion.map (retagLIE tag tag' E μ 𝕜)
            (Completion.map (retagLIE tag tag' E μ 𝕜).symm y)) :=
        (completionEquivL1_map_retagLIE tag' _).symm
    _ = completionEquivL1 tag' E μ 𝕜 y := by
        simp only [← LinearIsometryEquiv.coe_completion, ← LinearIsometryEquiv.completion_symm,
          LinearIsometryEquiv.apply_symm_apply]

/-- The inverse `(retagLIE tag tag' E μ 𝕜).completion.symm` commutes with
`completionEquivL1`. -/
theorem completionEquivL1_retagLIE_completion_symm {ι' : Type*} (tag' : ι')
    (y : Completion (CompactlySupportedL1 tag' E μ)) :
    completionEquivL1 tag E μ 𝕜 ((retagLIE tag tag' E μ 𝕜).completion.symm y) =
      completionEquivL1 tag' E μ 𝕜 y := by
  simpa only [LinearIsometryEquiv.completion_symm, LinearIsometryEquiv.coe_completion] using
    completionEquivL1_map_retagLIE_symm tag' y

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag E μ)` and
applying `Completion.map (retagLIE tag tag' E μ 𝕜)` gives the corresponding element in
`Completion (CompactlySupportedL1 tag' E μ)`. -/
@[simp]
theorem map_retagLIE_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    Completion.map (retagLIE tag tag' E μ 𝕜) ((completionEquivL1 tag E μ 𝕜).symm f) =
      (completionEquivL1 tag' E μ 𝕜).symm f := by
  apply (completionEquivL1 tag' E μ 𝕜).injective
  simp only [completionEquivL1_map_retagLIE, LinearIsometryEquiv.apply_symm_apply]

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag E μ)` and
applying `(retagLIE tag tag' E μ 𝕜).completion` gives the corresponding element in
`Completion (CompactlySupportedL1 tag' E μ)`. -/
theorem retagLIE_completion_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    (retagLIE tag tag' E μ 𝕜).completion ((completionEquivL1 tag E μ 𝕜).symm f) =
      (completionEquivL1 tag' E μ 𝕜).symm f := by
  simpa only [LinearIsometryEquiv.coe_completion] using map_retagLIE_completionEquivL1_symm tag' f

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag' E μ)` and
applying `Completion.map (retagLIE tag tag' E μ 𝕜).symm` gives the corresponding element in
`Completion (CompactlySupportedL1 tag E μ)`. -/
@[simp]
theorem map_retagLIE_symm_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    Completion.map (retagLIE tag tag' E μ 𝕜).symm ((completionEquivL1 tag' E μ 𝕜).symm f) =
      (completionEquivL1 tag E μ 𝕜).symm f := by
  apply (completionEquivL1 tag E μ 𝕜).injective
  simp only [completionEquivL1_map_retagLIE_symm, LinearIsometryEquiv.apply_symm_apply]

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag' E μ)` and
applying `(retagLIE tag tag' E μ 𝕜).completion.symm` gives the corresponding element in
`Completion (CompactlySupportedL1 tag E μ)`. -/
theorem retagLIE_completion_symm_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    (retagLIE tag tag' E μ 𝕜).completion.symm ((completionEquivL1 tag' E μ 𝕜).symm f) =
      (completionEquivL1 tag E μ 𝕜).symm f := by
  simpa only [LinearIsometryEquiv.completion_symm, LinearIsometryEquiv.coe_completion] using
    map_retagLIE_symm_completionEquivL1_symm tag' f

end Retag

end Complete

end CompletionEquiv

end TauCeti.CompactlySupportedL1
