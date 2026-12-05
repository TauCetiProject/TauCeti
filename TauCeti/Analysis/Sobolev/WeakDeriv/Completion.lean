/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Topology.Algebra.LinearMapCompletion

/-!
# Weak Fréchet derivatives tested in the completion

The Bochner integral used in the weak derivative identity takes values in a complete space.
For a function into a real normed space `F`, we can test the identity after embedding the
function and a candidate derivative into the completion of `F`. The function and candidate
derivative still take values in `F`.

This recovers the ordinary weak Fréchet derivative for complete `F`. Continuous linear maps
preserve the tested identity for arbitrary normed targets, by extending their composition
with the target's completion embedding to the completion of the source.
-/

public section

open MeasureTheory TopologicalSpace
open UniformSpace UniformSpace.Completion

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F}

/-- An `F`-valued derivative field is a weak Fréchet derivative tested in the completion if
its embedding is a weak Fréchet derivative of the embedded function. -/
def HasWeakFDerivInCompletionOn (μ : Measure E) (Ω : Opens E) (u : E → F)
    (D : E → E →L[ℝ] F) : Prop :=
  HasWeakFDerivOn μ Ω (toComplL (S := ℝ) ∘ u) (fun x ↦ toComplL.comp (D x))

/-- The completion-tested weak derivative is the ordinary weak derivative of the embedded
function with the embedded derivative field. -/
theorem hasWeakFDerivInCompletionOn_iff :
    HasWeakFDerivInCompletionOn μ Ω u D ↔
      HasWeakFDerivOn μ Ω (toComplL (S := ℝ) ∘ u) (fun x ↦ toComplL.comp (D x)) :=
  Iff.rfl

/-- An ordinary weak derivative gives a weak derivative tested in the completion. -/
theorem HasWeakFDerivOn.hasWeakFDerivInCompletionOn [OpensMeasurableSpace E]
    (h : HasWeakFDerivOn μ Ω u D) :
    HasWeakFDerivInCompletionOn μ Ω u D :=
  h.clm_comp toComplL

/-- A completion-tested weak derivative postcomposes to an ordinary weak derivative in any
complete target. -/
theorem HasWeakFDerivInCompletionOn.hasWeakFDerivOn_clm_comp [OpensMeasurableSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (h : HasWeakFDerivInCompletionOn μ Ω u D) (A : F →L[ℝ] G) :
    HasWeakFDerivOn μ Ω (A ∘ u) (fun x ↦ A.comp (D x)) := by
  have hA := (ContinuousLinearMap.comp_toComplL_eq_iff A A.fromCompletion).2 rfl
  have hD (x : E) : A.fromCompletion.comp (toComplL.comp (D x)) = A.comp (D x) := by
    rw [← ContinuousLinearMap.comp_assoc, hA]
  simpa only [Function.comp_def, coe_toComplL, A.fromCompletion_apply_coe, hD] using
    (hasWeakFDerivInCompletionOn_iff.1 h).clm_comp A.fromCompletion

/-- A completion-tested weak derivative commutes with continuous linear maps of normed spaces,
including maps into an incomplete target. -/
theorem HasWeakFDerivInCompletionOn.clm_comp [OpensMeasurableSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : HasWeakFDerivInCompletionOn μ Ω u D) (A : F →L[ℝ] G) :
    HasWeakFDerivInCompletionOn μ Ω (A ∘ u) (fun x ↦ A.comp (D x)) := by
  exact hasWeakFDerivInCompletionOn_iff.2 (by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_assoc] using
      h.hasWeakFDerivOn_clm_comp ((toComplL (S := ℝ)).comp A))

/-- For a complete target, completion testing recovers the ordinary weak derivative. -/
@[simp]
theorem hasWeakFDerivInCompletionOn_iff_hasWeakFDerivOn [OpensMeasurableSpace E]
    [CompleteSpace F] :
    HasWeakFDerivInCompletionOn μ Ω u D ↔ HasWeakFDerivOn μ Ω u D := by
  refine ⟨fun h ↦ ?_, HasWeakFDerivOn.hasWeakFDerivInCompletionOn⟩
  simpa only [ContinuousLinearMap.coe_id', Function.id_comp, ContinuousLinearMap.id_comp] using
    h.hasWeakFDerivOn_clm_comp (ContinuousLinearMap.id ℝ F)

/-- Adding maps adds their completion-tested derivatives. -/
theorem HasWeakFDerivInCompletionOn.add [OpensMeasurableSpace E]
    (h : HasWeakFDerivInCompletionOn μ Ω u D) {w : E → F} {D' : E → E →L[ℝ] F}
    (h' : HasWeakFDerivInCompletionOn μ Ω w D') :
    HasWeakFDerivInCompletionOn μ Ω (u + w) (D + D') := by
  apply hasWeakFDerivInCompletionOn_iff.2
  simpa only [Function.comp_def, Pi.add_def, map_add, ContinuousLinearMap.comp_add] using
    (hasWeakFDerivInCompletionOn_iff.1 h).add (hasWeakFDerivInCompletionOn_iff.1 h')

/-- Multiplication by a real constant commutes with completion-tested differentiation. -/
theorem HasWeakFDerivInCompletionOn.const_smul
    (h : HasWeakFDerivInCompletionOn μ Ω u D) (c : ℝ) :
    HasWeakFDerivInCompletionOn μ Ω (c • u) (c • D) := by
  apply hasWeakFDerivInCompletionOn_iff.2
  simpa only [Function.comp_def, Pi.smul_def, map_smul, ContinuousLinearMap.comp_smul] using
    (hasWeakFDerivInCompletionOn_iff.1 h).const_smul c

/-- Negating a function negates its completion-tested weak derivative. -/
theorem HasWeakFDerivInCompletionOn.neg (h : HasWeakFDerivInCompletionOn μ Ω u D) :
    HasWeakFDerivInCompletionOn μ Ω (-u) (-D) := by
  simpa only [neg_one_smul] using h.const_smul (-1)

/-- Subtracting functions subtracts their completion-tested weak derivatives. -/
theorem HasWeakFDerivInCompletionOn.sub [OpensMeasurableSpace E]
    (h : HasWeakFDerivInCompletionOn μ Ω u D) {w : E → F} {D' : E → E →L[ℝ] F}
    (h' : HasWeakFDerivInCompletionOn μ Ω w D') :
    HasWeakFDerivInCompletionOn μ Ω (u - w) (D - D') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The zero function into any real normed space has completion-tested weak derivative zero. -/
@[simp]
theorem hasWeakFDerivInCompletionOn_zero :
    HasWeakFDerivInCompletionOn μ Ω (0 : E → F) 0 := by
  simpa only [HasWeakFDerivInCompletionOn, Function.comp_def, Pi.zero_apply, map_zero,
    ContinuousLinearMap.comp_zero, ← Pi.zero_def] using
    (hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (F := Completion F))

/-- A completion-tested weak derivative restricts to smaller open sets. -/
theorem HasWeakFDerivInCompletionOn.mono (h : HasWeakFDerivInCompletionOn μ Ω u D)
    {Ω' : Opens E} (hΩ : Ω' ≤ Ω) : HasWeakFDerivInCompletionOn μ Ω' u D :=
  (hasWeakFDerivInCompletionOn_iff.1 h).mono hΩ

/-- Replacing the function by an almost-everywhere equal one preserves its completion-tested
weak derivative. -/
theorem HasWeakFDerivInCompletionOn.congr_ae (h : HasWeakFDerivInCompletionOn μ Ω u D)
    {w : E → F} (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakFDerivInCompletionOn μ Ω w D :=
  (hasWeakFDerivInCompletionOn_iff.1 h).congr_ae
    (hw.mono fun _ hx ↦ congrArg (toComplL (S := ℝ)) hx)

/-- Replacing the derivative field by an almost-everywhere equal one preserves completion-tested
weak differentiability. -/
theorem HasWeakFDerivInCompletionOn.congr_ae_deriv
    (h : HasWeakFDerivInCompletionOn μ Ω u D) {D' : E → E →L[ℝ] F}
    (hD : D =ᵐ[μ.restrict Ω] D') : HasWeakFDerivInCompletionOn μ Ω u D' :=
  (hasWeakFDerivInCompletionOn_iff.1 h).congr_ae_deriv
    (hD.mono fun _ hx ↦ congrArg (fun L ↦ (toComplL (S := ℝ)).comp L) hx)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Completion-tested weak derivative fields agree almost everywhere when they differentiate
the same function on an open set in finite dimension. -/
theorem HasWeakFDerivInCompletionOn.ae_eq (h : HasWeakFDerivInCompletionOn μ Ω u D)
    {D' : E → E →L[ℝ] F} (h' : HasWeakFDerivInCompletionOn μ Ω u D') :
    D =ᵐ[μ.restrict Ω] D' := by
  filter_upwards [(hasWeakFDerivInCompletionOn_iff.1 h).ae_eq
    (hasWeakFDerivInCompletionOn_iff.1 h')] with x hx
  ext v
  exact coe_injective F (DFunLike.congr_fun hx v)

variable [μ.IsAddHaarMeasure]

/-- For additive Haar measure a constant function has completion-tested weak derivative zero,
for any real normed target. -/
theorem hasWeakFDerivInCompletionOn_const (c : F) :
    HasWeakFDerivInCompletionOn μ Ω (fun _ ↦ c) 0 := by
  refine hasWeakFDerivInCompletionOn_iff.2 (hasWeakFDerivOn_iff.2 fun v ↦ ?_)
  simpa only [Function.comp_def, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_apply] using
    (hasWeakLineDerivOn_const (μ := μ) (Ω := Ω) (v := v) ((toComplL (S := ℝ)) c))

/-- For additive Haar measure a continuous linear map has itself as the constant
completion-tested weak derivative field. -/
theorem hasWeakFDerivInCompletionOn_continuousLinearMap (A : E →L[ℝ] F) :
    HasWeakFDerivInCompletionOn μ Ω (A : E → F) (fun _ ↦ A) :=
  hasWeakFDerivInCompletionOn_iff.2
    (hasWeakFDerivOn_of_eqOn_continuousLinearMap (A := (toComplL (S := ℝ)).comp A)
      (fun _ _ ↦ rfl))

end TauCeti
