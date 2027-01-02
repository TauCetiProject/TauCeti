/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import TauCeti.Geometry.Symplectic.Cotangent.ContinuousMap
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Hamiltonian generators for affine variations of fields

An affine infinitesimal variation of a configuration is specified by an endomorphism
and a translation at each point. Its cotangent lift preserves the continuous phase
space. Pairing the momentum with this variation gives a smooth functional with a
Fréchet derivative represented by the lifted field.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti.CotangentField

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : C(X, E →L[ℝ] E)) (c : C(X, E))

/-- The cotangent lift of the affine variation `q ↦ A q + c` sends
`(q, p)` to `(A q + c, -p ∘ A)` pointwise. -/
def lift (z : Phase X E) : Phase X E :=
  ⟨fun x ↦ (A x (z x).1 + c x, -((z x).2.comp (A x))),
    ((A.continuous.clm_apply z.continuous.fst).add c.continuous).prodMk
      (z.continuous.snd.clm_comp A.continuous).neg⟩

@[simp] theorem lift_apply (z : Phase X E) (x : X) :
    lift A c z x = (A x (z x).1 + c x, -((z x).2.comp (A x))) :=
  (rfl)

private def momentum : Phase X E →L[ℝ] C(X, StrongDual ℝ E) :=
  (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).compLeftContinuous ℝ X

private theorem momentum_apply (z : Phase X E) (x : X) : momentum z x = (z x).2 := by
  simp [momentum]

variable [CompactSpace X]

private def position : Phase X E →L[ℝ] C(X, E) :=
  (ContinuousMap.applyContinuousLinearMap A).comp
    ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).compLeftContinuous ℝ X)

private theorem position_apply (z : Phase X E) (x : X) :
    position A z x = A x (z x).1 := by
  simp [position]

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral of the momentum against the affine variation of the configuration. -/
def generator (z : Phase X E) : ℝ :=
  (NormedSpace.inclusionInDoubleDual ℝ E).integralPairing μ (position A z + c) (momentum z)

theorem generator_eq_integral (z : Phase X E) :
    generator A c μ z = ∫ x, (z x).2 (A x (z x).1 + c x) ∂μ := by
  simp only [generator, integralPairing_apply, NormedSpace.dual_def, add_apply,
    position_apply, momentum_apply]

/-- The affine generator is smooth in the uniform topology on phase fields. -/
theorem contDiff_generator : ContDiff ℝ ∞ (generator A c μ) := by
  have hq : ContDiff ℝ ∞ (position A) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Phase X E) (F := C(X, E)) (position A)
  have hp : ContDiff ℝ ∞ (momentum (X := X) (E := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Phase X E) (F := C(X, StrongDual ℝ E)) momentum
  have h : ContDiff ℝ ∞ (fun z ↦ position A z + c) := hq.add contDiff_const
  exact (((NormedSpace.inclusionInDoubleDual ℝ E).integralPairing μ).contDiff.comp h).clm_apply hp

/-- The infinitesimal cotangent lift represents the derivative on all phase variations. -/
theorem hasFDerivAt_generator (z : Phase X E) :
    HasFDerivAt (generator A c μ)
      ((strongDualCotangentSymplecticFormL E).integralPairing μ (lift A c z)) z := by
  let P := momentum (X := X) (E := E)
  let B := (NormedSpace.inclusionInDoubleDual ℝ E).integralPairing μ
  have hq : HasFDerivAt (fun y ↦ position A y + c) (position A) z := by
    rw [hasFDerivAt_add_const_iff]
    exact (position A).hasFDerivAt
  have hp : HasFDerivAt P P z := P.hasFDerivAt
  refine (B.hasFDerivAt_of_bilinear (f := fun y ↦ position A y + c)
    (g := P) (f' := position A) (g' := P) (x := z) hq hp).congr_fderiv ?_
  ext v
  rw [add_apply, precompR_apply, compL_apply, comp_apply, precompL_apply]
  dsimp only [B]
  rw [integralPairing_apply, integralPairing_apply, integralPairing_apply,
    ← integral_add
      ((NormedSpace.inclusionInDoubleDual ℝ E).integrable_bilin_continuousMap_left _
        ((P v).integrable μ))
      ((NormedSpace.inclusionInDoubleDual ℝ E).integrable_bilin_continuousMap_left _
        ((P z).integrable μ))]
  simp only [strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply,
    lift_apply, neg_apply, comp_apply, sub_neg_eq_add, NormedSpace.dual_def, P,
    add_apply, position_apply, momentum_apply]

/-- The derivative on a test field is its symplectic pairing with the lifted field. -/
theorem fderiv_generator_apply [μ.IsOpenPosMeasure] (z v : Phase X E) :
    fderiv ℝ (generator A c μ) z v = fieldSymplecticForm μ (lift A c z) v := by
  simp only [(hasFDerivAt_generator A c μ z).fderiv, integralPairing_apply,
    strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply,
    fieldSymplecticForm_apply]

end TauCeti.CotangentField
