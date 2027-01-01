/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lipschitz functions with Hölder derivative

Let `f` be a locally Lipschitz function on an open subset `U` of a finite-dimensional real normed
space, with values in another one. By Rademacher's theorem `f` is differentiable at almost every
point of `U`, but its derivative there is a priori only locally bounded and measurable. If the
derivative is Hölder continuous on the set where it exists, with a positive exponent, then `f` is
continuously differentiable on `U` and its derivative is Hölder on all of `U`
(`TauCeti.contDiffOn_one_and_holderOnWith_fderiv`). Indeed, the set of points of differentiability
is dense in `U`, so the derivative extends to a Hölder function on `U`; this extension is a weak
derivative of `f`, since `f` is locally Lipschitz, and a continuous weak derivative is the classical
one.

This is the last step of regularity proofs through difference quotients, in which Hölder bounds are
first obtained for the derivative where it exists
(`TauCeti.holderOnWith_fderiv_of_norm_diffQuot_sub_le`).
-/

public section

open MeasureTheory Set

open scoped NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A Lipschitz function whose derivative is Hölder where it exists is `C^{1,α}`.** Let `f` be
locally Lipschitz on an open set `U` of a finite-dimensional real normed space, and let its
derivative be `α`-Hölder, with `α > 0`, on the set of points of `U` where `f` is differentiable.
Then `f` is continuously differentiable on `U`, and its derivative is `α`-Hölder there with the same
constant `H`. -/
theorem contDiffOn_one_and_holderOnWith_fderiv {f : E → F} {U : Set E} {H α : ℝ≥0}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hα : 0 < α)
    (hH : HolderOnWith H α (fderiv ℝ f) {z | z ∈ U ∧ DifferentiableAt ℝ f z}) :
    ContDiffOn ℝ 1 f U ∧ HolderOnWith H α (fderiv ℝ f) U := by
  borelize E
  obtain ⟨A, hAS, hA⟩ := hH.exists_eqOn_holderOnWith_closure hα
  -- Almost every point of `U` is a point of differentiability, for the Haar measure.
  have hd : ∀ᵐ z ∂(Measure.addHaar : Measure E), z ∈ U →
      z ∈ {z | z ∈ U ∧ DifferentiableAt ℝ f z} :=
    (hf.ae_differentiableAt_of_mem hU).mono fun z hz hzU ↦ ⟨hzU, hz hzU⟩
  have hcl : U ⊆ closure {z | z ∈ U ∧ DifferentiableAt ℝ f z} := hU.subset_closure_of_ae_le hd
  have hAc : ContinuousOn A U := (hA.mono hcl).continuousOn hα
  have hw : HasWeakFDerivOn (Measure.addHaar : Measure E) ⟨U, hU⟩ f A :=
    hf.hasWeakFDerivOn
      (hd.mono fun z hz hzU ↦ (hAS (hz hzU)).symm ▸ (hz hzU).2.hasFDerivAt)
  have hfA : EqOn (fderiv ℝ f) A U := fun z hz ↦
    hw.fderiv_eq_of_continuousOn hf.continuousOn hAc hz
  refine ⟨by simpa using hw.contDiffOn_succ (n := 0) hf.continuousOn (contDiffOn_zero.2 hAc),
    fun z hz w hw ↦ ?_⟩
  rw [hfA hz, hfA hw]
  exact hA _ (hcl hz) _ (hcl hw)

end TauCeti
