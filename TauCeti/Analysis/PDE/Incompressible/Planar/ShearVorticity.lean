/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Calculus.Deriv.InjOn

/-!
# Vorticity of a nonvanishing planar shear

In the steady convention a stream function depending only on height gives velocity
`(U(y), 0)` with `U = ψ′`. Its scalar vorticity is therefore `-U′`. For a shear without
stagnation, the stream value determines the height, so the vorticity is a Borel function
of the stream value.
-/

public section

open Set

/-- A differentiable shear without interior stagnation has a strictly monotone stream
function and a Borel vorticity law `γ`. On the interior stream range this law is
`-U′` evaluated at the unique corresponding height. No wall velocity is prescribed. -/
theorem Convex.exists_shearVorticity_of_ne_zero {I : Set ℝ} {ψ U : ℝ → ℝ}
    (hI : Convex ℝ I) (hc : ContinuousOn ψ I)
    (hd : ∀ y ∈ interior I, HasDerivAt ψ (U y) y) (hne : ∀ y ∈ interior I, U y ≠ 0)
    (hU : ∀ y ∈ interior I, DifferentiableAt ℝ U y) :
    (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
      ∃ γ : ℝ → ℝ, Measurable γ ∧ ∀ y ∈ interior I, HasDerivAt U (-γ (ψ y)) y := by
  have hm := hI.strictMonoOn_or_strictAntiOn_of_hasDerivWithinAt_ne_zero hc
    (fun y hy ↦ (hd y hy).hasDerivWithinAt) hne
  have hi : InjOn ψ I := hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
  let := hI.ordConnected.measurableSet.standardBorel
  have he : MeasurableEmbedding (I.domRestrict ψ) :=
    hc.domRestrict.measurable.measurableEmbedding (injOn_iff_injective.mp hi)
  obtain ⟨γ, hγ, hcomp⟩ := he.exists_measurable_extend
    ((measurable_deriv U).comp measurable_subtypeVal).neg (fun _ ↦ ⟨(0 : ℝ)⟩)
  refine ⟨hm, γ, hγ, fun y hy ↦ ?_⟩
  have hval : γ (ψ y) = -deriv U y := congrFun hcomp ⟨y, interior_subset hy⟩
  rw [hval, neg_neg]
  exact (hU y hy).hasDerivAt
