/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Acoustical

/-!
# Regularity of acoustical forms

`ContDiffOn.acousticalForm` transfers the joint regularity of a speed and velocity field
to the associated continuous bilinear forms. The spatial form is fixed, and no positivity
assumption on the speed is needed.
-/

public section

open LinearMap.BilinForm
open scoped ContDiff

/-- The acoustical form of a `Cⁿ` speed and velocity field over a fixed spatial form is
a `Cⁿ` field of continuous bilinear forms. This regularity also holds at zero speed. -/
theorem ContDiffOn.acousticalForm {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞ω}
    {κ : X → ℝ × E} {D : Set X} (hκ : ContDiffOn ℝ n κ D) (h : LinearMap.BilinForm ℝ E) :
    ContDiffOn ℝ n (fun p ↦ (h.acousticalForm (κ p).1 (κ p).2).toContinuousBilinearMap) D := by
  refine contDiffOn_clm_apply.mpr fun u ↦ contDiffOn_clm_apply.mpr fun v ↦ ?_
  simp only [LinearMap.toContinuousBilinearMap_apply, acousticalForm_apply]
  have hspace (w : ℝ × E) : ContDiffOn ℝ n (fun p ↦ w.2 - w.1 • (κ p).2) D :=
    contDiffOn_const.sub (hκ.snd.const_smul _)
  have hh := ((contDiffOn_const (c := h.toContinuousBilinearMap)).clm_apply
    (hspace u)).clm_apply (hspace v)
  simp only [LinearMap.toContinuousBilinearMap_apply] at hh
  exact ((hκ.fst.pow 2).mul contDiffOn_const).neg.add hh
