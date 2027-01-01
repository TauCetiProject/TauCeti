/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Real coordinate slices of complex-domain functions

A real Fréchet derivative determines the derivatives of the horizontal and vertical slices, for
which the line derivatives along `1` and `i` already suffice, and the horizontal real-parameter
shift `t ↦ (t : ℂ) + z` has derivative `1` (`TauCeti.hasDerivAt_ofReal_add`).
-/

public section

namespace HasFDerivAt

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousSMul ℝ F] {P : ℂ → F} {L : ℂ →L[ℝ] F} {z : ℂ}

/-- A real Fréchet derivative gives the derivative of the horizontal coordinate slice. -/
theorem hasDerivAt_re_slice (hP : HasFDerivAt P L z) :
    HasDerivAt (fun x : ℝ ↦ P ⟨x, z.im⟩) (L 1) z.re := by
  have h : HasDerivAt (fun x : ℝ ↦ (⟨x, z.im⟩ : ℂ)) 1 z.re := by
    simpa [Complex.mk_eq_add_mul_I] using
      (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const (z.im * Complex.I)
  simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.comp_toSpanSingleton, Function.comp_def]
    using HasFDerivAt.comp z.re hP h.hasFDerivAt

/-- A real Fréchet derivative gives the derivative of the vertical coordinate slice. -/
theorem hasDerivAt_im_slice (hP : HasFDerivAt P L z) :
    HasDerivAt (fun y : ℝ ↦ P ⟨z.re, y⟩) (L Complex.I) z.im := by
  have h : HasDerivAt (fun y : ℝ ↦ (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
    simpa [Complex.mk_eq_add_mul_I] using
      ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
  simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.comp_toSpanSingleton, Function.comp_def]
    using HasFDerivAt.comp z.im hP h.hasFDerivAt

end HasFDerivAt

namespace HasLineDerivAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℂ → F} {P' : F} {z : ℂ}

/-- The line derivative along the real axis is the derivative of the horizontal coordinate slice. -/
theorem hasDerivAt_re_slice (hP : HasLineDerivAt ℝ P P' z 1) :
    HasDerivAt (fun x : ℝ ↦ P ⟨x, z.im⟩) P' z.re := by
  have h : HasLineDerivAt ℝ P P' (z.im * Complex.I + z.re • (1 : ℂ)) 1 := by
    simpa [add_comm] using hP
  simpa [Complex.mk_eq_add_mul_I, add_comm] using h.hasDerivAt_add_smul

/-- The line derivative along the imaginary axis is the derivative of the vertical coordinate
slice. -/
theorem hasDerivAt_im_slice (hP : HasLineDerivAt ℝ P P' z Complex.I) :
    HasDerivAt (fun y : ℝ ↦ P ⟨z.re, y⟩) P' z.im := by
  have h : HasLineDerivAt ℝ P P' (z.re + z.im • Complex.I) Complex.I := by simpa using hP
  simpa [Complex.mk_eq_add_mul_I] using h.hasDerivAt_add_smul

end HasLineDerivAt

namespace TauCeti

/-- The horizontal real-parameter shift `t ↦ (t : ℂ) + z` has derivative `1` at every `u : ℝ`. -/
theorem hasDerivAt_ofReal_add (u : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + z) 1 u := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const z

end TauCeti
