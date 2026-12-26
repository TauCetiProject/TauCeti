/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Real coordinate slices of complex-domain functions

A real Fréchet derivative determines the derivatives of the horizontal and vertical slices, and
the horizontal real-parameter shift `t ↦ (t : ℂ) + z` has derivative `1`
(`TauCeti.hasDerivAt_ofReal_add`). A function on `ℂ` that vanishes on a real ray `(−∞, x]` has
complex derivative `0` at `x` (`Complex.deriv_ofReal_eq_zero_of_forall_le`).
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

namespace TauCeti

/-- The horizontal real-parameter shift `t ↦ (t : ℂ) + z` has derivative `1` at every `u : ℝ`. -/
theorem hasDerivAt_ofReal_add (u : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + z) 1 u := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const z

end TauCeti

namespace Complex

/-- If `f : ℂ → E` vanishes on the real ray `(−∞, x]`, then `deriv f x = 0`: where `f` is complex
differentiable at `x`, its derivative is the derivative of the restriction to the ray, and
otherwise `deriv f x = 0` by convention. -/
theorem deriv_ofReal_eq_zero_of_forall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {x : ℝ} (hf : ∀ t ≤ x, f t = 0) : deriv f x = 0 := by
  by_cases hd : DifferentiableAt ℂ f x
  · have h0 : HasDerivWithinAt (fun t : ℝ => f t) 0 (Set.Iic x) x :=
      (hasDerivWithinAt_const x _ 0).congr hf (hf x le_rfl)
    -- The restriction `f ∘ ofReal` has the real derivative `deriv f x`.
    have h1 : HasDerivAt (f ∘ ofReal) (deriv f x) x := by
      simpa using (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
        ofRealCLM.hasDerivAt
    exact (uniqueDiffWithinAt_Iic x).eq_deriv _ h1.hasDerivWithinAt h0
  · exact deriv_zero_of_not_differentiableAt hd

end Complex
