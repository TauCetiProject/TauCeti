/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic

/-!
# Second derivatives of composed squares

For `q : 𝕜 → E` of class `C²` at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 • deriv q 0` (`ContDiffAt.iteratedDeriv_two_comp_sq_zero`). This is the second-order chain rule
applied to the squaring map.
-/

public section

open Filter
open scoped Topology
open TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For `q : 𝕜 → E` of class `C²` at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 • deriv q 0`. -/
theorem ContDiffAt.iteratedDeriv_two_comp_sq_zero {q : 𝕜 → E} (hq : ContDiffAt 𝕜 2 q 0) :
    iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 = (2 : 𝕜) • deriv q 0 := by
  have hsq : ContDiffAt 𝕜 2 (fun w : 𝕜 => w ^ 2) 0 := by fun_prop
  have hq' : ContDiffAt 𝕜 2 q ((fun w : 𝕜 => w ^ 2) 0) := by simpa using hq
  have hcomp := iteratedDeriv_scomp_two (f := fun w : 𝕜 => w ^ 2) (g := q) (x := 0) hq' hsq
  have hderiv_sq : deriv (fun w : 𝕜 => w ^ 2) 0 = 0 := by simp
  have hsecond_sq : iteratedDeriv 2 (fun w : 𝕜 => w ^ 2) 0 = (2 : 𝕜) := by
    have hd : deriv (fun w : 𝕜 => w ^ 2) = fun w : 𝕜 => 2 * w := by
      funext w
      simp
    rw [iteratedDeriv_two, hd]
    simp
  simpa only [Function.comp_def, hderiv_sq, hsecond_sq, zero_pow two_ne_zero, zero_smul,
    zero_add] using hcomp

end
