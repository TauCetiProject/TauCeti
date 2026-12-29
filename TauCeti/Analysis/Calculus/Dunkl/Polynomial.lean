/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Dunkl.Basic
public import TauCeti.RingTheory.MvPolynomial.Dunkl.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Dunkl operators on polynomial functions

The type-A Dunkl operator has two forms in this library: `TauCeti.dunkl` acts on polynomials, by
exact divided differences, and `TauCeti.dunklFun` acts on functions, with a value prescribed on the
reflecting hyperplanes. This file proves that they agree on polynomial functions, at every point,
so that identities of the polynomial calculus become identities of functions.

## Main results

* `TauCeti.swapDividedDiff_eval`: the divided difference of a polynomial function is the
  polynomial divided difference, also on the reflecting hyperplane.
* `TauCeti.dunklFun_eval`: the two Dunkl operators agree on polynomial functions.
-/

public section

namespace TauCeti

open MvPolynomial

variable {ι 𝕜 : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜]

/-- The divided difference of a polynomial function is the value of the polynomial divided
difference, including on the reflecting hyperplane. -/
@[simp]
theorem swapDividedDiff_eval [Finite ι] {i j : ι} (h : i ≠ j) (p : MvPolynomial ι 𝕜) (x : ι → 𝕜) :
    swapDividedDiff i j (fun y ↦ eval y p) x = eval x (demazure 𝕜 h p) := by
  have := Fintype.ofFinite ι
  refine swapDividedDiff_eq_of_eventuallyEq h (p.hasFDerivAt_eval x).differentiableAt
    ((demazure 𝕜 h p).hasFDerivAt_eval x).continuousAt (.of_forall fun y ↦ ?_)
  have := congrArg (eval y) (X_sub_X_mul_demazure h p)
  simpa [eval_rename] using this.symm

/-- The Dunkl operator on functions agrees with the Dunkl operator on polynomials. -/
@[simp]
theorem dunklFun_eval [Fintype ι] (k : 𝕜) (i : ι) (p : MvPolynomial ι 𝕜) (x : ι → 𝕜) :
    dunklFun k i (fun y ↦ eval y p) x = eval x (dunkl k i p) := by
  rw [dunklFun_apply, dunkl_apply, (p.hasFDerivAt_eval x).fderiv]
  simp only [map_add, smul_eval, map_sum]
  congr 1
  · simp [Pi.single_apply]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · subst h
      simp
    · exact swapDividedDiff_eval h p x

end TauCeti
