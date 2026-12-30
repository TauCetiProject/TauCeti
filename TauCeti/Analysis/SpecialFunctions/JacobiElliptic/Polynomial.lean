/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Polynomials in the Jacobi elliptic sine

The range of `sn` is connected and its derivative at zero is one, so its values determine
a real polynomial for every modulus.
-/

public section

open Set TauCeti.Real

namespace Polynomial

/-- A real polynomial that vanishes at every value of `sn` is zero. -/
theorem eq_zero_of_eval_jacobiSn {k : ℝ} {A : ℝ[X]}
    (hA : ∀ x, A.eval (jacobiSn k x) = 0) : A = 0 := by
  refine eq_zero_of_infinite_isRoot A (Set.Infinite.mono (range_subset_iff.mpr hA) ?_)
  apply (isPreconnected_range (continuous_jacobiSn k)).infinite_of_nontrivial
  by_contra h
  have heq : jacobiSn k = fun _ ↦ jacobiSn k 0 :=
    _root_.funext fun x ↦ (not_nontrivial_iff.mp h) (mem_range_self x) (mem_range_self 0)
  have hd := (hasDerivAt_jacobiSn_zero k).deriv
  rw [heq, deriv_const] at hd
  exact zero_ne_one hd

end Polynomial
