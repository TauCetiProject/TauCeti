/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Logic.Pairwise

/-!
# Pairwise commuting termwise products

If two families `a` and `b` in a semigroup each commute pairwise, and `a i` commutes with `b j`
whenever `i ≠ j`, then the termwise products `a i * b i` commute pairwise. No commutation of `a i`
with `b i` is needed.

## Main results

* `Pairwise.pairwise_commute_mul`: the termwise products of two pairwise commuting families whose
  terms with different indices commute also commute pairwise.
-/

public section

open Function

/-- If the `a i` commute pairwise, the `b i` commute pairwise, and `a i` commutes with `b j`
whenever `i ≠ j`, then the products `a i * b i` commute pairwise. -/
theorem Pairwise.pairwise_commute_mul {ι N : Type*} [Semigroup N] {a b : ι → N}
    (ha : Pairwise (Commute on a)) (hb : Pairwise (Commute on b))
    (hab : Pairwise fun i j ↦ Commute (a i) (b j)) :
    Pairwise (Commute on fun i ↦ a i * b i) := fun _ _ h ↦
  ((ha h).mul_left (hab h.symm).symm).mul_right ((hab h).mul_left (hb h))
