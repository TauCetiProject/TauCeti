/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Logic.Function.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Iterates of a scalar-twisted semilinear map

Let `F` be a `σ`-semilinear endomorphism of a module over a commutative ring `A`. The `n`-th
iterate of the scaled map `c • F` equals the `n`-th iterate of `F` scaled by the product of the
first `n` iterates of `c` under `σ`.

## Main results

* `LinearMap.iterate_smul_apply_eq_prod_smul`: the formula for the iterates of `c • F`.

## References

* Kiran S. Kedlaya, *Slope filtrations revisited*, Documenta Mathematicae 10 (2005),
  Definition 3.2.1.
-/

public section

/-- Iterating `c • F` multiplies the `n`-th iterate of `F` by the product of the first `n`
iterates of `c` under `σ`. -/
theorem LinearMap.iterate_smul_apply_eq_prod_smul {A M : Type*} [CommSemiring A]
    [AddCommMonoid M] [Module A M] {σ : A →+* A} (F : M →ₛₗ[σ] M) (c : A) (n : ℕ)
    (v : M) :
    (⇑(c • F))^[n] v = (∏ j ∈ Finset.range n, (⇑σ)^[j] c) • (⇑F)^[n] v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, LinearMap.smul_apply, ih,
      TauCeti.iterate_map_smulₛₗ (σ := ⇑σ) F n c (F v), Function.iterate_succ_apply,
      smul_smul, Finset.prod_range_succ]
