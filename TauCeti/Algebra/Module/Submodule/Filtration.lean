/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Group.Monoid

/-!
# Powers of an element that lowers a filtration

Each multiplication by `x` advances one step in the filtration.
The lemma `coeff_word_mem_filtration` uses this bound to control the degree
of products of exponential paths.
-/

public section

variable {S M : Type*} [Semiring S] [Semiring M] [Module S M]

/-- Powers of an operator that decreases a filtration decrease it by
the corresponding number of steps. -/
theorem Submodule.pow_mul_mem_filtration {F : ℕ → Submodule S M} {x : M}
    (hx : ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (i : ℕ) {k : ℕ} {y : M} (hy : y ∈ F k) :
    x ^ i * y ∈ F (k + i) := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, add_zero]
  | succ i hi =>
    rw [pow_succ', mul_assoc]
    exact hx _ _ hi
