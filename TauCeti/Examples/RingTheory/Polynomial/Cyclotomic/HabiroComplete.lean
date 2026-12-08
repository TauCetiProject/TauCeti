/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete

/-!
# Checks for Habiro-complete modules

The module `ℤ[q]/(q - 1)`, on which every `q ^ m - 1` acts by zero, is Habiro-complete when placed
in degree zero of `D(ℤ[q])`. The field of rational functions `ℚ(q)` is not a Habiro-complete
module: it is nonzero, and every cyclotomic polynomial acts invertibly on it, so it would vanish by
Nakayama's lemma for Habiro-complete modules.
-/

universe w

open Polynomial

namespace TauCeti.Examples

-- `ℚ(q)` is not Habiro-complete, although every cyclotomic polynomial acts invertibly on it.
example : ¬IsHabiroComplete ℚ (RatFunc ℚ) := by
  intro h
  refine not_subsingleton (RatFunc ℚ) (h.subsingleton_of_surjective_cyclotomic_smul fun d _ y ↦ ?_)
  have hd : algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic d ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 (cyclotomic_ne_zero d ℚ)
  refine ⟨(algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic d ℚ))⁻¹ * y, ?_⟩
  beta_reduce
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

section DerivedCategory

open DerivedCategory

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[X])]

-- `ℤ[q]/(q - 1)`, placed in degree zero, is Habiro-complete in `D(ℤ[q])`, since `q - 1` kills it.
example : habiroComplete ℤ ((singleFunctor (ModuleCat ℤ[X]) 0).obj
    (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}))) := by
  have h (y : ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}) : (X ^ 1 - 1 : ℤ[X]) • y = 0 := by
    induction y using Submodule.Quotient.induction_on with
    | H p =>
      rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  exact habiroComplete_singleFunctor_iff.2 (.of_smul_eq_zero one_pos h)

end DerivedCategory

end TauCeti.Examples
