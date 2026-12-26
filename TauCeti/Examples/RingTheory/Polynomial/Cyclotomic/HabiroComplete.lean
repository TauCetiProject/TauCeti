/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete

/-!
# Checks for Habiro-complete modules and the Habiro completion

The module `ℤ[q]/(q - 1)`, on which every `q ^ m - 1` acts by zero, is Habiro-complete when placed
in degree zero of `D(ℤ[q])`, so the unit of its Habiro completion is an isomorphism. The field of
rational functions `ℚ(q)` is not a Habiro-complete module: it is nonzero, and every cyclotomic
polynomial acts invertibly on it, so it would vanish by Nakayama's lemma for Habiro-complete
modules. For the same reason it has no nonzero map to a Habiro-complete object, and its Habiro
completion vanishes.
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

open CategoryTheory Limits DerivedCategory

section Integers

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[X])]

-- `ℤ[q]/(q - 1)`, placed in degree zero, is Habiro-complete in `D(ℤ[q])`, since `q - 1` kills it.
-- Hence the unit of its Habiro completion is an isomorphism.
example : habiroComplete ℤ ((singleFunctor (ModuleCat ℤ[X]) 0).obj
      (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}))) ∧
    IsIso ((derivedCompletionAtUnit (xPowSubOneSubmonoid ℤ)).app
      ((singleFunctor (ModuleCat ℤ[X]) 0).obj
        (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])})))) := by
  set M := (singleFunctor (ModuleCat ℤ[X]) 0).obj (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}))
  have h (y : ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}) : (X ^ 1 - 1 : ℤ[X]) • y = 0 := by
    induction y using Submodule.Quotient.induction_on with
    | H p =>
      rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hM : habiroComplete ℤ M := habiroComplete_singleFunctor_iff.2 (.of_smul_eq_zero one_pos h)
  refine ⟨hM, (isIso_derivedCompletionAtUnit_app_iff _ M).2 ?_⟩
  rwa [← habiroComplete_eq_derivedCompleteAt]

end Integers

section Rationals

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℚ[X])]

-- The Habiro completion of `ℚ(q)`, placed in degree zero, vanishes: every `q ^ m - 1` acts
-- invertibly on `ℚ(q)`, so it has no nonzero map to a Habiro-complete object.
example : IsZero ((derivedCompletionAt (xPowSubOneSubmonoid ℚ)).obj
    ((singleFunctor (ModuleCat ℚ[X]) 0).obj (.of ℚ[X] (RatFunc ℚ)))) := by
  have hS : xPowSubOneSubmonoid ℚ ≤ nonZeroDivisors ℚ[X] :=
    (xPowSubOneSubmonoid_le_iff ℚ).2 fun n ↦ mem_nonZeroDivisors_of_ne_zero
      (by simpa using X_pow_sub_C_ne_zero n.succ_pos (1 : ℚ))
  refine (ObjectProperty.isZero_ι_obj_leftAdjoint_obj_iff (reflectorAdjunction _)).2 fun N φ hN ↦
    hN.singleFunctor_hom_eq_zero_of_bijective_smul (Y := .of ℚ[X] (RatFunc ℚ)) (fun s hs ↦ ?_) 0 φ
  have hs' : algebraMap ℚ[X] (RatFunc ℚ) s ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 (nonZeroDivisors.ne_zero (hS hs))
  simpa only [Algebra.smul_def] using mulLeft_bijective₀ _ hs'

end Rationals

end DerivedCategory

end TauCeti.Examples
