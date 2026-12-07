/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.RatFunc.Basic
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
-- Hence the unit of its Habiro completion is an isomorphism: the derived tower returns it.
example : habiroComplete ℤ ((singleFunctor (ModuleCat ℤ[X]) 0).obj
      (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}))) ∧
    IsIso ((reflectorAdjunction (habiroComplete ℤ).ι).unit.app
      ((singleFunctor (ModuleCat ℤ[X]) 0).obj
        (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])})))) := by
  set M := (singleFunctor (ModuleCat ℤ[X]) 0).obj (.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}))
  have h (y : ℤ[X] ⧸ Ideal.span {(X - 1 : ℤ[X])}) : (X ^ 1 - 1 : ℤ[X]) • y = 0 := by
    induction y using Submodule.Quotient.induction_on with
    | H p =>
      rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hM : habiroComplete ℤ M := habiroComplete_singleFunctor_iff.2 (.of_smul_eq_zero one_pos h)
  exact ⟨hM, Functor.essImage.unit_isIso ⟨⟨M, hM⟩, ⟨Iso.refl _⟩⟩⟩

end Integers

section Rationals

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℚ[X])]

-- The Habiro completion of `ℚ(q)`, placed in degree zero, vanishes: every `q ^ m - 1` acts
-- invertibly on `ℚ(q)`, so the unit of the completion is zero.
example : IsZero ((habiroComplete ℚ).ι.obj ((reflector (habiroComplete ℚ).ι).obj
    ((singleFunctor (ModuleCat ℚ[X]) 0).obj (.of ℚ[X] (RatFunc ℚ))))) := by
  have hS : xPowSubOneSubmonoid ℚ ≤ nonZeroDivisors ℚ[X] :=
    (xPowSubOneSubmonoid_le_iff ℚ).2 fun n ↦ mem_nonZeroDivisors_of_ne_zero
      (by simpa using X_pow_sub_C_ne_zero n.succ_pos (1 : ℚ))
  let M := (singleFunctor (ModuleCat ℚ[X]) 0).obj (.of ℚ[X] (RatFunc ℚ))
  have hL : localizationComplete (xPowSubOneSubmonoid ℚ)
      ((reflector (habiroComplete ℚ).ι).obj M).obj := by
    rw [← habiroComplete_eq_localizationComplete]
    exact ((reflector (habiroComplete ℚ).ι).obj M).property
  have hη : (reflectorAdjunction (habiroComplete ℚ).ι).unit.app M = 0 :=
    singleFunctor_hom_eq_zero_of_bijective_smul _ (Y := .of ℚ[X] (RatFunc ℚ)) (fun s hs ↦ by
      have hs' : algebraMap ℚ[X] (RatFunc ℚ) s ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 (nonZeroDivisors.ne_zero (hS hs))
      simpa only [Algebra.smul_def] using mulLeft_bijective₀ _ hs') 0 hL _
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← CategoryTheory.Functor.map_zero (habiroComplete ℚ).ι]
  congr 1
  apply ((reflectorAdjunction (habiroComplete ℚ).ι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zero, Limits.comp_zero]
  exact (Category.comp_id _).trans hη

end Rationals

end DerivedCategory

end TauCeti.Examples
