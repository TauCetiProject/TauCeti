/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.RestrictScalars

/-!
# Checks for Habiro-completeness under restriction of scalars

The polynomial ring `ℤ[q]` is not Habiro-complete, because `q` is not a unit in it. The
`𝔽₂[q]`-module `𝔽₂[q]/(q - 1)`, on which `q` acts as `1`, is Habiro-complete over `𝔽₂[q]` and over
`ℤ[q]`. For Laurent polynomials and for a change of coefficients, the Habiro completion commutes
with restriction of scalars.
-/

universe w w' u

open Polynomial CategoryTheory DerivedCategory

namespace TauCeti.Examples

-- `ℤ[q]` is not Habiro-complete: `q` would act surjectively, and `1` is not a multiple of `q`.
example : ¬IsHabiroComplete ℤ ℤ[X] := fun h ↦ by
  obtain ⟨p, hp⟩ := h.bijective_X_smul.2 1
  exact not_isUnit_X (.of_mul_eq_one p hp)

-- `𝔽₂[q]/(q - 1)` is Habiro-complete over `𝔽₂[q]`, hence its restriction to `ℤ[q]` is too.
example [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[X])]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod 2)[X])] :
    habiroComplete ℤ
      ((ModuleCat.restrictScalars (mapRingHom (Int.castRingHom (ZMod 2)))).mapDerivedCategory.obj
        ((singleFunctor (ModuleCat (ZMod 2)[X]) 0).obj
          (.of (ZMod 2)[X] ((ZMod 2)[X] ⧸ Ideal.span {(X - 1 : (ZMod 2)[X])})))) := by
  rw [habiroComplete_restrictScalars_mapRingHom_iff, habiroComplete_singleFunctor_iff]
  refine .of_smul_eq_zero one_pos fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with
  | H p =>
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

section Completion

variable {R R' : Type u} [CommRing R] [CommRing R'] [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]

open LaurentPolynomial in
-- The Habiro completion over `R[q]` of an object of `D(R[q,q⁻¹])` is its completion over
-- `R[q,q⁻¹]`.
noncomputable example [HasDerivedCategory.{w'} (ModuleCat.{u} R[T;T⁻¹])] :
    (ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory ⋙
        derivedCompletionAt (xPowSubOneSubmonoid R) ≅
      derivedCompletionAt (Submonoid.closure (Set.range fun n : ℕ ↦ (T (n + 1) - 1 : R[T;T⁻¹]))) ⋙
        (ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory :=
  restrictScalarsCompDerivedCompletionAtIso _ (map_toLaurent_xPowSubOneSubmonoid R)

-- The Habiro completion commutes with restriction of coefficients along `R → R'`.
noncomputable example [HasDerivedCategory.{w'} (ModuleCat.{u} R'[X])] (φ : R →+* R') :
    (ModuleCat.restrictScalars (mapRingHom φ)).mapDerivedCategory ⋙
        derivedCompletionAt (xPowSubOneSubmonoid R) ≅
      derivedCompletionAt (xPowSubOneSubmonoid R') ⋙
        (ModuleCat.restrictScalars (mapRingHom φ)).mapDerivedCategory :=
  restrictScalarsCompDerivedCompletionAtIso _ (map_mapRingHom_xPowSubOneSubmonoid φ)

end Completion

end TauCeti.Examples
