/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# The square-zero ideal of a trivial square-zero extension

For a commutative semiring `R` and a central `R`-bimodule `M`, `TrivSqZeroExt.kerIdeal R M` is
the ideal `0 ⊕ M` of elements with zero scalar component. This file identifies it linearly with
`M` (`TrivSqZeroExt.kerIdealLinearEquiv`) and deduces that it is finitely generated whenever `M` is
finite (`TrivSqZeroExt.fg_kerIdeal`).

## Main results

* `TrivSqZeroExt.kerIdealLinearEquiv`: `M ≃ₗ[R] TrivSqZeroExt.kerIdeal R M`.
* `TrivSqZeroExt.coe_kerIdealLinearEquiv`:
  `(kerIdealLinearEquiv R M m : TrivSqZeroExt R M) = inr m`.
* `TrivSqZeroExt.kerIdealLinearEquiv_symm_apply`:
  `(kerIdealLinearEquiv R M).symm z = z.val.snd`.
* `TrivSqZeroExt.fg_kerIdeal`: `TrivSqZeroExt.kerIdeal R M` is finitely generated when `M` is
  finite.
-/

public section

namespace TrivSqZeroExt

section KerIdeal

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- The square-zero ideal `TrivSqZeroExt.kerIdeal R M` is `R`-linearly equivalent to `M`. -/
def kerIdealLinearEquiv : M ≃ₗ[R] kerIdeal R M :=
  LinearEquiv.ofLinearMap
    ((inrHom R M).codRestrict ((kerIdeal R M).restrictScalars R) fun _ ↦
      (mem_kerIdeal_iff_inr R M _).mpr rfl)
    ((sndHom R M).comp ((kerIdeal R M).restrictScalars R).subtype)
    (LinearMap.ext fun z ↦ Subtype.ext ((mem_kerIdeal_iff_inr R M z.val).mp z.property).symm)
    (LinearMap.ext fun _ ↦ rfl)

variable {R M}

/-- `kerIdealLinearEquiv` sends `m` to `inr m`. -/
@[simp]
theorem coe_kerIdealLinearEquiv (m : M) :
    (kerIdealLinearEquiv R M m : TrivSqZeroExt R M) = inr m :=
  (rfl)

/-- The inverse of `kerIdealLinearEquiv` extracts the second component `snd`. -/
@[simp]
theorem kerIdealLinearEquiv_symm_apply (z : kerIdeal R M) :
    (kerIdealLinearEquiv R M).symm z = z.val.snd :=
  (rfl)

/-- When `M` is a finite `R`-module, the square-zero ideal `TrivSqZeroExt.kerIdeal R M` is finitely
generated. -/
theorem fg_kerIdeal [Module.Finite R M] : (kerIdeal R M).FG :=
  (Module.Finite.iff_fg.mp (Module.Finite.equiv (kerIdealLinearEquiv R M))).of_restrictScalars R

end KerIdeal

end TrivSqZeroExt
