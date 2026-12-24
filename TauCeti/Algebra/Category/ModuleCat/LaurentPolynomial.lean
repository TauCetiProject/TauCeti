/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Restriction of scalars from Laurent polynomials to polynomials

Let `R` be a ring. The Laurent polynomial ring `R[T;T⁻¹]` is obtained from `R[X]` by inverting the
central element `X`. Hence every `R[X]`-linear map between `R[T;T⁻¹]`-modules is `R[T;T⁻¹]`-linear,
that is, restriction of scalars along the inclusion `Polynomial.toLaurent : R[X] → R[T;T⁻¹]` is full
(`ModuleCat.full_restrictScalars_toLaurent`), a case of
`RingHom.full_restrictScalars_of_forall_exists_isUnit`.
-/

public section

open CategoryTheory Polynomial LaurentPolynomial

universe v u

/-- **Restriction of scalars from Laurent polynomials to polynomials is full**: every `R[X]`-linear
map between `R[T;T⁻¹]`-modules is `R[T;T⁻¹]`-linear. -/
instance ModuleCat.full_restrictScalars_toLaurent (R : Type u) [Ring R] :
    (ModuleCat.restrictScalars.{v} (toLaurent : R[X] →+* R[T;T⁻¹])).Full :=
  RingHom.full_restrictScalars_of_forall_exists_isUnit _ fun p ↦ by
    obtain ⟨n, q, hq⟩ := p.exists_T_pow
    exact ⟨X ^ n, by simpa using isUnit_T n, q, by simpa [(commute_T n p).eq] using hq⟩
