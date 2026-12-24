/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Localization

/-!
# Restriction of scalars from Laurent polynomials to polynomials

Let `R` be a ring. The Laurent polynomial ring `R[T;T⁻¹]` is obtained from `R[X]` by inverting the
central element `X`. Hence every `R[X]`-linear map between `R[T;T⁻¹]`-modules is `R[T;T⁻¹]`-linear,
that is, restriction of scalars along the inclusion `Polynomial.toLaurent : R[X] → R[T;T⁻¹]` is full
(`ModuleCat.full_restrictScalars_toLaurent`). If `R` is commutative, then this inclusion is a
localization (`LaurentPolynomial.isLocalization`), so it is flat (`Polynomial.flat_toLaurent`).
-/

public section

open CategoryTheory Polynomial LaurentPolynomial

universe v u

/-- The inclusion of polynomials into Laurent polynomials is flat, being a localization. -/
theorem Polynomial.flat_toLaurent (R : Type u) [CommRing R] :
    (toLaurent : R[X] →+* R[T;T⁻¹]).Flat :=
  RingHom.flat_algebraMap_iff.2 (IsLocalization.flat R[T;T⁻¹] (.powers (X : R[X])))

/-- **Restriction of scalars from Laurent polynomials to polynomials is full**: every `R[X]`-linear
map between `R[T;T⁻¹]`-modules is `R[T;T⁻¹]`-linear. -/
instance ModuleCat.full_restrictScalars_toLaurent (R : Type u) [Ring R] :
    (ModuleCat.restrictScalars.{v} (toLaurent : R[X] →+* R[T;T⁻¹])).Full where
  map_surjective {M N} g := by
    -- `g` as an additive map between the modules `M` and `N` themselves.
    let φ : M →+ N := g.hom.toAddMonoidHom
    have hφ (q : R[X]) (m : M) : φ (toLaurent q • m) = toLaurent q • φ m := g.hom.map_smul q m
    refine ⟨ofHom { φ with map_smul' := fun p m ↦ ?_ }, rfl⟩
    -- Clear the denominator of `p`: some `p * T n` is a polynomial, and `T n` acts injectively.
    obtain ⟨n, q, hq⟩ := p.exists_T_pow
    have hT (x : M) : φ ((T n : R[T;T⁻¹]) • x) = (T n : R[T;T⁻¹]) • φ x := by
      simpa using hφ (X ^ n) x
    -- The underlying function of the bundled map is `φ` by definition.
    change φ (p • m) = p • φ m
    rw [← (isUnit_T (R := R) n).smul_left_cancel, ← hT, smul_smul, smul_smul, (commute_T n p).eq,
      ← hq, hφ]
