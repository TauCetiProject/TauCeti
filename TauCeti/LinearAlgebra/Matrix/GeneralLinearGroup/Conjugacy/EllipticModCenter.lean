/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Rational
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Elliptic conjugacy classes of `GLₙ` modulo the centre

Let `A` be a commutative algebra over a field `K`. An element of `GLₙ(K)` is called elliptic here
when its characteristic polynomial is irreducible over `K`. Whether `γ` is elliptic does not change
if `γ` is conjugated or multiplied by a scalar, so it depends only on the conjugacy class of the
image of `γ` in the quotient of `GLₙ(A)` by its centre, taken in the image of `GLₙ(K)`.

For `K` a number field and `A` its adele ring, the image of `GLₙ(K)` is the discrete subgroup by
which one divides to form the trace formula for a fixed central character, and the elliptic classes
index the terms of the elliptic part of that formula. For `n = 2` the elliptic classes of `GL₂(K)`
itself are `TauCeti.ellipticConjClasses`.

## Main definitions

* `Matrix.GeneralLinearGroup.ellipticConjClassesModCenter`: the set of elliptic conjugacy classes of
  the image of `GLₙ(K)` in the quotient of `GLₙ(A)` by its centre.

## Main results

* `Matrix.GeneralLinearGroup.mk_rangeRestrict_mem_ellipticConjClassesModCenter_iff`: the class of
  the image of `γ` is elliptic exactly when the characteristic polynomial of `γ` is irreducible.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n K A : Type*} [Fintype n] [DecidableEq n] [Field K] [CommRing A] [Algebra K A]

variable (n K A) in
/-- The set of **elliptic conjugacy classes** of the image of `GLₙ(K)` in the quotient of `GLₙ(A)`
by its centre: those of the images of the matrices in `GLₙ(K)` whose characteristic polynomial is
irreducible over `K`. -/
def ellipticConjClassesModCenter : Set (ConjClasses (mapModCenter n K A).range) :=
  {c | ∃ γ : GL n K, Irreducible γ.val.charpoly ∧
    ConjClasses.mk ((mapModCenter n K A).rangeRestrict γ) = c}

/-- A class is elliptic exactly when it is the class of the image of some `γ ∈ GLₙ(K)` whose
characteristic polynomial is irreducible. -/
theorem mem_ellipticConjClassesModCenter_iff {c : ConjClasses (mapModCenter n K A).range} :
    c ∈ ellipticConjClassesModCenter n K A ↔ ∃ γ : GL n K, Irreducible γ.val.charpoly ∧
      ConjClasses.mk ((mapModCenter n K A).rangeRestrict γ) = c :=
  .rfl

/-- For a nonzero algebra `A`, the class of the image of `γ ∈ GLₙ(K)` is elliptic exactly when the
characteristic polynomial of `γ` is irreducible. -/
@[simp]
theorem mk_rangeRestrict_mem_ellipticConjClassesModCenter_iff [Nontrivial A] {γ : GL n K} :
    ConjClasses.mk ((mapModCenter n K A).rangeRestrict γ) ∈ ellipticConjClassesModCenter n K A ↔
      Irreducible γ.val.charpoly := by
  refine ⟨?_, fun h ↦ ⟨γ, h, rfl⟩⟩
  rintro ⟨γ', h, hγ⟩
  obtain ⟨⟨_, β, rfl⟩, hβ⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hγ)
  have hβ' : mapModCenter n K A (β * γ' * β⁻¹) = mapModCenter n K A γ := by
    rw [map_mul, map_mul, map_inv]
    exact congrArg Subtype.val hβ
  obtain ⟨u, rfl⟩ := mapModCenter_eq_mapModCenter_iff.1 hβ'
  have hval : (β * γ' * β⁻¹ * scalar n u).val = (u : K) • (β * γ' * β⁻¹).val := by
    rw [Units.val_mul, coe_scalar, scalar_apply, ← smul_eq_mul_diagonal]
  have hconj : γ'.val.charpoly = (β * γ' * β⁻¹).val.charpoly :=
    (charpoly_eq_of_isConj (IsConj.units_val_iff.2 (isConj_iff.2 ⟨β, rfl⟩))).symm
  rwa [hval, irreducible_charpoly_units_smul_iff, ← hconj]

end Matrix.GeneralLinearGroup
