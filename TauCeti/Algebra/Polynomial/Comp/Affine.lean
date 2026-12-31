/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Normalized affine substitution of polynomials

Over a commutative semiring, substituting `u X + b` for `X`, with `u` a unit, multiplies
the leading coefficient of a degree-`d` polynomial by `u^d`. Divide by this factor to
preserve the leading coefficient, in particular monicity. This makes affine substitution act
on the monic equations defining polynomial quotient algebras. The construction uses Mathlib's
`Polynomial.taylor`, then `Polynomial.scaleRoots` with the inverse slope.
-/

public section

noncomputable section

open scoped Polynomial

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Taylor translate by `b` and scale the roots by the inverse of `u`. Over a commutative
semiring this substitutes `u X + b` and normalizes by `u⁻ᵈ`, where `d` is the degree of `p`. -/
def affineChange (p : R[X]) (u : Rˣ) (b : R) : R[X] :=
  (taylor b p).scaleRoots (↑u⁻¹ : R)

/-- The normalized affine change translates by `b` and scales roots by the inverse slope. -/
theorem affineChange_def (p : R[X]) (u : Rˣ) (b : R) :
    p.affineChange u b = (taylor b p).scaleRoots (↑u⁻¹ : R) :=
  (rfl)

/-- The normalized affine substitution has the same degree as the original polynomial. -/
@[simp] theorem natDegree_affineChange (p : R[X]) (u : Rˣ) (b : R) :
    (p.affineChange u b).natDegree = p.natDegree := by
  simp [affineChange]

/-- Normalized affine substitution also preserves the degree valued in `WithBot ℕ`. -/
@[simp] theorem degree_affineChange (p : R[X]) (u : Rˣ) (b : R) :
    (p.affineChange u b).degree = p.degree := by
  simp [affineChange, degree_scaleRoots, degree_taylor]

/-- Normalization preserves the leading coefficient. -/
@[simp] theorem leadingCoeff_affineChange (p : R[X]) (u : Rˣ) (b : R) :
    (p.affineChange u b).leadingCoeff = p.leadingCoeff := by
  simp [affineChange]

/-- The transformed equation is monic exactly when the original equation is monic. -/
@[simp] theorem monic_affineChange_iff (p : R[X]) (u : Rˣ) (b : R) :
    (p.affineChange u b).Monic ↔ p.Monic := by
  simp [Monic]

/-- An affine change of slope one is Taylor translation. -/
@[simp] theorem affineChange_one (p : R[X]) (b : R) :
    p.affineChange 1 b = taylor b p := by
  simp [affineChange, scaleRoots_one]

/-- An affine change with zero translation scales the roots by the inverse slope. -/
@[simp] theorem affineChange_zero (p : R[X]) (u : Rˣ) :
    p.affineChange u 0 = p.scaleRoots (↑u⁻¹ : R) := by
  simp [affineChange]

/-- Normalized affine substitution of a monic polynomial commutes with coefficient maps. -/
theorem Monic.map_affineChange {S : Type*} [Semiring S] {p : R[X]} (hp : p.Monic)
    (f : R →+* S) (u : Rˣ) (b : R) :
    (p.affineChange u b).map f = (p.map f).affineChange (Units.map (f : R →* S) u) (f b) := by
  nontriviality S
  have h : f (taylor b p).leadingCoeff ≠ 0 := by
    simp [leadingCoeff_taylor, hp.leadingCoeff]
  rw [affineChange_def, affineChange_def, map_scaleRoots _ _ _ h, map_taylor]
  simp

end Semiring

variable {R : Type*} [CommSemiring R]

/-- In terms of ordinary polynomial composition, the normalization is multiplication by
the inverse slope to the degree of the polynomial. -/
theorem affineChange_eq_C_mul_comp (p : R[X]) (u : Rˣ) (b : R) :
    p.affineChange u b =
      C ((↑u⁻¹ : R) ^ p.natDegree) * p.comp (C (u : R) * X + C b) := by
  have hcancel : (↑u⁻¹ : R) • (C (u : R) * X) = X := by
    rw [Algebra.smul_def, algebraMap_eq, ← mul_assoc, ← C_mul, u.inv_mul, C_1, one_mul]
  have h := scaleRoots_aeval_smul (p := taylor b p) (C (u : R) * X) (↑u⁻¹ : R)
  rw [hcancel, aeval_X_left_apply, natDegree_taylor] at h
  calc
    p.affineChange u b = C ((↑u⁻¹ : R) ^ p.natDegree) *
        (taylor b p).comp (C (u : R) * X) := by
      simpa only [affineChange, Algebra.smul_def, algebraMap_eq, comp_eq_aeval] using h
    _ = _ := by rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]

/-- Successive affine substitutions compose their slopes and translations. -/
theorem affineChange_affineChange (p : R[X]) (u v : Rˣ) (b c : R) :
    (p.affineChange u b).affineChange v c = p.affineChange (u * v) ((u : R) * c + b) := by
  have hcomp : (C (u : R) * X + C b).comp (C (v : R) * X + C c) =
      C (↑(u * v) : R) * X + C ((u : R) * c + b) := by
    simp only [add_comp, mul_comp, X_comp, C_comp, Units.val_mul, C_mul, C_add,
      mul_add, mul_assoc, add_assoc]
  rw [affineChange_eq_C_mul_comp (p.affineChange u b), natDegree_affineChange,
    affineChange_eq_C_mul_comp p u b, affineChange_eq_C_mul_comp p (u * v)]
  simp only [mul_comp, C_comp, comp_assoc, hcomp, mul_inv_rev, Units.val_mul, mul_pow, C_mul]
  ac_rfl

section CommRing

variable {A : Type*} [CommRing A]

/-- The root of a linear factor transforms by subtracting the translation and dividing by
the slope. -/
@[simp] theorem affineChange_X_sub_C (u : Aˣ) (b r : A) :
    (X - C r).affineChange u b = X - C ((↑u⁻¹ : A) * (r - b)) := by
  have h : taylor b (X - C r) = X - C (r - b) := by
    rw [map_sub, taylor_X, taylor_C, C_sub]
    abel
  rw [affineChange_def, h, X_sub_C_scaleRoots, mul_comm (r - b)]

/-- Normalized affine substitution of a split monic polynomial transforms each linear factor
by the inverse affine map on its root. -/
theorem affineChange_multiset_prod_X_sub_C (s : Multiset A) (u : Aˣ) (b : A) :
    (s.map fun r ↦ X - C r).prod.affineChange u b =
      (s.map fun r ↦ X - C ((↑u⁻¹ : A) * (r - b))).prod := by
  nontriviality A
  induction s using Multiset.induction_on with
  | empty => simp [affineChange_def]
  | cons r s ih =>
    have hs : ((s.map fun r ↦ X - C r).prod).Monic :=
      monic_multiset_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
    have h : (taylor b (X - C r)).leadingCoeff *
        (taylor b (s.map fun r ↦ X - C r).prod).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_taylor, leadingCoeff_taylor, (monic_X_sub_C r).leadingCoeff, hs.leadingCoeff,
        one_mul]
      exact one_ne_zero
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      affineChange_def, taylor_mul, mul_scaleRoots' _ _ _ h, ← affineChange_def,
      ← affineChange_def, affineChange_X_sub_C, ih]

end CommRing

end Polynomial
