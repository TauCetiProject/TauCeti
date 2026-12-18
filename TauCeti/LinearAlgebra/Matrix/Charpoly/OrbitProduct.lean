/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Frobenius.Orbit
public import TauCeti.Algebra.Group.Frobenius.Product
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic polynomials from Frobenius traces

Changing the representative of a closed point rotates its ordered Frobenius product. The
characteristic polynomial is unchanged even for singular matrices. After placing the coefficients
in a common ring, comparison of characteristic polynomials reduces to comparing traces on
extensions of degree `d * e` for `e` from one through the rank, where `d` is a common period.
This is the matrix step in the companion comparison
of Xu–Zhu, *Bessel F-isocrystals for reductive groups*, §4.1.12.

The trace criterion uses `Matrix.charpoly_eq_of_trace_pow_eq_of_isRegular` and
`Matrix.trace_pow_eq_of_charpoly_eq`. It needs only that the factorial of the rank be regular
in the common ring.
-/

public section

namespace TauCeti

variable {A : Type*} [Monoid A] {q d : ℕ} {a b : A}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The characteristic polynomial is independent of the starting point on a closed orbit. -/
theorem charpoly_frobeniusProduct_eq_of_mem_frobeniusOrbit {R : Type*} [CommRing R]
    (C : A → Matrix ι ι R) (ha : a ^ (q ^ d) = a) (hb : b ∈ frobeniusOrbit q d a) :
    (frobeniusProduct q C d b).charpoly = (frobeniusProduct q C d a).charpoly := by
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusOrbit.mp hb
  have h : (a ^ (q ^ i)) ^ (q ^ (d - i)) = a := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hi.le, ha]
  have left := frobeniusProduct_add q C (d - i) i (a ^ (q ^ i))
  have right := frobeniusProduct_add q C i (d - i) a
  rw [Nat.sub_add_cancel hi.le, h] at left
  rw [Nat.add_sub_of_le hi.le] at right
  rw [left, right, Matrix.charpoly_mul_comm]

/-- For equal ranks, equality of characteristic polynomials at a point fixed by degree `d`
is equivalent to equality of the ordered-product traces over extensions of degree `d * e` for
`e` from one through the common rank.
The two points may lie in different monoids, while both matrix
families have coefficients in the same ring `R`. -/
theorem charpoly_frobeniusProduct_eq_iff_trace_eq {R B : Type*} [CommRing R] [Monoid B]
    {x : B} (ha : a ^ (q ^ d) = a) (hx : x ^ (q ^ d) = x)
    (C : A → Matrix ι ι R) (D : B → Matrix κ κ R)
    (hr : Fintype.card ι = Fintype.card κ) (hreg : IsRegular ((Fintype.card ι).factorial : R)) :
    (frobeniusProduct q C d a).charpoly = (frobeniusProduct q D d x).charpoly ↔
      ∀ e, 0 < e → e ≤ Fintype.card ι →
        (frobeniusProduct q C (d * e) a).trace = (frobeniusProduct q D (d * e) x).trace := by
  simp_rw [frobeniusProduct_mul_of_pow_eq ha, frobeniusProduct_mul_of_pow_eq hx]
  exact ⟨fun h e _ _ ↦ Matrix.trace_pow_eq_of_charpoly_eq h e,
    Matrix.charpoly_eq_of_trace_pow_eq_of_isRegular hr hreg⟩

end TauCeti
