/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.Combinatorics.Young.Rect.Basic
import TauCeti.Algebra.Ring.Parity

/-!
# Difference-alphabet Schur decorations

The Chern relation `E(A,t) E(B,t) = E(S,t)` identifies the complete-symmetric
series `H(A,t) / H(S,t)` with the polynomial `E(B,-t)`. Consequently the
Jacobi–Trudi determinant for `s_μ(A-S)` is a determinant of signed complementary
Chern classes. These are the difference-alphabet decorations occurring in
complementary Schur duality for equivariant circles. The determinant calculations
here do not assert the trace pairing identity.

All computations take place in the integral Chern presentation, and survive
arbitrary coefficient specialization. Integer indices retain the vanishing of
negative complete coefficients.

The difference-alphabet convention follows H. Wu, *Equivariant colored sl(N)-homology
for links*, arXiv:1002.2662v2, Theorem 2.10 and Remark 2.11. The determinantal
convention is Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I,
(3.4) and (3.5).
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- Every complete coefficient of `A-S` is a signed complementary Chern class. -/
theorem chernDifferenceCoeff_eq (ha : a ≤ N) (r : ℤ) :
    chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e r =
      (-1 : CircleAlgebra R N a) ^ r.toNat * elementaryCoefficient b r :=
  chernDifferenceCoeff_eq_of_mul _ _ _ (chernPolynomial_c_mul_chernPolynomial_b ha) r

/-- The Schur decoration `s_μ(A-S)`, using the complete-symmetric Jacobi–Trudi
matrix with `a` rows, for a diagram in the `a × (N-a)` rectangle. -/
def differenceSchur (μ : Set.Iic (YoungDiagram.rect a (N - a))) : CircleAlgebra R N a :=
  Matrix.det (Matrix.of fun i j : Fin a ↦
    chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e
      ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))

/-- The complete-symmetric determinant defining the difference decoration. -/
theorem differenceSchur_def (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    differenceSchur R N a μ = Matrix.det (Matrix.of fun i j : Fin a ↦
      chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e
        ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := (rfl)

/-- The difference decoration is explicitly computable from the complementary Chern family.
This includes all equivariant correction terms through the Chern relations. -/
theorem differenceSchur_eq_det_b (ha : a ≤ N) (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    differenceSchur R N a μ = Matrix.det (Matrix.of fun i j : Fin a ↦
      (-1 : CircleAlgebra R N a) ^
          ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
        elementaryCoefficient b ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
  simp only [differenceSchur_def, chernDifferenceCoeff_eq R N a ha]

/-- The difference decoration is the signed dual Jacobi–Trudi determinant of the
transposed diagram in the complementary alphabet. -/
theorem differenceSchur_eq_sign_mul_det (ha : a ≤ N) (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    differenceSchur R N a μ = (-1 : CircleAlgebra R N a) ^ μ.val.card *
      Matrix.det (Matrix.of fun i j : Fin a ↦
        elementaryCoefficient b ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
  classical
  have hentry (i j : Fin a) :
      chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e
          ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) =
        (-1 : CircleAlgebra R N a) ^ (μ.val.rowLen i + i.val) *
          ((-1) ^ j.val * elementaryCoefficient b
            ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
    rw [chernDifferenceCoeff_eq R N a ha]
    by_cases hr : 0 ≤ (μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)
    · have heq : μ.val.rowLen i + i.val + j.val =
          ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat + 2 * i.val := by omega
      rw [← mul_assoc, ← pow_add, heq]
      exact congrArg (fun z : CircleAlgebra R N a ↦ z * elementaryCoefficient b
        ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))
        (TauCeti.neg_one_pow_add_two_mul (α := CircleAlgebra R N a) _ _).symm
    · rw [elementaryCoefficient_of_neg _ (by omega :
        (μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ) < 0)]
      simp
  simp only [differenceSchur_def, hentry]
  have hc := Matrix.det_mul_column (fun i : Fin a ↦
    (-1 : CircleAlgebra R N a) ^ (μ.val.rowLen i + i.val))
    (Matrix.of fun i j : Fin a ↦ (-1 : CircleAlgebra R N a) ^ j.val *
      elementaryCoefficient b ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))
  simp only [Matrix.of_apply] at hc
  rw [hc]
  have hr := Matrix.det_mul_row (fun j : Fin a ↦ (-1 : CircleAlgebra R N a) ^ j.val)
    (Matrix.of fun i j : Fin a ↦
      elementaryCoefficient b ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))
  simp only [Matrix.of_apply] at hr
  rw [hr]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [μ.val.card_eq_sum_range_rowLen (YoungDiagram.le_rect_iff.mp μ.property).1,
    ← Fin.sum_univ_eq_sum_range]
  have hp := Finset.prod_pow_eq_pow_sum Finset.univ
    (fun i : Fin a ↦ μ.val.rowLen i) (-1 : CircleAlgebra R N a)
  rw [← hp]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, show μ.val.rowLen i + i.val + i.val = μ.val.rowLen i + 2 * i.val by omega]
  exact TauCeti.neg_one_pow_add_two_mul (α := CircleAlgebra R N a) _ _

/-- The empty Schur decoration is the unit. -/
@[simp] theorem differenceSchur_bot : differenceSchur R N a ⊥ = 1 := by
  rw [differenceSchur_def, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    simp only [Matrix.of_apply, Set.Iic.coe_bot, YoungDiagram.rowLen_bot,
      Int.natCast_zero, zero_sub]
    exact chernDifferenceCoeff_of_neg _ _ (by have h : (j : ℕ) < i := hij; omega)

/-- Coefficient change preserves the explicit complementary-Chern determinant, without any
flatness or characteristic assumption. -/
theorem specialize_differenceSchur {S : Type*} [CommRing S]
    (f : MvPolynomial (Fin N) R →+* S) (ha : a ≤ N) (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    f.specializeCircleAlgebra (differenceSchur R N a μ) =
      Matrix.det (Matrix.of fun i j : Fin a ↦
        (-1 : Specialization a (fun i ↦ f (X i))) ^
            ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
          elementaryCoefficient (Specialization.b a (fun i ↦ f (X i)))
            ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
  rw [differenceSchur_eq_det_b R N a ha]
  let φ : CircleAlgebra R N a →+* Specialization a (fun i ↦ f (X i)) :=
    f.specializeCircleAlgebra
  have hmap := φ.map_det (Matrix.of fun i j : Fin a ↦ (-1 : CircleAlgebra R N a) ^
    ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
    elementaryCoefficient b ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))
  convert hmap using 1
  congr 1
  ext i j
  simp [φ]

end TauCeti.CircleAlgebra
