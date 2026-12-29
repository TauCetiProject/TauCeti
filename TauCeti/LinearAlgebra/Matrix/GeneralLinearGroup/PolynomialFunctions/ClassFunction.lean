/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjInvariants

/-!
# Rational class functions on the general linear group

Over an infinite field `k`, a rational function on `GL n k` that is constant on conjugacy classes
depends only on the characteristic polynomial. In particular it does not distinguish an element
from its semisimple part, nor a triangular matrix from its diagonal, although these need not be
conjugate.

This is Chevalley restriction for `gl_n` (`TauCeti.Matrix.range_charpolyCoeffAlgHom`) applied to
the numerator of the function: the numerator is a conjugation-invariant polynomial, hence a
polynomial in the coefficients of the characteristic polynomial, and the denominator is a power of
the determinant.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.eq_of_mem_rationalFunctions_of_charpoly_eq`: a rational class
  function takes the same value at two elements with the same characteristic polynomial.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.Matrix.GeneralLinearGroup

/-- **A rational class function depends only on the characteristic polynomial.** Over an infinite
field, if a rational function `f` on `GL n k` is constant on conjugacy classes, then it takes the
same value at any two elements with the same characteristic polynomial, conjugate or not. -/
theorem eq_of_mem_rationalFunctions_of_charpoly_eq {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {f : GL (Fin n) k → k} (hf : f ∈ rationalFunctions k n)
    (hconj : ∀ g h : GL (Fin n) k, f (g * h * g⁻¹) = f h) {g h : GL (Fin n) k}
    (hgh : (g : Matrix (Fin n) (Fin n) k).charpoly = (h : Matrix (Fin n) (Fin n) k).charpoly) :
    f g = f h := by
  obtain ⟨P, m, hP⟩ := mem_rationalFunctions.1 hf
  have hPinv : P ∈ conjInvariants k (Fin n) := mem_conjInvariants_iff_forall_gl.2 fun a b => by
    rw [← hP, ← hP, hconj, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.det_conj a.isUnit]
  rw [← range_charpolyCoeffAlgHom, AlgHom.mem_range] at hPinv
  obtain ⟨Q, hQ⟩ := hPinv
  have hPgh : eval (fun p => (g : Matrix (Fin n) (Fin n) k) p.1 p.2) P =
      eval (fun p => (h : Matrix (Fin n) (Fin n) k) p.1 p.2) P := by
    rw [← hQ, eval_charpolyCoeffAlgHom, hgh, eval_charpolyCoeffAlgHom]
  have hdet : (g : Matrix (Fin n) (Fin n) k).det = (h : Matrix (Fin n) (Fin n) k).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hgh, ← Matrix.det_eq_sign_charpoly_coeff]
  refine mul_left_cancel₀
    (pow_ne_zero m (_root_.Matrix.GeneralLinearGroup.det_ne_zero g)) ?_
  rw [hP, hPgh, ← hP, hdet]

end TauCeti.Matrix.GeneralLinearGroup
