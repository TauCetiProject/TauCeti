/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# A real node with conjugate branches

The power sum `psum (Fin 2) ℝ 2` defines the plane curve `x² + y² = 0`. Its Jacobian ideal
is `(x, y)` over any commutative semiring in which two is a unit. In particular the only
singular point over the reals is the rational origin. Over the complex numbers the equation
becomes `uv = 0` in linear coordinates. Conjugation interchanges these coordinates, so neither
coordinate axis of the split node is defined over the reals.
-/

public section

open MvPolynomial

namespace TauCeti.Examples.ConjugateLines

/-- If two is a unit, the quadratic power sum and its partials generate the ideal of the origin. -/
theorem span_psum_pderiv_eq_span_vars {R : Type*} [CommSemiring R] (h : IsUnit (2 : R)) :
    Ideal.span {psum (Fin 2) R 2, pderiv 0 (psum (Fin 2) R 2), pderiv 1 (psum (Fin 2) R 2)} =
      Ideal.span {X 0, X 1} := by
  have h₂ : IsUnit (2 : MvPolynomial (Fin 2) R) := map_ofNat (C (σ := Fin 2) (R := R)) 2 ▸ h.map C
  simp only [TauCeti.pderiv_psum, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [psum, Fin.sum_univ_two, Ideal.span_insert, Ideal.span_singleton_mul_left_unit h₂,
    sup_eq_right, Ideal.span_singleton_le_iff_mem]
  rw [← Ideal.span_insert]
  exact Ideal.mem_span_pair.mpr ⟨X 0, X 1, by ring⟩

/-- The complexified equation is a split node in conjugate linear coordinates. -/
theorem exists_conjugate_coordinates :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      linearSubstAlgEquiv A (X 0 * X 1) = psum (Fin 2) ℂ 2 ∧
      MvPolynomial.map (starRingEnd ℂ) (linearSubstAlgEquiv A (X 0)) =
        linearSubstAlgEquiv A (X 1) := by
  let M := !![(1 : ℂ), Complex.I; 1, -Complex.I]
  have hM : M.det ≠ 0 := by
    simp [M, Matrix.det_fin_two, sub_eq_zero, neg_eq_self, Complex.I_ne_zero]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM, ?_, ?_⟩
  · simp [linearSubst_X, Fin.sum_univ_two, M, ← sub_eq_add_neg, ← sq_sub_sq, mul_pow,
      ← map_pow, Complex.I_sq, psum]
  · simp [linearSubst_X, Fin.sum_univ_two, M, Complex.conj_I]

end TauCeti.Examples.ConjugateLines
