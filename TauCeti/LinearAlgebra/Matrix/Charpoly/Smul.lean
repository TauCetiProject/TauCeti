/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.PolynomialLaw.Determinant

/-!
# The characteristic polynomial of a scalar multiple

Scaling a matrix or an endomorphism by `c` scales the roots of its characteristic polynomial by
`c`: `χ(c • M) = χ(M).scaleRoots c` for every scalar `c : R`. Integrally, substituting `c X` for
`X` in `χ(c M)` gives `cⁿ χ(M)`, since `c X - c M = c (X - M)`; for the general scalar-multiple
identity without requiring `c` to be a unit, we deduce the coefficient formula directly from the
determinant-law lemma `TauCeti.Determinant.coeff_charpoly_smul`, and when `c` is a unit the
integral identity also yields `χ(c M) = cⁿ χ(M)(c⁻¹ X)`.

## Main results

* `Matrix.charpoly_smul_comp_C_mul_X`: `χ(c • M)(c X) = cⁿ χ(M)`.
* `Matrix.charpoly_smul_eq_scaleRoots`: `χ(c • M) = χ(M).scaleRoots c` for every `c : R`.
* `LinearMap.charpoly_smul_comp_C_mul_X`: the integral identity for an endomorphism of a finite
  free module, with `n` its rank.
* `LinearMap.charpoly_smul_eq_scaleRoots`: `χ(c • f) = χ(f).scaleRoots c` for every `c : R`.
* `LinearMap.charpoly_units_smul`: for a unit `c`, `χ(c • f) = cⁿ χ(f)(c⁻¹ X)`.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Characteristic polynomial of a scalar multiple**, integrally: substituting `c X` for `X` in
`χ(c • M)` gives `c ^ n * χ(M)`. -/
theorem charpoly_smul_comp_C_mul_X (M : Matrix n n R) (c : R) :
    (c • M).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * M.charpoly := by
  have h : (compRingHom (C c * X)).mapMatrix (c • M).charmatrix = C c • M.charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, mul_sub]
    · simp [charmatrix_apply_ne _ _ _ hij]
  rw [charpoly, charpoly, ← coe_compRingHom_apply, RingHom.map_det, h, det_smul, ← C_pow]

/-- **Characteristic polynomial of a scalar multiple** in terms of `Polynomial.scaleRoots`:
`(c • M).charpoly = M.charpoly.scaleRoots c` for every scalar `c : R`. -/
theorem charpoly_smul_eq_scaleRoots (M : Matrix n n R) (c : R) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by
  nontriviality R
  ext j
  have h := TauCeti.Determinant.coeff_charpoly_smul
    (TauCeti.Determinant.algHomDet (AlgHom.id R (Matrix n n R))) c M j
  simp only [TauCeti.Determinant.charpoly_algHomDet, AlgHom.id_apply] at h
  rw [h, coeff_scaleRoots, charpoly_natDegree_eq_dim, mul_comm]

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **Characteristic polynomial of a scalar multiple**, integrally: substituting `c X` for `X` in
`χ(c • f)` gives `c ^ n * χ(f)` for `n` the rank. -/
theorem charpoly_smul_comp_C_mul_X (f : Module.End R M) (c : R) :
    (c • f).charpoly.comp (C c * X) = C (c ^ Module.finrank R M) * f.charpoly := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, map_smul,
    Matrix.charpoly_smul_comp_C_mul_X, Module.finrank_eq_card_chooseBasisIndex]

/-- **Characteristic polynomial of a scalar multiple** in terms of `Polynomial.scaleRoots`:
`(c • f).charpoly = f.charpoly.scaleRoots c` for every scalar `c : R`. -/
theorem charpoly_smul_eq_scaleRoots (f : Module.End R M) (c : R) :
    (c • f).charpoly = f.charpoly.scaleRoots c := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, map_smul,
    Matrix.charpoly_smul_eq_scaleRoots]

/-- **Characteristic polynomial of a scalar multiple** by a unit `c`:
`χ(c • f) = cⁿ χ(f)(c⁻¹ X)`, so the roots are scaled by `c`. -/
theorem charpoly_units_smul (f : Module.End R M) (c : Rˣ) :
    ((c : R) • f).charpoly =
      C ((c : R) ^ Module.finrank R M) * f.charpoly.comp (C ((c⁻¹ : Rˣ) : R) * X) := by
  have h := congrArg (fun p : R[X] ↦ p.comp (C ((c⁻¹ : Rˣ) : R) * X))
    (charpoly_smul_comp_C_mul_X f c)
  simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1, one_mul,
    Polynomial.comp_X] at h
  exact h

end LinearMap
