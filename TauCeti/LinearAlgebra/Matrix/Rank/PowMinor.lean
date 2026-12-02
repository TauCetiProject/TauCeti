/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Minors of the matrix of the first powers of a matrix

For a square matrix `y` with entries in a commutative ring `R` and a natural number `m`,
`Matrix.powRows y m` is the matrix with rows indexed by `Fin m` and columns indexed by `N × N`
whose row `j` lists the entries of `y ^ j`. For `a : Fin m → N × N`, `Matrix.powMinor y m a` is
its `m × m` minor in the columns `a`. The vanishing of all these minors is a polynomial condition
on the entries of `y`.

## Main results

* `Matrix.powMinor_map`: the minors commute with ring homomorphisms applied to the entries.
* `Matrix.eval_powMinor_mvPolynomialX`: `powMinor y m a` is the evaluation at the entries of `y`
  of the minor of the generic matrix `Matrix.mvPolynomialX`.
* `Matrix.linearIndependent_powRows_row_iff`: the rows of `powRows y m` are linearly independent
  if and only if `1, y, …, y ^ (m - 1)` are.
* `Matrix.forall_powMinor_eq_zero_iff`: over an integral domain, all minors `powMinor y m a`
  vanish if and only if `1, y, …, y ^ (m - 1)` are linearly dependent.

## Provenance

`Matrix.powMinor` and `Matrix.powMinor_map` are adapted from `New.powMinor` and
`New.map_powMinor` in `grh/src/Lib/GaloisRep/KillingPolynomials` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC). The passage
between minors and linear dependence uses `New.det_eval_eq_zero_iff_not_linearIndependent` over a
field there; here it uses `Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero` over an
integral domain.
-/

public section

namespace Matrix

variable {N R S : Type*} [Fintype N] [DecidableEq N]

section Semiring

variable [Semiring R] [Semiring S]

/-- The matrix with rows indexed by `Fin m` and columns indexed by `N × N` whose row `j` lists
the entries of `y ^ j`. Its `m × m` minors obtained by keeping every row and selecting the
columns `a` are the minors `powMinor y m a`. -/
noncomputable def powRows (y : Matrix N N R) (m : ℕ) : Matrix (Fin m) (N × N) R :=
  of fun j p ↦ (y ^ (j : ℕ)) p.1 p.2

/-- The entry of `powRows y m` at `(j, p)` is the entry of `y ^ j` at `p`. -/
@[simp]
theorem powRows_apply (y : Matrix N N R) (m : ℕ) (j : Fin m) (p : N × N) :
    y.powRows m j p = (y ^ (j : ℕ)) p.1 p.2 := by
  rw [powRows, of_apply]

/-- The matrix `powRows` commutes with a ring homomorphism applied to the entries. -/
theorem powRows_map (y : Matrix N N R) (f : R →+* S) (m : ℕ) :
    (y.map f).powRows m = (y.powRows m).map f := by
  ext j p
  simp [← y.map_pow f]

/-- The rows of `powRows y m` are linearly independent if and only if the matrices `y ^ j` for
`j < m` are. -/
theorem linearIndependent_powRows_row_iff (y : Matrix N N R) (m : ℕ) :
    LinearIndependent R (y.powRows m).row ↔ LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ) := by
  -- Row `j` of `powRows y m` is the image of `y ^ j` under the linear equivalence `e`.
  let e : Matrix N N R ≃ₗ[R] (N × N → R) :=
    (ofLinearEquiv R).symm ≪≫ₗ (LinearEquiv.curry R R N N).symm
  have h_row : (y.powRows m).row = e ∘ fun j : Fin m ↦ y ^ (j : ℕ) := by
    ext j p
    simp [e, LinearEquiv.coe_curry_symm, Function.uncurry_def, row_apply]
  rw [h_row]
  exact e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn

end Semiring

variable [CommRing R] [CommRing S]

/-- The `m × m` minor of `powRows y m` in the columns `a`: its entry at `(j, i)` is the entry of
`y ^ j` at the position `a i`. -/
noncomputable def powMinor (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) : R :=
  ((y.powRows m).submatrix id a).det

/-- The minor `powMinor y m a` is the determinant of the submatrix of `powRows y m` in the
columns `a`. -/
theorem powMinor_def (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) :
    y.powMinor m a = ((y.powRows m).submatrix id a).det := by
  rw [powMinor]

/-- The minors `powMinor` commute with a ring homomorphism applied to the entries. -/
@[simp]
theorem powMinor_map (y : Matrix N N R) (f : R →+* S) (m : ℕ) (a : Fin m → N × N) :
    (y.map f).powMinor m a = f (y.powMinor m a) := by
  rw [powMinor_def, powMinor_def, powRows_map, submatrix_map, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- Evaluating at the entries of `y` the minor `powMinor` of the generic matrix
`Matrix.mvPolynomialX`, whose entry at `p` is the variable `X p`, gives `y.powMinor m a`. -/
theorem eval_powMinor_mvPolynomialX (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) :
    MvPolynomial.eval (fun p : N × N ↦ y p.1 p.2) ((mvPolynomialX N N R).powMinor m a) =
      y.powMinor m a := by
  rw [← powMinor_map]
  congr 1
  exact mvPolynomialX_map_eval₂ (RingHom.id R) y

/-- Over an integral domain, all minors `powMinor y m a` vanish if and only if the matrices
`y ^ j` for `j < m` are linearly dependent. -/
theorem forall_powMinor_eq_zero_iff [IsDomain R] {y : Matrix N N R} {m : ℕ} :
    (∀ a : Fin m → N × N, y.powMinor m a = 0) ↔
      ¬LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ) := by
  rw [← linearIndependent_powRows_row_iff, linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  push Not
  refine ⟨fun h e ↦ by rw [← powMinor_def]; exact h e, fun h a ↦ ?_⟩
  rw [powMinor_def]
  by_cases ha : Function.Injective a
  · exact h ⟨a, ha⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
      simpa [Function.Injective] using ha
    exact det_zero_of_column_eq hne fun k ↦ by simp [hij]

end Matrix
