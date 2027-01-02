/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.Polynomial.ScaleRoots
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
* `Matrix.irreducible_charpoly_units_smul_iff`: scaling by a unit preserves irreducibility of the
  characteristic polynomial.
* `Matrix.charpoly_coeff_smul_mem_submodule`: if the `i`-th coefficients of the `χ(M_x)`, for a
  family of matrices `M_x`, lie in a given `R`-module of functions of `x`, so do those of the
  `χ(c • M_x)`, `c : R`.
* `LinearMap.charpoly_smul_comp_C_mul_X`: the integral identity for an endomorphism of a finite
  free module, with `n` its rank.
* `LinearMap.charpoly_smul_eq_scaleRoots`: `χ(c • f) = χ(f).scaleRoots c` for every `c : R`.
* `LinearMap.charpoly_units_smul`: for a unit `c`, `χ(c • f) = cⁿ χ(f)(c⁻¹ X)`.
* `LinearMap.aroots_charpoly_smul`: if `c` becomes a unit in a domain `S`, the characteristic
  roots of `c • f` in `S` are the `c * α`.
* `LinearMap.charpoly_smul_one`, `LinearMap.aroots_charpoly_smul_one`: multiplication by `c` on a
  free module of rank `n` has characteristic polynomial `(X - c) ^ n`, so its only characteristic
  root is `c`, with multiplicity `n`.

## Provenance

`Matrix.charpoly_coeff_smul_mem_submodule` is adapted from the twisting step in the proof of
`New.Patching.BaseLevel.charpoly_coeff_mem_heckeAlgebra` in
`grh/src/New/Congruences/FirstOrder/TiedTraces.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from twists of Galois representations and
an `ℓ`-adic Hecke algebra to scalar multiples of a family of matrices and an `R`-submodule of
`S → A`.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Substituting `c X` in the characteristic matrix of `c • M` scales the characteristic
matrix of `M` by `C c`. -/
theorem charmatrix_smul_map_comp_C_mul_X (M : Matrix n n R) (c : R) :
    (compRingHom (C c * X)).mapMatrix (c • M).charmatrix = C c • M.charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [charmatrix_apply_eq, mul_sub]
  · simp [charmatrix_apply_ne _ _ _ hij]

/-- **Characteristic polynomial of a scalar multiple**, integrally: substituting `c X` for `X` in
`χ(c • M)` gives `c ^ n * χ(M)`. -/
theorem charpoly_smul_comp_C_mul_X (M : Matrix n n R) (c : R) :
    (c • M).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * M.charpoly := by
  rw [charpoly, charpoly, ← coe_compRingHom_apply, RingHom.map_det,
    charmatrix_smul_map_comp_C_mul_X, det_smul, ← C_pow]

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

/-- Scaling a family of matrices `M : S → Matrix n n A` by a scalar `c : R` preserves membership
of the `i`-th coefficient of the characteristic polynomial in any `R`-submodule of `S → A`: the
coefficient is multiplied by the power `c ^ (Fintype.card n - i)`. -/
theorem charpoly_coeff_smul_mem_submodule {R A S : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {𝕋 : Submodule R (S → A)} {M : S → Matrix n n A} {i : ℕ}
    (hM : (fun x ↦ (M x).charpoly.coeff i) ∈ 𝕋) (c : R) :
    (fun x ↦ (c • M x).charpoly.coeff i) ∈ 𝕋 := by
  nontriviality A
  convert 𝕋.smul_mem (c ^ (Fintype.card n - i)) hM using 1
  funext x
  rw [← algebraMap_smul A c (M x), charpoly_smul_eq_scaleRoots, coeff_scaleRoots,
    charpoly_natDegree_eq_dim, Pi.smul_apply, Algebra.smul_def, map_pow, mul_comm]

/-- Scaling a matrix by a unit does not change whether its characteristic polynomial is
irreducible. -/
@[simp]
theorem irreducible_charpoly_units_smul_iff (c : Rˣ) {M : Matrix n n R} :
    Irreducible ((c : R) • M).charpoly ↔ Irreducible M.charpoly := by
  -- Up to a unit, the polynomials correspond under the automorphism `X ↦ c X` of `R[X]`.
  let := c.invertible
  have he : algEquivCMulXAddC (c : R) 0 ((c : R) • M).charpoly =
      C ((c : R) ^ Fintype.card n) * M.charpoly := by
    rw [← charpoly_smul_comp_C_mul_X]
    simp [comp_eq_aeval]
  rw [← MulEquiv.irreducible_iff (algEquivCMulXAddC (c : R) 0), he,
    irreducible_isUnit_mul (isUnit_C.2 (c.isUnit.pow _))]

/-- Scaling matrices with the same characteristic polynomial by a common scalar preserves
the equality of their characteristic polynomials. -/
theorem charpoly_smul_congr {A B : Matrix n n R} (h : A.charpoly = B.charpoly) (c : R) :
    (c • A).charpoly = (c • B).charpoly := by
  rw [charpoly_smul_eq_scaleRoots, charpoly_smul_eq_scaleRoots, h]

/-- Scaling by a unit preserves and reflects equality of characteristic polynomials. -/
@[simp] theorem _root_.Units.charpoly_smul_inj (q : Rˣ) (A B : Matrix n n R) :
    ((q : R) • A).charpoly = ((q : R) • B).charpoly ↔ A.charpoly = B.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ charpoly_smul_congr h q⟩
  simpa only [smul_smul, Units.inv_mul, one_smul] using charpoly_smul_congr h ((q⁻¹ : Rˣ) : R)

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

/-- **Characteristic roots of a scalar multiple.** If `c` becomes a unit in a domain `S` over
`R`, then the characteristic roots of `c • f` in `S` are the products `c * α` with the
characteristic roots `α` of `f` in `S`, counted with algebraic multiplicity. No splitting is
needed. -/
theorem aroots_charpoly_smul {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
    (f : Module.End R M) {c : R} (hc : IsUnit (algebraMap R S c)) :
    (c • f).charpoly.aroots S = (f.charpoly.aroots S).map (algebraMap R S c * ·) := by
  rw [charpoly_smul_eq_scaleRoots, aroots_scaleRoots _ hc]

/-- **Characteristic polynomial of a scalar endomorphism.** Multiplication by `c` on a free module
of rank `n` has characteristic polynomial `(X - c) ^ n`. -/
theorem charpoly_smul_one (c : R) :
    (c • (1 : Module.End R M)).charpoly = (X - C c) ^ Module.finrank R M := by
  nontriviality R
  have h := (0 : Module.End R M).charpoly_sub_smul (-c)
  rwa [zero_sub, neg_smul, neg_neg, charpoly_zero, X_pow_comp, C_neg, ← sub_eq_add_neg] at h

/-- **Characteristic roots of a scalar endomorphism.** In a domain `S` over `R`, the only
characteristic root of multiplication by `c` on a free module of rank `n` is `c`, with
multiplicity `n`. -/
theorem aroots_charpoly_smul_one {S : Type*} [CommRing S] [IsDomain S] [Algebra R S] (c : R) :
    (c • (1 : Module.End R M)).charpoly.aroots S = Module.finrank R M • {algebraMap R S c} := by
  rw [charpoly_smul_one, aroots_pow, aroots_X_sub_C]

end LinearMap
