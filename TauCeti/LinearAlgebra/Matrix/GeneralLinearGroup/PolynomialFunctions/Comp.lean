/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic

/-!
# Pulling back polynomial and rational functions on `GL n`

Let `φ` be a map from `GL n k` to `GL m k` whose matrix entries are polynomial functions of the
entries of `g`. Then `f ∘ φ` is a polynomial function on `GL n k` for every polynomial function
`f` on `GL m k`: substitute the entries of `φ g` into the polynomial of `f`. The same holds with
rational functions, those with a power of `det g` as denominator, when `φ` is a group homomorphism.
There the determinant `det (φ g)` appears in the denominator, and its inverse is
`det (φ g⁻¹)`, a polynomial in the entries of `φ g⁻¹`.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.comp_mem_polynomialFunctions`: the pullback of a polynomial
  function along a map with polynomial entries is polynomial.
* `TauCeti.Matrix.GeneralLinearGroup.comp_mem_rationalFunctions`: the pullback of a rational
  function along a homomorphism with rational entries is rational.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, p. 446.
* The substitution argument is adapted from `EnumerativeCombinatorics.isPolynomialRep_comp` in
  `EnumerativeCombinatorics/GLRepresentation/Composition.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0, by Colin Defant), which treats polynomial
  representations over `ℂ`.
-/

public section

namespace TauCeti.Matrix.GeneralLinearGroup

universe u

/-- If the matrix entries of `φ g` lie in a subalgebra of the functions on `GL n k`, then so does
every polynomial in them. -/
private theorem eval_entries_mem {k : Type u} [CommSemiring k] {n m : ℕ}
    {A : Subalgebra k (GL (Fin n) k → k)} {φ : GL (Fin n) k → GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ A)
    (P : MvPolynomial (Fin m × Fin m) k) :
    (fun g ↦ MvPolynomial.eval
      (fun p ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) p.1 p.2) P) ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact A.algebraMap_mem a
  | add P Q hP hQ =>
    simp only [map_add]
    exact add_mem hP hQ
  | mul_X P p hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact mul_mem hP (hφ p.1 p.2)

/-- **The pullback of a polynomial function** along a map `φ` from `GL n k` to `GL m k` whose
matrix entries are polynomial functions is a polynomial function. -/
theorem comp_mem_polynomialFunctions {k : Type u} [CommSemiring k] {n m : ℕ}
    {f : GL (Fin m) k → k} (hf : f ∈ polynomialFunctions k m) {φ : GL (Fin n) k → GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈
      polynomialFunctions k n) :
    (fun g ↦ f (φ g)) ∈ polynomialFunctions k n := by
  obtain ⟨P, hP⟩ := mem_polynomialFunctions.mp hf
  simp only [hP]
  exact eval_entries_mem hφ P

/-- **The pullback of a rational function** along a group homomorphism `φ` from `GL n k` to
`GL m k` whose matrix entries are rational functions is a rational function. -/
theorem comp_mem_rationalFunctions {k : Type u} [CommRing k] {n m : ℕ}
    {f : GL (Fin m) k → k} (hf : f ∈ rationalFunctions k m) {φ : GL (Fin n) k →* GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ rationalFunctions k n) :
    (fun g ↦ f (φ g)) ∈ rationalFunctions k n := by
  obtain ⟨P, d, hP⟩ := mem_rationalFunctions.mp hf
  -- the inverse of the denominator `det (φ g) ^ d` is `det (φ g⁻¹) ^ d`, and both this and the
  -- numerator are polynomials in rational functions
  obtain ⟨D, hD⟩ := mem_polynomialFunctions.mp (det_mem_polynomialFunctions (k := k) (n := m))
  have hdet : (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k).det) ∈ rationalFunctions k n := by
    simp only [hD]
    exact eval_entries_mem hφ D
  have hnum := eval_entries_mem hφ P
  have hfun : (fun g ↦ f (φ g)) =
      (fun g ↦ (φ g⁻¹ : _root_.Matrix (Fin m) (Fin m) k).det) ^ d *
        fun g ↦ MvPolynomial.eval
          (fun p ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) p.1 p.2) P := by
    funext g
    have h1 : (φ g⁻¹ : _root_.Matrix (Fin m) (Fin m) k).det *
        (φ g : _root_.Matrix (Fin m) (Fin m) k).det = 1 := by
      rw [← _root_.Matrix.det_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, _root_.Matrix.det_one]
    rw [Pi.mul_apply, Pi.pow_apply, ← hP, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
  rw [hfun]
  exact mul_mem (pow_mem (comp_inv_mem_rationalFunctions hdet) d) hnum

end TauCeti.Matrix.GeneralLinearGroup
