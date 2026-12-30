/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.Algebra.MvPolynomial.Eval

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

/-- **The pullback of a polynomial function** along a map `φ` from `GL n k` to `GL m k` whose
matrix entries are polynomial functions is a polynomial function. -/
theorem comp_mem_polynomialFunctions {k : Type u} [CommSemiring k] {n m : ℕ}
    {f : GL (Fin m) k → k} (hf : f ∈ polynomialFunctions k m) {φ : GL (Fin n) k → GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈
      polynomialFunctions k n) :
    (fun g ↦ f (φ g)) ∈ polynomialFunctions k n := by
  obtain ⟨P, hP⟩ := mem_polynomialFunctions.mp hf
  simp only [hP]
  simpa only [MvPolynomial.aeval_eq_eval] using
    MvPolynomial.aeval_apply_mem_subalgebra P fun p ↦ hφ p.1 p.2

/-- **The pullback of a rational function** along a group homomorphism `φ` from `GL n k` to
`GL m k` whose matrix entries are rational functions is a rational function. -/
theorem comp_mem_rationalFunctions {k : Type u} [CommRing k] {n m : ℕ}
    {f : GL (Fin m) k → k} (hf : f ∈ rationalFunctions k m) {φ : GL (Fin n) k →* GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ rationalFunctions k n) :
    (fun g ↦ f (φ g)) ∈ rationalFunctions k n := by
  obtain ⟨P, d, hP⟩ := mem_rationalFunctions.mp hf
  -- the inverse of the denominator `det (φ g) ^ d` is `det (φ g⁻¹) ^ d`, and both this and the
  -- numerator are polynomials in rational functions
  have heval (Q : MvPolynomial (Fin m × Fin m) k) :
      (fun g ↦ MvPolynomial.eval (fun p ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) p.1 p.2) Q) ∈
        rationalFunctions k n := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      MvPolynomial.aeval_apply_mem_subalgebra Q fun p ↦ hφ p.1 p.2
  obtain ⟨D, hD⟩ := mem_polynomialFunctions.mp (det_mem_polynomialFunctions (k := k) (n := m))
  have hdet : (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k).det) ∈ rationalFunctions k n := by
    simpa only [hD] using heval D
  convert mul_mem (pow_mem (comp_inv_mem_rationalFunctions hdet) d) (heval P) using 1
  funext g
  have h : (φ g⁻¹ : _root_.Matrix (Fin m) (Fin m) k).det ^ d =
      ↑(_root_.Matrix.GeneralLinearGroup.det (φ g) ^ d)⁻¹ := by
    rw [← inv_pow, ← map_inv, ← map_inv, Units.val_pow_eq_pow_val,
      _root_.Matrix.GeneralLinearGroup.val_det_apply]
  rw [Pi.mul_apply, Pi.pow_apply, h, Units.eq_inv_mul_iff_mul_eq]
  exact hP (φ g)

end TauCeti.Matrix.GeneralLinearGroup
