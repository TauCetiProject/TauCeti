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

Let `φ` be a map from a type `X` to `GL m k`, and let `S` be a subalgebra of the functions `X → k`
that contains the matrix entries of `φ`. Then `f ∘ φ` lies in `S` for every polynomial function `f`
on `GL m k`: substitute the entries of `φ x` into the polynomial of `f`. The same holds for rational
functions, those with a power of the determinant as denominator, when `S` also contains the inverse
of `det (φ x)`.

For `X = GL n k` and `S` the polynomial or the rational functions, this says that these pull back
along maps with entries of the same kind. For rational functions the condition on the determinant is
automatic when `φ` is inversion or a group homomorphism: the inverse of `det (φ g)` is then
`det g`, respectively `det (φ g⁻¹)`.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.comp_mem_of_mem_polynomialFunctions`: the pullback of a
  polynomial function lies in every subalgebra containing the matrix entries of the map.
* `TauCeti.Matrix.GeneralLinearGroup.comp_mem_of_mem_rationalFunctions`: the pullback of a rational
  function lies in every subalgebra containing the matrix entries and the inverse determinant of the
  map.
* `TauCeti.Matrix.GeneralLinearGroup.comp_inv_mem_rationalFunctions`: the rational functions are
  stable under inversion `g ↦ g⁻¹`.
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

universe u v

/-- **The pullback of a polynomial function** along a map `φ : X → GL m k` lies in every subalgebra
of the functions `X → k` that contains the matrix entries of `φ`. -/
theorem comp_mem_of_mem_polynomialFunctions {k : Type u} [CommSemiring k] {m : ℕ} {X : Type v}
    {S : Subalgebra k (X → k)} {f : GL (Fin m) k → k} (hf : f ∈ polynomialFunctions k m)
    {φ : X → GL (Fin m) k}
    (hφ : ∀ i j, (fun x ↦ (φ x : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ S) :
    (fun x ↦ f (φ x)) ∈ S := by
  obtain ⟨P, hP⟩ := mem_polynomialFunctions.mp hf
  simp only [hP]
  simpa only [MvPolynomial.aeval_eq_eval] using
    MvPolynomial.aeval_apply_mem_subalgebra P fun p ↦ hφ p.1 p.2

section CommRing

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- **The pullback of a rational function** along a map `φ : X → GL m k` lies in every subalgebra of
the functions `X → k` that contains the matrix entries and the inverse determinant of `φ`. If
`det h ^ d * f h = P(h)`, then `f (φ x) = (det (φ x))⁻¹ ^ d * P(φ x)`. -/
theorem comp_mem_of_mem_rationalFunctions {X : Type v} {S : Subalgebra k (X → k)}
    {f : GL (Fin m) k → k} (hf : f ∈ rationalFunctions k m) {φ : X → GL (Fin m) k}
    (hφ : ∀ i j, (fun x ↦ (φ x : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ S)
    (hdet : (fun x ↦ (((_root_.Matrix.GeneralLinearGroup.det (φ x))⁻¹ : kˣ) : k)) ∈ S) :
    (fun x ↦ f (φ x)) ∈ S := by
  obtain ⟨P, d, hP⟩ := mem_rationalFunctions.mp hf
  convert mul_mem (pow_mem hdet d)
    (comp_mem_of_mem_polynomialFunctions (mem_polynomialFunctions.mpr ⟨P, fun _ ↦ rfl⟩) hφ) using 1
  funext x
  rw [Pi.mul_apply, Pi.pow_apply, ← Units.val_pow_eq_pow_val, inv_pow, Units.eq_inv_mul_iff_mul_eq]
  exact hP (φ x)

/-- **Rational functions are stable under inversion**: if `f` is a rational function on `GL n k`,
so is `g ↦ f g⁻¹`. The entries of `g⁻¹` are rational functions of `g`
(`TauCeti.Matrix.GeneralLinearGroup.entry_inv_mem_rationalFunctions`), and the inverse of its
determinant is `det g`. -/
theorem comp_inv_mem_rationalFunctions {f : GL (Fin n) k → k} (hf : f ∈ rationalFunctions k n) :
    (fun g ↦ f g⁻¹) ∈ rationalFunctions k n :=
  comp_mem_of_mem_rationalFunctions hf entry_inv_mem_rationalFunctions <| by
    simpa using polynomialFunctions_le_rationalFunctions (det_mem_polynomialFunctions (k := k))

/-- **The pullback of a rational function** along a group homomorphism `φ` from `GL n k` to
`GL m k` whose matrix entries are rational functions is a rational function. -/
theorem comp_mem_rationalFunctions {f : GL (Fin m) k → k} (hf : f ∈ rationalFunctions k m)
    {φ : GL (Fin n) k →* GL (Fin m) k}
    (hφ : ∀ i j, (fun g ↦ (φ g : _root_.Matrix (Fin m) (Fin m) k) i j) ∈ rationalFunctions k n) :
    (fun g ↦ f (φ g)) ∈ rationalFunctions k n := by
  refine comp_mem_of_mem_rationalFunctions hf hφ ?_
  -- the inverse of `det (φ g)` is `det (φ g⁻¹)`
  simpa only [map_inv, ← _root_.Matrix.GeneralLinearGroup.val_det_apply] using
    comp_inv_mem_rationalFunctions
      (comp_mem_of_mem_polynomialFunctions det_mem_polynomialFunctions hφ)

end CommRing

end TauCeti.Matrix.GeneralLinearGroup
