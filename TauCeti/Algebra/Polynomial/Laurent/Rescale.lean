/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Homomorphisms of Laurent polynomials whose values at `T` are proportional

Let `φ` and `ψ` be algebra homomorphisms out of `R[T;T⁻¹]` with `φ(T) = c ψ(T)` for a unit `c` of
`R`. Then `φ` is `ψ` after the rescaling `T ↦ c T`, `LaurentPolynomial.rescale R c`. For `c = -1`
this holds for ring homomorphisms out of `ℤ[T;T⁻¹]`.

## Main results

* `LaurentPolynomial.rescale_neg_one_T`: `T ↦ -T` multiplies `Tⁿ` by the sign `(-1)ⁿ`.
* `LaurentPolynomial.algHom_rescale_of_map_T_eq_smul`,
  `LaurentPolynomial.map_rescale_neg_one_of_map_T_eq_neg`: the comparison of two homomorphisms.
-/

public section

open TauCeti

namespace LaurentPolynomial

/-- The substitution `T ↦ -T` sends `Tⁿ` to `(-1)ⁿ Tⁿ`, with the sign as an integer. -/
theorem rescale_neg_one_T {R : Type*} [CommRing R] (n : ℤ) :
    rescale R (-1) (T n) = (n.negOnePow : ℤ) • T n := by
  rw [rescale_T]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_zpow, one_zpow, Int.negOnePow_even n hn, Units.val_one, Units.val_one, map_one,
      one_mul, one_smul]
  · rw [hn.neg_zpow, one_zpow, Int.negOnePow_odd n hn, Units.val_neg, Units.val_neg, Units.val_one,
      Units.val_one, map_neg, map_one, neg_one_mul, neg_one_smul]

/-- Two algebra homomorphisms out of `R[T;T⁻¹]` whose values at `T` differ by a unit `c` of `R`
differ by the rescaling `T ↦ c T`. -/
theorem algHom_rescale_of_map_T_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {φ ψ : R[T;T⁻¹] →ₐ[R] A} {c : Rˣ} (h : φ (T 1) = (c : R) • ψ (T 1)) (a : R[T;T⁻¹]) :
    φ a = ψ (rescale R c a) := by
  let u : Aˣ := Units.map (φ : R[T;T⁻¹] →* A) (isUnit_T (R := R) 1).unit
  have h1 := DFunLike.congr_fun (laurentEval_unique (R := R) u φ rfl) a
  have h2 := DFunLike.congr_fun (laurentEval_unique (R := R) u (ψ.comp (rescale R c)) (by
    change ψ (rescale R c (T 1)) = φ (T 1)
    rw [rescale_T, zpow_one, ← smul_eq_C_mul, map_smul, h])) a
  exact h1.trans h2.symm

/-- Two ring homomorphisms out of `ℤ[T;T⁻¹]` whose values at `T` differ by a sign differ by the
substitution `T ↦ -T`. -/
theorem map_rescale_neg_one_of_map_T_eq_neg {A : Type*} [Ring A] {φ ψ : ℤ[T;T⁻¹] →+* A}
    (h : φ (T 1) = -ψ (T 1)) (a : ℤ[T;T⁻¹]) : φ a = ψ (rescale ℤ (-1) a) :=
  algHom_rescale_of_map_T_eq_smul (φ := φ.toIntAlgHom) (ψ := ψ.toIntAlgHom) (c := -1)
    (by rw [Units.val_neg, Units.val_one, neg_one_smul]; exact h) a

end LaurentPolynomial
