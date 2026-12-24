/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.LinearAlgebra.FreeAlgebra.TotalDegree
import TauCeti.RingTheory.PolynomialIdentity.Multilinearization
import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial

/-!
# Signs and coefficients in polynomial identities

Inverting the permutations in the standard polynomial preserves the sum, but dropping
their signs can destroy an identity. The coefficient ring also matters. Doubling a
letter over the integers gives a polynomial of degree one that vanishes on `2 × 2` matrices
over the field of two elements. Over that field the polynomial itself vanishes,
whereas `x² - x` is a nonzero identity of the field.

Multilinearization turns `x² - x` into the multilinear identity `y₀ y₁ + y₁ y₀` of the same
degree, and it fixes the polynomials that are already multilinear.
-/

open Equiv FreeAlgebra TauCeti

-- Inversion permutes the words and preserves the signs.
example (R : Type*) [CommRing R] (k : ℕ) :
    (∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) • (List.ofFn fun i => ι R (σ⁻¹ i)).prod) =
      standardPolynomial R k := by
  rw [standardPolynomial_def]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by simp [Perm.sign_inv]

-- Without signs the two words both evaluate to one.
example : lift ℤ (fun _ : Fin 2 => (1 : ℤ)) (ι ℤ 0 * ι ℤ 1 + ι ℤ 1 * ι ℤ 0) = 2 ∧
    (2 : ℤ) ≠ 0 := by
  simp

variable {X : Type*} (x y z : X)

example : ((2 : ℤ) • ι ℤ x).totalDegree = 1 ∧ (2 : ℤ) • ι ℤ x ≠ 0 := by
  rw [and_iff_left_of_imp fun hd => ne_zero_of_totalDegree_ne_zero (hd.trans_ne one_ne_zero)]
  -- Turn the integer multiple into scaling by a coefficient, as the degree lemmas expect.
  rw [zsmul_eq_mul, ← eq_intCast (algebraMap ℤ (FreeAlgebra ℤ X)), ← Algebra.smul_def]
  exact totalDegree_smul_ι (by simp) x

example : ((2 : ℤ) • ι ℤ x).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine isPolynomialIdentity_iff.mpr fun a => ?_
  rw [map_zsmul, CharTwo.two_zsmul]

example : (2 : ℕ) • ι (ZMod 2) x = 0 :=
  CharTwo.two_nsmul _

example : (ι (ZMod 2) x ^ 2 - ι (ZMod 2) x).IsPolynomialIdentity (ZMod 2) := by
  refine isPolynomialIdentity_iff.mpr fun a => ?_
  rw [map_sub, map_pow, lift_ι_apply, ZMod.pow_card, sub_self]

example (R : Type*) [CommRing R] [Nontrivial R] :
    (ι R x ^ 2 - ι R x).totalDegree = 2 ∧ ι R x ^ 2 - ι R x ≠ 0 := by
  rw [and_iff_left_of_imp fun hd => ne_zero_of_totalDegree_ne_zero (hd.trans_ne two_ne_zero)]
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  simp

example (R : Type*) [CommSemiring R] [Nontrivial R] :
    (ι R x * ι R y + ι R z).totalDegree = 2 := by
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  simp

-- In characteristic two the quadratic term disappears before the degree is taken.
example : (2 : ℕ) • (ι (ZMod 2) x * ι (ZMod 2) y) + ι (ZMod 2) z = ι (ZMod 2) z ∧
    ((2 : ℕ) • (ι (ZMod 2) x * ι (ZMod 2) y) + ι (ZMod 2) z).totalDegree = 1 := by
  rw [CharTwo.two_nsmul]
  simp

-- Multilinearizing `x² - x` along the word `x x` gives `y₀ y₁ + y₁ y₀`.
example : (multilinearPolynomial fun _ : Perm (Fin 2) => (1 : ZMod 2)).IsPolynomialIdentity
    (ZMod 2) := by
  have hf : (ι (ZMod 2) () ^ 2 - ι (ZMod 2) ()).IsPolynomialIdentity (ZMod 2) :=
    isPolynomialIdentity_iff.mpr fun a => by
      rw [map_sub, map_pow, lift_ι_apply, ZMod.pow_card, sub_self]
  have hdeg : (ι (ZMod 2) () ^ 2 - ι (ZMod 2) ()).totalDegree ≤ 2 :=
    (totalDegree_sub_le _ _).trans (by simp)
  have hsq : ι (ZMod 2) () ^ 2 = basisFreeMonoid (ZMod 2) Unit (FreeMonoid.ofList [(), ()]) := by
    simp [pow_two]
  have hι : ι (ZMod 2) () = basisFreeMonoid (ZMod 2) Unit (FreeMonoid.ofList [()]) := by simp
  convert hf.multilinearPolynomial_repr hdeg fun _ => () using 3 with π
  rw [hsq, hι, map_sub, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Function.comp_def]

-- A multilinear polynomial, such as `x₀ x₁ - x₁ x₀`, is its own multilinearization.
example (R : Type*) [CommRing R] (d : ℕ) (α : Perm (Fin d) → R) :
    (multilinearPolynomial fun π : Perm (Fin d) => (basisFreeMonoid R (Fin d)).repr
      (multilinearPolynomial α) (FreeMonoid.ofList (List.ofFn (id ∘ π)))) =
      multilinearPolynomial α := by
  simp only [Function.id_comp, basisFreeMonoid_repr_multilinearPolynomial]
