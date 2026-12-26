/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.LinearAlgebra.FreeAlgebra.TotalDegree
import TauCeti.RingTheory.PolynomialIdentity.Minimality
import TauCeti.RingTheory.PolynomialIdentity.Multilinearization
import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial

/-!
# Signs and coefficients in polynomial identities

Inverting the permutations in the standard polynomial preserves the sum, but dropping
their signs can destroy an identity. The coefficient ring also matters. Doubling a
letter over the integers gives a polynomial of degree one that vanishes on `2 × 2` matrices
over the field of two elements. Over that field the polynomial itself vanishes,
whereas `x² - x` is a nonzero identity of the field.

Multilinearizing `x² - x` along the word `x x` gives `x₀ x₁ + x₁ x₀`, again an identity of the
field, and multilinearizing `x y - y x` along `x y` gives the standard polynomial `S₂`.
Multilinearizing along a word of maximal length ignores the shorter words: `x y + z` gives `x₀ x₁`,
of the same degree.

The least degree of a nonzero identity of the `n × n` matrices over a nontrivial commutative ring is
`2n`, the degree of the standard polynomial `S_{2n}`. Over a field with `p` elements, viewed as its
`1 × 1` matrices, the identity `x^p - x` has degree `p ≥ 2`. The bound needs the coefficients to act
faithfully: the doubled letter over the integers, an identity of `2 × 2` matrices over the field of
two elements, has degree one.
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

-- The word `x x` of the identity `x² - x` gives `x₀ x₁ + x₁ x₀`.
example (R : Type*) [CommRing R] :
    (multilinearPolynomial fun σ : Perm (Fin 2) => (basisFreeMonoid R X).repr
      (ι R x ^ 2 - ι R x) (FreeMonoid.ofList (List.ofFn (![x, x] ∘ σ)))) =
      ι R 0 * ι R 1 + ι R 1 * ι R 0 := by
  classical
  rw [multilinearPolynomial_fin_two,
    show ι R x ^ 2 = basisFreeMonoid R X (FreeMonoid.ofList [x, x]) by simp [sq],
    show ι R x = basisFreeMonoid R X (FreeMonoid.ofList [x]) by simp]
  simp only [map_sub, Module.Basis.repr_self, sub_apply, Finsupp.single_apply, FreeMonoid.ext_iff]
  simp

-- By multilinearization, this polynomial is again an identity of the field with two elements.
example : (multilinearPolynomial fun σ : Perm (Fin 2) => (basisFreeMonoid (ZMod 2) X).repr
    (ι (ZMod 2) x ^ 2 - ι (ZMod 2) x)
      (FreeMonoid.ofList (List.ofFn (![x, x] ∘ σ)))).IsPolynomialIdentity (ZMod 2) := by
  refine IsPolynomialIdentity.multilinearPolynomial
    (isPolynomialIdentity_iff.mpr fun a => by simp [ZMod.pow_card]) ?_ _
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  simp

-- The word `x y` of the commutator gives the standard polynomial `S₂`.
example (R : Type*) [CommRing R] (hxy : x ≠ y) :
    (multilinearPolynomial fun σ : Perm (Fin 2) => (basisFreeMonoid R X).repr
      (ι R x * ι R y - ι R y * ι R x) (FreeMonoid.ofList (List.ofFn (![x, y] ∘ σ)))) =
      standardPolynomial R 2 := by
  classical
  rw [multilinearPolynomial_fin_two, standardPolynomial_two,
    show ι R x * ι R y = basisFreeMonoid R X (FreeMonoid.ofList [x, y]) by simp,
    show ι R y * ι R x = basisFreeMonoid R X (FreeMonoid.ofList [y, x]) by simp]
  simp only [map_sub, Module.Basis.repr_self, sub_apply, Finsupp.single_apply, FreeMonoid.ext_iff]
  simp [hxy, hxy.symm, sub_eq_add_neg]

-- The shorter word `z` does not contribute, and the degree is kept.
example (R : Type*) [CommRing R] (hxy : x ≠ y) :
    (multilinearPolynomial fun σ : Perm (Fin 2) => (basisFreeMonoid R X).repr
      (ι R x * ι R y + ι R z) (FreeMonoid.ofList (List.ofFn (![x, y] ∘ σ)))) =
      ι R 0 * ι R 1 := by
  classical
  rw [multilinearPolynomial_fin_two,
    show ι R x * ι R y = basisFreeMonoid R X (FreeMonoid.ofList [x, y]) by simp,
    show ι R z = basisFreeMonoid R X (FreeMonoid.ofList [z]) by simp]
  simp only [map_add, Module.Basis.repr_self, add_apply, Finsupp.single_apply, FreeMonoid.ext_iff]
  simp [hxy]

-- The least degree of a nonzero identity of the `n × n` matrices is `2n`.
example (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    IsLeast {d | ∃ f : FreeAlgebra R (Fin (2 * n)), f ≠ 0 ∧ f.totalDegree = d ∧
      f.IsPolynomialIdentity (Matrix (Fin n) (Fin n) R)} (2 * n) := by
  constructor
  · have hsign : (fun σ : Perm (Fin (2 * n)) => ((Perm.sign σ : ℤ) : R)) ≠ 0 :=
      fun h => by simpa using congrFun h 1
    refine ⟨standardPolynomial R (2 * n), ?_, ?_, by simp⟩ <;>
      rw [standardPolynomial_eq_multilinearPolynomial]
    · exact multilinearPolynomial_eq_zero_iff.not.mpr hsign
    · exact totalDegree_multilinearPolynomial hsign
  · rintro _ ⟨f, hf, rfl, h⟩
    by_contra! hd
    exact not_isPolynomialIdentity_of_totalDegree_lt hf (by simpa using hd) h

-- Over the field with two elements, `S₄` is an identity of the `2 × 2` matrices.
example :
    (standardPolynomial (ZMod 2) 4).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  simp

-- No nonzero polynomial of degree at most three is, although the field is finite.
example {f : FreeAlgebra (ZMod 2) X} (hf : f ≠ 0) (hd : f.totalDegree ≤ 3) :
    ¬ f.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  not_isPolynomialIdentity_of_totalDegree_lt hf (by simpa using Nat.lt_succ_of_le hd)

-- The identity `x^p - x` of the field with `p` elements respects the bound `2` for `n = 1`.
example (p : ℕ) [Fact p.Prime] :
    (ι (ZMod p) x ^ p - ι (ZMod p) x).IsPolynomialIdentity (Matrix (Fin 1) (Fin 1) (ZMod p)) ∧
      (ι (ZMod p) x ^ p - ι (ZMod p) x).totalDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  constructor
  · let e : Matrix (Fin 1) (Fin 1) (ZMod p) ≃ₐ[ZMod p] ZMod p := Matrix.uniqueAlgEquiv
    refine isPolynomialIdentity_iff.mpr fun a => e.injective ?_
    rw [map_sub, map_pow, lift_ι_apply, map_sub, map_pow, ZMod.pow_card, sub_self, map_zero]
  · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simpa using hp)]
    simp
