/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
import TauCeti.LinearAlgebra.Charpoly.MulLeft
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.GroupMatrix
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.CharacterTable.Fourier

/-!
# The characteristic polynomial of a group matrix

A function `f` on a finite group `G` with values in a commutative ring `k` gives the **group
matrix** `(f(x⁻¹ y))_{x, y}`. In the basis of the inverses of the group elements it is the matrix
of left multiplication by `a = ∑_g f(g) e_g` on the group algebra `k[G]`
(`TauCeti.Matrix.charpoly_of_inv_mul_eq_charpoly_mulLeft`).

Let `k` be an algebraically closed field in which `|G|` is invertible, and `ρᵢ` a complete family
of irreducible representations of `G`. The Fourier transform `k[G] ≃ Π i, End(Vᵢ)`
(`TauCeti.fourierAlgEquiv`) carries left multiplication by `a` to left multiplication by
the blocks `ρᵢ(a) = ∑_g f(g) ρᵢ(g)`, and left multiplication on `End(Vᵢ)` is `dim Vᵢ` copies of the
action on `Vᵢ`. So the characteristic polynomial of the group matrix is the product of the
characteristic polynomials of the blocks, each to the power `dim Vᵢ`. This is Frobenius's
factorization of the group determinant, for the characteristic polynomial. For a class function
`f` the blocks are scalars, by Schur's lemma
(`Representation.sum_classFunction_smul_eq_smul_one`), and taking traces gives their values.

## Main results

* `TauCeti.charpoly_of_inv_mul`: the factorization over the irreducible representations.
* `TauCeti.ClassFunction.charpoly_of_inv_mul`: the factorization for a class function into powers
  of linear factors.

## References

See J.-P. Serre, *Linear Representations of Finite Groups* (1977), Sections 6.2 and 6.3, for the
decomposition of the group algebra and the action of its centre.
-/

public section

open Matrix Module Polynomial
open scoped MonoidAlgebra

namespace TauCeti

universe u v w

/-- Left multiplication on an algebra, as the value of the algebra homomorphism `Algebra.lmul` and
as `LinearMap.mulLeft`. -/
private theorem lmul_eq_mulLeft {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (a : A) :
    Algebra.lmul R A a = LinearMap.mulLeft R a := by
  ext x
  simp

section Complete

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G] [DecidableEq G]
  [Invertible (Nat.card G : k)] {ι : Type*} [Fintype ι] {V : ι → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

/-- **The factorization of a group matrix.** For a complete family of irreducible representations
`ρᵢ` of a finite group, the characteristic polynomial of the matrix `(f(x⁻¹ y))` is the product of
the characteristic polynomials of the blocks `∑_g f(g) ρᵢ(g)`, each to the power `dim Vᵢ`. -/
theorem charpoly_of_inv_mul (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f : G → k) :
    (Matrix.of fun x y : G ↦ f (x⁻¹ * y)).charpoly =
      ∏ i, (∑ g, f g • ρ i g).charpoly ^ finrank k (V i) := by
  let F := fourierAlgEquiv ρ hind hcard
  -- The Fourier transform carries left multiplication by `∑_g f(g) e_g` to that by the blocks.
  rw [Matrix.charpoly_of_inv_mul_eq_charpoly_mulLeft, ← LinearEquiv.charpoly_conj F.toLinearEquiv,
    AlgEquiv.linearEquivConj_mulLeft, ← lmul_eq_mulLeft, Algebra.charpoly_lmul_pi]
  simp only [lmul_eq_mulLeft, LinearMap.charpoly_mulLeft]
  simp [F]

end Complete

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G]

/-- **The factorization of the group matrix of a class function.** For a complete family of
irreducible representations `ρᵢ` of degrees `dᵢ` and characters `χᵢ`, the characteristic polynomial
of the matrix `(f(x⁻¹ y))` of a class function `f` is the product of the
`(X - dᵢ⁻¹ ∑_g f(g) χᵢ(g)) ^ dᵢ²`. -/
theorem charpoly_of_inv_mul [DecidableEq G] [Invertible (Nat.card G : k)] {ι : Type*} [Fintype ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f : ClassFunction k G) :
    (Matrix.of fun x y : G ↦ f.val (x⁻¹ * y)).charpoly =
      ∏ i, (X - C ((finrank k (V i) : k)⁻¹ * ∑ g, f.val g * (ρ i).character g)) ^
        finrank k (V i) ^ 2 := by
  have (i : ι) : FiniteDimensional k (V i) := (ρ i).asModuleEquiv.finiteDimensional
  rw [TauCeti.charpoly_of_inv_mul ρ hind hcard]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hd : (finrank k (V i) : k) ≠ 0 := by
    rw [← (ρ i).char_one]
    exact (ρ i).isUnit_char_one.ne_zero
  rw [(ρ i).sum_classFunction_smul_eq_smul_one hd f,
    LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ (by rw [sub_self]; exact .zero),
    ← pow_mul, sq]

end ClassFunction

end TauCeti
