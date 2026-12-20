/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
import TauCeti.LinearAlgebra.Charpoly.Finrank.One
import TauCeti.LinearAlgebra.Charpoly.MulLeft
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
import TauCeti.RepresentationTheory.CharacterTable.Fourier

/-!
# The characteristic polynomial of a group matrix

A function `f` on a finite group `G` with values in a commutative ring `k` gives the **group
matrix** `(f(x⁻¹ y))_{x, y}`. In the basis of the inverses of the group elements it is the matrix
of left multiplication by `a = ∑_g f(g) e_g` on the group algebra `k[G]`.

Let `k` be an algebraically closed field in which `|G|` is invertible, and `ρᵢ` a complete family
of irreducible representations of `G`. The Fourier transform `k[G] ≃ Π i, End(Vᵢ)`
(`TauCeti.fourierAlgEquiv`) carries left multiplication by `a` to left multiplication by
the blocks `ρᵢ(a) = ∑_g f(g) ρᵢ(g)`, and left multiplication on `End(Vᵢ)` is `dim Vᵢ` copies of the
action on `Vᵢ`. So the characteristic polynomial of the group matrix is the product of the
characteristic polynomials of the blocks, each to the power `dim Vᵢ`. This is Frobenius's
factorization of the group determinant, for the characteristic polynomial. For a class function
`f` the blocks are scalars, by Schur's lemma, and taking traces gives their values.

## Main results

* `TauCeti.charpoly_of_inv_mul_eq_charpoly_mulLeft`: the group matrix of `f` and left
  multiplication by `∑_g f(g) e_g` have the same characteristic polynomial.
* `TauCeti.charpoly_of_inv_mul`: the factorization over the irreducible representations.
* `TauCeti.ClassFunction.sum_smul_eq_smul_one`: a class function acts on an irreducible
  representation by a scalar.
* `TauCeti.ClassFunction.charpoly_of_inv_mul`: the factorization for a class function into powers
  of linear factors.

## References

See J.-P. Serre, *Linear Representations of Finite Groups* (1977), Sections 6.2 and 6.3, for the
decomposition of the group algebra and the action of its centre.
-/

public section

open Matrix Module Polynomial
open scoped MonoidAlgebra

namespace Representation

/-! ### The blocks of degree one -/

/-- The block of a representation of degree one with character `χ` has the single eigenvalue
`∑_{s ∈ S} χ(s)`. -/
theorem charpoly_sum_of_finrank_eq_one {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [Module.Free k V] [Module.Finite k V]
    (ρ : Representation k G V) (h : finrank k V = 1) (S : Finset G) :
    (∑ s ∈ S, ρ s).charpoly = X - C (∑ s ∈ S, ρ.character s) := by
  rw [LinearMap.charpoly_of_finrank_eq_one h, map_sum]
  simp only [Representation.character]

/-- The block of the trivial representation on `k` has the single eigenvalue `|S|`. -/
theorem charpoly_sum_trivial {k G : Type*} [CommRing k] [Monoid G] (S : Finset G) :
    (∑ s ∈ S, Representation.trivial k G k s).charpoly = X - C (S.card : k) := by
  nontriviality k
  rw [(Representation.trivial k G k).charpoly_sum_of_finrank_eq_one (finrank_self k)]
  have h (s : G) : (Representation.trivial k G k).character s = 1 := by
    have hid : Representation.trivial k G k s = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rw [Representation.character, hid, LinearMap.trace_id, finrank_self, Nat.cast_one]
  simp [h]

end Representation

namespace TauCeti

universe u v w

/-- The group matrix `(f(x⁻¹ y))` has the characteristic polynomial of left multiplication by
`∑_g f(g) e_g` on the group algebra: it is the matrix of that map in the basis of the inverses of
the group elements. -/
theorem charpoly_of_inv_mul_eq_charpoly_mulLeft {k : Type u} {G : Type v} [CommRing k] [Group G]
    [Fintype G] [DecidableEq G] (f : G → k) :
    (Matrix.of fun x y : G ↦ f (x⁻¹ * y)).charpoly =
      (LinearMap.mulLeft k (∑ g, MonoidAlgebra.single g (f g) : k[G])).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ ((MonoidAlgebra.basis G k).reindex (Equiv.inv G))]
  congr 1
  ext x y
  have hrepr (b : k[G]) (g : G) : (MonoidAlgebra.basis G k).repr b g = b.coeff g := by
    simp [MonoidAlgebra.basis]
  simp [LinearMap.toMatrix_apply, Finset.sum_mul, hrepr, Finsupp.single_apply,
    eq_mul_inv_iff_mul_eq]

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
  set a : k[G] := ∑ g, MonoidAlgebra.single g (f g) with ha
  let F := fourierAlgEquiv ρ hind hcard
  -- The Fourier transform carries left multiplication by `a` to that by its blocks.
  have h : F.toLinearEquiv.conj (LinearMap.mulLeft k a) =
      LinearMap.piMap fun i ↦ LinearMap.mulLeft k (∑ g, f g • ρ i g) := by
    refine LinearMap.ext fun T ↦ funext fun i ↦ ?_
    calc F (a * F.symm T) i = F a i * T i := by
          rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      _ = (∑ g, f g • ρ i g) * T i := by simp [F, ha]
  rw [charpoly_of_inv_mul_eq_charpoly_mulLeft, ← LinearEquiv.charpoly_conj F.toLinearEquiv, h,
    LinearMap.charpoly_piMap]
  simp only [LinearMap.charpoly_mulLeft]

end Complete

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G]

/-- **A class function acts on an irreducible representation by a scalar.** If the degree `d` of
the irreducible representation `ρ` is nonzero in `k`, the operator `∑_g f(g) ρ(g)` of a class
function `f` is the scalar `d⁻¹ ∑_g f(g) χ(g)`. -/
theorem sum_smul_eq_smul_one {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (hd : (finrank k V : k) ≠ 0)
    (f : ClassFunction k G) :
    ∑ g, f.val g • ρ g = ((finrank k V : k)⁻¹ * ∑ g, f.val g * ρ.character g) • 1 := by
  classical
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  let z := ofConjClassesCenter (toConjClasses f)
  have hz : ρ.asAlgebraHom (z : k[G]) = ∑ g, f.val g • ρ g := by
    simp [z, ρ.asAlgebraHom_eq_sum]
  have htr : ∑ g, f.val g * ρ.character g = Representation.centralCharacter ρ z * finrank k V := by
    rw [← Representation.trace_asAlgebraHom_center, hz]
    simp [Representation.character]
  rw [← hz, Representation.asAlgebraHom_center, htr, mul_comm, mul_inv_cancel_right₀ hd,
    Module.End.one_eq_id]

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
  rw [sum_smul_eq_smul_one (ρ i) hd f,
    LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ (by rw [sub_self]; exact .zero),
    ← pow_mul, sq]

end ClassFunction

end TauCeti
