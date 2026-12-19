/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow

/-!
# Characteristic polynomial of a matrix conjugate to its own power

Let `A` and `S` be invertible `n × n` matrices over a reduced commutative ring `R` with
`A * S = S ^ q * A`. Then the characteristic polynomial of `S ^ (q ^ n! - 1)` is `(X - 1) ^ n`,
and `(S ^ (q ^ n! - 1) - 1) ^ n = 0`. At a field with algebraically closed extension, the
eigenvalues of `S` are permuted by `y ↦ y ^ q`, so each of them satisfies `μ ^ (q ^ i - 1) = 1`
for some `i ≤ n`, and `i` divides `n!`. A reduced ring embeds in the product of the algebraic
closures of the residue fields of its primes, so the identity of characteristic polynomials
passes from these fields to `R`. The nilpotence statement is then the Cayley–Hamilton theorem.

This is the linear algebra behind the statement that, for a tame inertia generator `τ` and a
Frobenius element `φ` with `φ τ φ⁻¹ = τ ^ q`, a sufficiently divisible power of `τ` acts
unipotently, uniformly over the base.

## Main results

* `Matrix.charpoly_pow_eq_of_pow_eq_one`: over an algebraically closed field, `S ^ M` has
  characteristic polynomial `(X - 1) ^ n` if each eigenvalue `μ` of `S` satisfies `μ ^ M = 1`.
* `Matrix.pow_eq_one_of_isRoot_charpoly`: each eigenvalue `μ` of `S` satisfies
  `μ ^ (q ^ n! - 1) = 1`, over an algebraically closed field.
* `Matrix.charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul`: the characteristic polynomial of
  `S ^ (q ^ n! - 1)` is `(X - 1) ^ n`.
* `Matrix.pow_sub_one_pow_card_eq_zero_of_mul_eq_pow_mul`: `(S ^ (q ^ n! - 1) - 1) ^ n = 0`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field, if every root of `S.charpoly` is a root of unity of order
dividing `M`, then `(S ^ M).charpoly = (X - 1) ^ card n`. -/
theorem charpoly_pow_eq_of_pow_eq_one {K : Type*} [Field K] [IsAlgClosed K]
    (S : Matrix n n K) (M : ℕ) (hM : ∀ μ : K, S.charpoly.IsRoot μ → μ ^ M = 1) :
    (S ^ M).charpoly = (X - 1) ^ Fintype.card n := by
  rcases M.eq_zero_or_pos with rfl | hpos
  · simp [charpoly_one]
  have hroots : ∀ r ∈ (S ^ M).charpoly.roots, r = 1 := by
    intro r hr
    have hr' : r ∈ spectrum K (S ^ M) :=
      mem_spectrum_iff_isRoot_charpoly.mpr ((mem_roots (charpoly_monic _).ne_zero).mp hr)
    rw [spectrum.map_pow_of_pos S hpos] at hr'
    obtain ⟨μ, hμ, rfl⟩ := hr'
    exact hM μ (mem_spectrum_iff_isRoot_charpoly.mp hμ)
  have hsp := IsAlgClosed.splits (S ^ M).charpoly
  have hcard : Multiset.card (S ^ M).charpoly.roots = Fintype.card n := by
    rw [splits_iff_card_roots.mp hsp, charpoly_natDegree_eq_dim]
  calc (S ^ M).charpoly
      = ((S ^ M).charpoly.roots.map (X - C ·)).prod :=
        hsp.eq_prod_roots_of_monic (charpoly_monic _)
    _ = (X - 1) ^ Fintype.card n := by
        rw [Multiset.eq_replicate_card.mpr hroots, hcard]
        simp

/-- Over a field, a root `μ` of the characteristic polynomial of `S`
satisfies `μ ^ (q ^ n! - 1) = 1`, when `A * S = S ^ q * A` with `A` and `S` invertible. -/
theorem pow_eq_one_of_isRoot_charpoly {K : Type*} [Field K]
    {A S : Matrix n n K} {q : ℕ} (hA : IsUnit A) (hS : IsUnit S) (hAS : A * S = S ^ q * A)
    {μ : K} (hμ : S.charpoly.IsRoot μ) :
    μ ^ (q ^ Nat.factorial (Fintype.card n) - 1) = 1 := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨B, hBU, hUB⟩ : ∃ B : Matrix n n K, B * (u : Matrix n n K) = 1 ∧
      (u : Matrix n n K) * B = 1 :=
    ⟨((u⁻¹ : (Matrix n n K)ˣ) : Matrix n n K), u.inv_mul, u.mul_inv⟩
  have hBunit : IsUnit B := ⟨⟨B, (u : Matrix n n K), hBU, hUB⟩, rfl⟩
  -- Multiply `hAS` by `B` on both sides.
  have hSB : S * B = B * S ^ q := by
    calc S * B = (B * (u : Matrix n n K)) * S * B := by rw [hBU, one_mul]
      _ = B * ((u : Matrix n n K) * S) * B := by simp only [mul_assoc]
      _ = B * (S ^ q * (u : Matrix n n K)) * B := by rw [hAS]
      _ = B * S ^ q * ((u : Matrix n n K) * B) := by simp only [mul_assoc]
      _ = B * S ^ q := by rw [hUB, mul_one]
  let e := toLinAlgEquiv' (R := K) (n := n)
  have hTF : e S * e B = e B * e S ^ q := by
    have h := congrArg e hSB
    simpa only [map_mul, map_pow] using h
  have hF : Function.Injective (e B) :=
    ((Module.End.isUnit_iff _).mp (hBunit.map e)).injective
  have hSinj : Function.Injective (e S) := ((Module.End.isUnit_iff _).mp (hS.map e)).injective
  have hμ' : Module.End.HasEigenvalue (e S) μ := by
    have heS : e S = S.mulVecLin := LinearMap.ext fun v ↦ by simp [e]
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, heS, charpoly_mulVecLin]
  have hμ₀ : μ ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hμ'.exists_hasEigenvector
    have hv0 : e S v = 0 := by rw [hv.apply_eq_smul, h0, zero_smul]
    exact hv.2 (hSinj (by rw [hv0, map_zero]))
  obtain ⟨i, hi, hμi⟩ := hμ'.exists_pow_pow_sub_one_eq_one_of_mul_eq_mul_pow hTF hF hμ₀
  rw [Finset.mem_Icc, Module.finrank_fintype_fun_eq_card] at hi
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hi.1 hi.2
  -- `q ^ i - 1` divides `q ^ n! - 1` because `i` divides `n!`.
  obtain ⟨m, hm⟩ : q ^ i - 1 ∣ q ^ Nat.factorial (Fintype.card n) - 1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ i) 1 k
  rw [hm, pow_mul, hμi, one_pow]

/-- **A uniform unipotent power over a reduced base.** Let `R` be a reduced commutative ring and
`A`, `S` invertible `n × n` matrices over `R` with `A * S = S ^ q * A`. Then the characteristic
polynomial of `S ^ (q ^ n! - 1)` is `(X - 1) ^ n`. -/
theorem charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul {R : Type*} [CommRing R] [IsReduced R]
    {A S : Matrix n n R} {q : ℕ} (hA : IsUnit A) (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    (S ^ (q ^ Nat.factorial (Fintype.card n) - 1)).charpoly = (X - 1) ^ Fintype.card n := by
  rw [← sub_eq_zero]
  ext k
  rw [coeff_zero]
  -- A nilpotent element lies in every prime, so it suffices to see that the coefficient
  -- vanishes in the algebraic closure of the residue field of each prime `p`.
  refine isNilpotent_iff_eq_zero.mp (nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_)
  have : p.IsPrime := hp
  let f : R →+* AlgebraicClosure (FractionRing (R ⧸ p)) :=
    (algebraMap (FractionRing (R ⧸ p)) (AlgebraicClosure (FractionRing (R ⧸ p)))).comp
      ((algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p))
  have hchar := (charpoly_pow_eq_of_pow_eq_one (f.mapMatrix S) _
    fun μ hμ ↦ pow_eq_one_of_isRoot_charpoly (A := f.mapMatrix A) (q := q) (hA.map f.mapMatrix)
      (hS.map f.mapMatrix) (by rw [← map_mul, ← map_pow, ← map_mul, hAS]) hμ)
  have h1 : (S ^ (q ^ Nat.factorial (Fintype.card n) - 1)).charpoly.map f =
      (X - 1) ^ Fintype.card n := by
    rw [← charpoly_map, ← RingHom.mapMatrix_apply, map_pow]
    exact hchar
  have hmap : ((S ^ (q ^ Nat.factorial (Fintype.card n) - 1)).charpoly -
      (X - 1) ^ Fintype.card n).map f = 0 := by
    rw [Polynomial.map_sub, h1, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, sub_self]
  have hc : f (((S ^ (q ^ Nat.factorial (Fintype.card n) - 1)).charpoly -
      (X - 1) ^ Fintype.card n).coeff k) = 0 := by
    rw [← Polynomial.coeff_map, hmap, coeff_zero]
  -- `f` has kernel `p`: both `algebraMap` maps are injective.
  have hker : RingHom.ker f = p :=
    (RingHom.ker_comp_of_injective _ (algebraMap (FractionRing (R ⧸ p))
      (AlgebraicClosure (FractionRing (R ⧸ p)))).injective).trans
      ((RingHom.ker_comp_of_injective _
        (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p)))).trans Ideal.mk_ker)
  exact hker.le (RingHom.mem_ker.mpr hc)

/-- **Nilpotence of a uniform power.** Under the hypotheses of
`Matrix.charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul`, the matrix `S ^ (q ^ n! - 1) - 1` is
nilpotent of order at most `n`: `(S ^ (q ^ n! - 1) - 1) ^ n = 0`. -/
theorem pow_sub_one_pow_card_eq_zero_of_mul_eq_pow_mul {R : Type*} [CommRing R] [IsReduced R]
    {A S : Matrix n n R} {q : ℕ} (hA : IsUnit A) (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    (S ^ (q ^ Nat.factorial (Fintype.card n) - 1) - 1) ^ Fintype.card n = 0 := by
  have h := aeval_self_charpoly (S ^ (q ^ Nat.factorial (Fintype.card n) - 1))
  rwa [charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul hA hS hAS, map_pow, map_sub, aeval_X,
    map_one] at h

end Matrix
