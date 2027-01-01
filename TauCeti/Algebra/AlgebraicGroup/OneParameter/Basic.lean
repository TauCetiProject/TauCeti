/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Uniqueness of polynomial one-parameter subgroups

Over a ring without additive torsion (for example a `ℚ`-algebra), a polynomial
one-parameter submonoid of an affine monoid is determined by its value at parameter one.
Indeed, its values at positive natural-number parameters are powers of that point, and polynomial
functions agreeing at these parameters agree identically. The conclusion is equality of
coordinate maps, not just agreement on rational points, so it also identifies their evaluations
in arbitrary, possibly nonreduced, algebras.

A homomorphism from the additive group `𝔾ₐ`, written as a bialgebra homomorphism
`H →ₐc[R] SymmetricAlgebra R R`, is such a one-parameter submonoid, so the same uniqueness holds
for it (`BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq`). Over an arbitrary commutative
semiring it is determined by its value at the coordinate `X`, a parameter in `R[X]`
(`BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_X_eq`).

The additive parameter law is stated on base-valued points. No finite-type, smoothness or
connectedness hypothesis on the affine monoid is needed. Absence of additive torsion is what
makes the polynomial identity argument work.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §17.
-/

public section

open Polynomial WithConv

namespace AlgHom

variable {R H : Type*} [CommRing R] [Semiring H] [Bialgebra R H]

/-- A polynomial curve satisfying the additive parameter law evaluates at a positive natural
number to the corresponding power of its value at one. -/
theorem aeval_natCast_add_one_comp_of_add (γ : H →ₐ[R] R[X])
    (hγ : ∀ s t : R, toConv ((aeval (s + t)).comp γ) =
      toConv ((aeval s).comp γ) * toConv ((aeval t).comp γ)) (n : ℕ) :
    toConv ((aeval ((n + 1 : ℕ) : R)).comp γ) =
      toConv ((aeval (1 : R)).comp γ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, hγ, ih, ← pow_succ]

/-- Polynomial one-parameter submonoids of an affine monoid over a ring without additive torsion
are determined by their value at one. Equality here is equality of regular coordinate maps. -/
theorem eq_of_aeval_one_comp_eq [HasUniqueDiv R]
    (γ δ : H →ₐ[R] R[X])
    (hγ : ∀ s t : R, toConv ((aeval (s + t)).comp γ) =
      toConv ((aeval s).comp γ) * toConv ((aeval t).comp γ))
    (hδ : ∀ s t : R, toConv ((aeval (s + t)).comp δ) =
      toConv ((aeval s).comp δ) * toConv ((aeval t).comp δ))
    (h : (aeval (1 : R)).comp γ = (aeval (1 : R)).comp δ) : γ = δ := by
  apply AlgHom.ext
  intro x
  have hp : (γ x - δ x).comp (X + 1) = 0 := by
    refine Polynomial.eq_zero_of_eval_natCast_eq_zero _ fun m _ ↦ ?_
    have hn : (aeval ((m + 1 : ℕ) : R)).comp γ = (aeval ((m + 1 : ℕ) : R)).comp δ := by
      apply toConv_injective
      rw [aeval_natCast_add_one_comp_of_add γ hγ,
        aeval_natCast_add_one_comp_of_add δ hδ, h]
    have := AlgHom.congr_fun hn x
    simpa [eval_comp, aeval_def, sub_eq_zero] using this
  rw [← sub_eq_zero]
  generalize γ x - δ x = q at hp ⊢
  have h0 : q = (q.comp (X + 1)).comp (X - 1) := by
    rw [Polynomial.comp_assoc]; simp
  rw [hp, zero_comp] at h0
  exact h0

end AlgHom

section Additive

open SymmetricAlgebra TauCeti TauCeti.AdditiveGroup

namespace BialgHom

/-- A homomorphism from the additive group takes at a natural number `n` the `n`-th power of its
value at `1`. -/
theorem mapDomain_gaPointsMulEquiv_symm_natCast {R H A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] (φ : H →ₐc[R] SymmetricAlgebra R R) (n : ℕ) :
    mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (n : A))) =
      mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : A))) ^ n := by
  rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]

/-- **A homomorphism from the additive group is determined by its value at the coordinate `X`** of
`𝔾ₐ`, a point with values in `R[X]`. -/
theorem eq_of_mapDomain_gaPointsMulEquiv_symm_X_eq {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] {φ ψ : H →ₐc[R] SymmetricAlgebra R R}
    (h : mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (X : R[X]))) =
      mapDomain ψ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (X : R[X])))) : φ = ψ := by
  have hX : ((gaPointsMulEquiv (R := R)).symm (.ofAdd (X : R[X]))).ofConv =
      (equivPolynomial (R := R)).toAlgHom := by
    ext
    simp
  ext a
  apply (equivPolynomial (R := R)).injective
  simpa [hX] using congrArg (fun g ↦ g.ofConv a) h

/-- **A homomorphism from the additive group is determined by its value at `1`** over a ring
without additive torsion. -/
theorem eq_of_mapDomain_gaPointsMulEquiv_symm_one_eq {R H : Type*} [CommRing R] [HasUniqueDiv R]
    [Semiring H] [Bialgebra R H] {φ ψ : H →ₐc[R] SymmetricAlgebra R R}
    (h : mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R))) =
      mapDomain ψ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (1 : R)))) : φ = ψ := by
  -- The polynomial curve of a homomorphism has the values of the homomorphism.
  have key (χ : H →ₐc[R] SymmetricAlgebra R R) (t : R) :
      toConv ((aeval t).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) =
        mapDomain χ ((gaPointsMulEquiv (R := R)).symm (.ofAdd t)) := by
    rw [mapDomain_apply, ← AlgHom.comp_assoc]
    congr 2
    ext
    simp
  -- The curve of a homomorphism is additive in the parameter.
  have hadd (χ : H →ₐc[R] SymmetricAlgebra R R) (s t : R) :
      toConv ((aeval (s + t)).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) =
        toConv ((aeval s).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) *
          toConv ((aeval t).comp ((equivPolynomial (R := R)).toAlgHom.comp (χ : H →ₐ[R] _))) := by
    simp only [key, ofAdd_add, map_mul]
  have := AlgHom.eq_of_aeval_one_comp_eq _ _ (hadd φ) (hadd ψ)
    (toConv_injective (by rw [key, key, h]))
  ext x
  exact (equivPolynomial (R := R)).injective (AlgHom.congr_fun this x)

end BialgHom

end Additive
