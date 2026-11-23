/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import Mathlib.GroupTheory.Index

/-!
# The number of narrow ideal classes in a genus

The genera are the fibres of the square-quotient map on the narrow class group.
The number of genera is determined by the number of ramified rational primes.

See W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
Ann. of Math. (2016), §4, p. 959, equations (4.1)–(4.2), doi:10.4007/annals.2016.184.3.8.
-/

public section

open Polynomial NumberField

namespace TauCeti.Multiquadratic

/-- If a quadratic field discriminant is the product of `r` prime discriminants, each genus
has the narrow class number divided by `2 ^ (r - 1)` classes. The formula applies to both
signatures and is expressed by an equality of natural numbers. -/
theorem card_genusFiber_mul_twoPow {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d)
    (g : NarrowClassGroup.ElementaryTwoQuotient K) :
    2 ^ (s.card - 1) * Nat.card {A : NarrowClassGroup K // elementaryTwoQuotientMk A = g} =
      Nat.card (NarrowClassGroup K) := by
  have hquot : Nat.card (NarrowClassGroup.ElementaryTwoQuotient K) = 2 ^ (s.card - 1) := by
    rw [NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
      narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf,
      ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod]
  let squares := LinearMap.range (LinearMap.lsmul ℤ (Additive (NarrowClassGroup K)) 2)
  let q : Additive (NarrowClassGroup K) →+ NarrowClassGroup.ElementaryTwoQuotient K :=
    squares.mkQ.toAddMonoidHom
  have hq : Function.Surjective q := squares.mkQ_surjective
  let e : {A : NarrowClassGroup K // elementaryTwoQuotientMk A = g} ≃ q ⁻¹' {g} :=
    Additive.ofMul.subtypeEquiv fun A ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, q, LinearMap.toAddMonoidHom_coe,
        Submodule.mkQ_apply, elementaryTwoQuotientMk_eq_mkQ]
  have hfiber : Nat.card {A : NarrowClassGroup K // elementaryTwoQuotientMk A = g} =
      Nat.card q.ker := Nat.card_congr (e.trans (AddMonoidHom.fiberEquivKerOfSurjective hq g))
  rw [hfiber, ← hquot, mul_comm]
  exact (AddSubgroup.card_ker_mul_card_of_surjective hq).trans (Nat.card_congr Additive.toMul)

end TauCeti.Multiquadratic
