/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
-- Proof-only: ramification and different exponents of a radical extension of prime exponent.
import TauCeti.FieldTheory.FunctionField.Different.Radical
-- Proof-only: an automorphism negating a square root that generates a quadratic extension.
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
-- Proof-only: an automorphism negating a nonzero element is not the identity.
import TauCeti.Algebra.Algebra.Equiv
-- Proof-only: every automorphism fixes a totally ramified place.
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia

/-!
# The hyperelliptic involution fixes the branch places

Let `k` be a field of characteristic other than two and `F = k(x, y)` with `y ^ 2 = f(x)` for a
squarefree `f ∈ k[X]` of degree `m ≥ 1`. A place of `F` in the support of the different of
`F / k(x)` is totally ramified over `k(x)`
(`TauCeti.Divisor.isTotallyRamified_of_mem_support_different_of_pow_eq_of_prime`), so it is the
only place of `F` over its restriction to `k(x)`. Every automorphism of `F / k(x)`, in particular
the hyperelliptic involution `y ↦ -y`, therefore fixes it
(`TauCeti.Place.smul_eq_self_of_isTotallyRamified`), and it has the degree of the place of `k(x)`
below it (`TauCeti.Place.degree_eq_degree_restrict_of_isTotallyRamified`).

When `f` moreover splits over `k`, the ramified places lie over the zeros of `f` and possibly over
the place at infinity, so all of them are rational, and they number `m + (m mod 2) = 2g + 2`. The
involution is not the identity, so it fixes these `2g + 2` distinct rational places. So for every
field `y ^ 2 = f(x)` with `f` squarefree, nonconstant and split, the rigidity theorem
`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`, by which an automorphism fixing `2g + 3`
distinct rational places is the identity, is sharp.

## Main results

* `TauCeti.Place.degree_eq_one_of_mem_support_different_of_sq_eq_of_splits`: for `y ^ 2 = f(x)`
  with `f` split, the ramified places are rational.
* `TauCeti.card_support_different_ratFunc_of_sq_eq_of_splits`: for `f` split, exactly `2g + 2`
  places of `F` ramify over `k(x)`.
* `TauCeti.exists_ne_one_and_card_eq_two_mul_genus_add_two_and_forall_smul_eq_of_sq_eq_of_splits`:
  for `f` split, the involution `y ↦ -y` is a nontrivial automorphism of `F / k` fixing each of the
  `2g + 2` rational places in the support of the different of `F / k(x)`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.3, Proposition 6.2.3 and Exercise 3.17.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

section Split

variable [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
  (h2 : (2 : k) ≠ 0) {f : k[X]} (hf : Squarefree f) (hsplit : f.Splits) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include h2 hf hsplit hgen hy

/-- **The ramified places of `y ^ 2 = f(x)` are rational when `f` splits**: they lie over the place
at infinity or over the place of a linear factor of `f`, both of degree one, and, being totally
ramified, have the degree of the place below them. -/
theorem Place.degree_eq_one_of_mem_support_different_of_sq_eq_of_splits {P : Place k F}
    (hP : P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support) :
    P.degree = 1 := by
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  rw [Place.degree_eq_degree_restrict_of_isTotallyRamified k (RatFunc k)
    (Divisor.isTotallyRamified_of_mem_support_different_of_pow_eq_of_prime
      (IsFunctionField.ratFunc k) Nat.prime_two hgen hy h2' hP)]
  rcases (Place.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy P).mp
    ((Divisor.mem_support_different_iff_one_lt_ramificationIdx_of_pow_eq_of_prime
      (IsFunctionField.ratFunc k) Nat.prime_two hgen hy h2').mp hP) with
    ⟨h, -⟩ | ⟨q, hq, hqf, h⟩
  · rw [h, Place.degree_infty]
  · have hle := (hsplit.of_dvd hf.ne_zero hqf).natDegree_le_one_of_irreducible hq
    have hpos := hq.natDegree_pos
    rw [h, Place.degree_adicOfIrreducible]
    omega

/-- **Exactly `2g + 2` places ramify in `y ^ 2 = f(x)` when `f` splits**: every ramified place is
rational with different exponent `2 - 1 = 1`, so their number is the degree `m + (m mod 2)` of the
different of `F / k(x)`, which is `2g + 2` by the genus formula `g = ⌊(m - 1) / 2⌋`. -/
theorem card_support_different_ratFunc_of_sq_eq_of_splits (hdeg : 0 < f.natDegree) :
    (Divisor.different k F (IsFunctionField.ratFunc k)).support.card = 2 * genus k F + 2 := by
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  have hcoeff : ∀ P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support,
      (Divisor.different k F (IsFunctionField.ratFunc k)).coeff P = 1 := by
    intro P hP
    rw [Divisor.mem_support_different_iff,
      Place.differentExponent_eq_of_pow_eq_of_prime k (RatFunc k) Nat.prime_two hgen hy h2'] at hP
    rw [Divisor.coeff_different,
      Place.differentExponent_eq_of_pow_eq_of_prime k (RatFunc k) Nat.prime_two hgen hy h2']
    split_ifs at hP ⊢
    · exact absurd rfl hP
    · simp
  have h := degree_different_ratFunc_of_sq_eq h2 hf hgen hy
  rw [Divisor.degree_eq_card_support fun P hP ↦ ⟨hcoeff P hP,
    Place.degree_eq_one_of_mem_support_different_of_sq_eq_of_splits h2 hf hsplit hgen hy hP⟩] at h
  rw [genus_eq_of_sq_eq h2 hf hdeg hgen hy]
  omega

/-- **The involution of `y ^ 2 = f(x)` fixes the `2g + 2` rational branch places**: for `f`
squarefree, nonconstant and split over `k`, the involution `σ : y ↦ -y` of `F / k(x)` is a
nontrivial automorphism of `F / k` fixing each place in the support of the different of
`F / k(x)`, and these places are rational and number `2g + 2`. So `2g + 2` fixed rational places do
not force an automorphism of such a field to be the identity, while `2g + 3` do, by
`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`. -/
theorem exists_ne_one_and_card_eq_two_mul_genus_add_two_and_forall_smul_eq_of_sq_eq_of_splits
    (hdeg : 0 < f.natDegree) :
    ∃ σ : F ≃ₐ[RatFunc k] F, σ y = -y ∧ σ.restrictScalars k ≠ 1 ∧
      (Divisor.different k F (IsFunctionField.ratFunc k)).support.card = 2 * genus k F + 2 ∧
      ∀ P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support,
        P.degree = 1 ∧ σ.restrictScalars k • P = P := by
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq
    (finrank_ratFunc_eq_two_of_sq_eq hf hdeg hgen hy) hgen hy
  refine ⟨σ, hσ, ?_,
    card_support_different_ratFunc_of_sq_eq_of_splits h2 hf hsplit hgen hy hdeg, fun P hP ↦
      ⟨Place.degree_eq_one_of_mem_support_different_of_sq_eq_of_splits h2 hf hsplit hgen hy hP, ?_⟩⟩
  · -- the involution moves `y`, which is nonzero since `y ^ 2 = f ≠ 0`
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hf.ne_zero (by simpa [eq_comm (a := (0 : F))] using hy)
    have h2F : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap k F) 2]
      exact (map_ne_zero_iff _ (algebraMap k F).injective).mpr h2
    exact AlgEquiv.ne_one_of_apply_eq_neg (σ.restrictScalars k) (IsRegular.of_ne_zero h2F).left
      hy0 (by simpa using hσ)
  · -- `σ.restrictScalars k` and `σ` act on places alike, by transport along `σ`
    rw [Place.smul_eq_map_self, ← Place.smul_eq_map]
    exact Place.smul_eq_self_of_isTotallyRamified
      (Divisor.isTotallyRamified_of_mem_support_different_of_pow_eq_of_prime
        (IsFunctionField.ratFunc k) Nat.prime_two hgen hy h2' hP) σ

end Split

end TauCeti
