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
-- Proof-only: the ramification index is at most the degree of the extension.
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
-- Proof-only: a simple radical extension `F⟮y⟯` with `y ^ n ∈ F` has degree at most `n`.
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# The hyperelliptic involution fixes the branch places

Let `k` be a field of characteristic other than two and `F = k(x, y)` with `y ^ 2 = u` for some
`u ∈ k(x)`. A place of `F` ramified over `k(x)` has ramification index `2 = [F : k(x)]`, so it is
the only place of `F` over its restriction to `k(x)`. Every automorphism of `F / k(x)`, in
particular the hyperelliptic involution `y ↦ -y`, therefore fixes every ramified place, and a
ramified place has the same degree as the place of `k(x)` below it.

For `y ^ 2 = f(x)` with `f ∈ k[X]` squarefree of degree `m ≥ 1` and split over `k`, the ramified
places lie over the zeros of `f` and possibly over the place at infinity, so all of them are
rational, and they number `m + (m mod 2) = 2g + 2`. The involution is not the identity, so it
fixes `2g + 2` distinct rational places. This shows that the rigidity theorem
`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`, by which an automorphism fixing `2g + 3`
distinct rational places is the identity, is sharp in every genus.

## Main results

* `TauCeti.Place.mem_support_different_iff_one_lt_ramificationIdx_of_sq_eq`: the support of the
  different of `F / k(x)` is the set of ramified places.
* `TauCeti.Place.smul_eq_self_of_mem_support_different_of_sq_eq`: every automorphism of
  `F / k(x)` fixes the places of `F` ramified over `k(x)`.
* `TauCeti.Place.degree_eq_degree_restrict_of_mem_support_different_of_sq_eq`: a ramified place
  has the degree of the place below it.
* `TauCeti.Place.degree_eq_one_of_mem_support_different_of_sq_eq`: for `y ^ 2 = f(x)` with `f`
  split, the ramified places are rational.
* `TauCeti.card_support_different_ratFunc_of_sq_eq`: for `f` split, exactly `2g + 2` places of `F`
  ramify over `k(x)`.
* `TauCeti.exists_ne_one_and_card_eq_two_mul_genus_add_two_of_sq_eq`: for `f` split, the
  involution `y ↦ -y` is a nontrivial automorphism of `F / k` fixing `2g + 2` rational places.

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

section Radicand

variable [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]
  (h2 : (2 : k) ≠ 0) {u : RatFunc k} {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F u)
include h2 hgen hy

/-- A place in the support of the different of `y ^ 2 = u` over `k(x)` has ramification index
`2 = [F : k(x)]` and different exponent `1`. -/
private theorem ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one
    {P : Place k F} (hP : P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support) :
    Place.ramificationIdx (RatFunc k) P = 2 ∧ Module.finrank (RatFunc k) F = 2 ∧
      (Divisor.different k F (IsFunctionField.ratFunc k)).coeff P = 1 := by
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  have hle : Module.finrank (RatFunc k) F ≤ 2 :=
    IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem hgen two_ne_zero
      ⟨u, hy.symm⟩
  have he := Place.ramificationIdx_le_finrank (RatFunc k) P
  rw [Divisor.mem_support_different_iff,
    Place.differentExponent_eq_of_pow_eq_of_prime k (RatFunc k) Nat.prime_two hgen hy h2'] at hP
  rw [Divisor.coeff_different,
    Place.differentExponent_eq_of_pow_eq_of_prime k (RatFunc k) Nat.prime_two hgen hy h2']
  rw [Place.ramificationIdx_eq_of_pow_eq_of_prime k (RatFunc k) Nat.prime_two hgen hy h2'] at he ⊢
  split_ifs at hP he ⊢
  · exact absurd rfl hP
  · exact ⟨rfl, by omega, by norm_num⟩

/-- **The support of the different of `y ^ 2 = u` over `k(x)` consists of the ramified places**:
a place in the support has ramification index `2`, and conversely `e ≤ d + 1` by Dedekind's
different theorem. -/
theorem Place.mem_support_different_iff_one_lt_ramificationIdx_of_sq_eq {P : Place k F} :
    P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support ↔
      1 < Place.ramificationIdx (RatFunc k) P := by
  refine ⟨fun hP ↦ ?_, fun he ↦ ?_⟩
  · have := (ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one h2 hgen hy
      hP).1
    omega
  · have := Place.ramificationIdx_le_differentExponent_add_one k (RatFunc k) P
    rw [Divisor.mem_support_different_iff]
    omega

/-- **Every automorphism of `F / k(x)` fixes the ramified places** of `y ^ 2 = u`: a ramified place
has ramification index `[F : k(x)] = 2`, so it is the only place over its restriction to `k(x)`,
which the automorphism preserves. In particular the hyperelliptic involution `y ↦ -y` fixes every
place in the support of the different of `F / k(x)`. -/
theorem Place.smul_eq_self_of_mem_support_different_of_sq_eq (σ : F ≃ₐ[RatFunc k] F)
    {P : Place k F} (hP : P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support) :
    σ • P = P := by
  obtain ⟨he, hrank, -⟩ :=
    ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one h2 hgen hy hP
  exact Place.eq_of_isTotallyRamified k (RatFunc k)
    (by rw [Place.isTotallyRamified_iff, he, hrank]) (Place.restrict_smul σ P)

/-- **A ramified place of `y ^ 2 = u` has the degree of the place below it**: its relative degree
over `k(x)` is `1`, since its ramification index already exhausts `[F : k(x)] = 2`. -/
theorem Place.degree_eq_degree_restrict_of_mem_support_different_of_sq_eq {P : Place k F}
    (hP : P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support) :
    P.degree = (P.restrict k (RatFunc k)).degree := by
  obtain ⟨he, hrank, -⟩ :=
    ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one h2 hgen hy hP
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P,
    Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k)
      (by rw [Place.isTotallyRamified_iff, he, hrank]), mul_one]

end Radicand

section Split

variable (h2 : (2 : k) ≠ 0) {f : k[X]} (hf : Squarefree f) (hsplit : f.Splits) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include h2 hf hsplit hgen hy

/-- **The ramified places of `y ^ 2 = f(x)` are rational when `f` splits**: they lie over the place
at infinity or over the place of a linear factor of `f`, both of degree one, and have the degree of
the place below them. -/
theorem Place.degree_eq_one_of_mem_support_different_of_sq_eq
    [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F] {P : Place k F}
    (hP : P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support) :
    P.degree = 1 := by
  obtain ⟨he, -, -⟩ :=
    ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one h2 hgen hy hP
  rw [Place.degree_eq_degree_restrict_of_mem_support_different_of_sq_eq h2 hgen hy hP]
  rcases (Place.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy P).mp (by omega) with
    ⟨h, -⟩ | ⟨q, hq, hqf, h⟩
  · rw [h, Place.degree_infty]
  · have hle := (hsplit.of_dvd hf.ne_zero hqf).natDegree_le_one_of_irreducible hq
    have hpos := hq.natDegree_pos
    rw [h, Place.degree_adicOfIrreducible]
    omega

/-- **Exactly `2g + 2` places ramify in `y ^ 2 = f(x)` when `f` splits**: every ramified place is
rational with different exponent `1`, so their number is the degree `m + (m mod 2)` of the different
of `F / k(x)`, which is `2g + 2` by the genus formula `g = ⌊(m - 1) / 2⌋`. -/
theorem card_support_different_ratFunc_of_sq_eq [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] (hdeg : 0 < f.natDegree) :
    (Divisor.different k F (IsFunctionField.ratFunc k)).support.card = 2 * genus k F + 2 := by
  -- each ramified place contributes its different exponent `1` times its degree `1`
  have hsummand : ∀ P ∈ (Divisor.different k F (IsFunctionField.ratFunc k)).support,
      (Divisor.different k F (IsFunctionField.ratFunc k)) P * (P.degree : ℤ) = 1 := by
    intro P hP
    obtain ⟨-, -, hcoeff⟩ :=
      ramificationIdx_eq_two_and_finrank_eq_two_and_coeff_different_eq_one h2 hgen hy hP
    have hcoeff' : (Divisor.different k F (IsFunctionField.ratFunc k)) P = 1 := hcoeff
    rw [hcoeff', Place.degree_eq_one_of_mem_support_different_of_sq_eq h2 hf hsplit hgen hy hP]
    simp
  have h := degree_different_ratFunc_of_sq_eq h2 hf hgen hy
  rw [Divisor.degree_apply, Finsupp.sum, Finset.sum_congr rfl hsummand, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  rw [genus_eq_of_sq_eq h2 hf hdeg hgen hy]
  omega

/-- **Rigidity is sharp in every genus**: for `y ^ 2 = f(x)` with `f` squarefree, nonconstant and
split over `k`, the involution `σ : y ↦ -y` of `F / k(x)` is a nontrivial automorphism of `F / k`
fixing the `2g + 2` rational places that ramify over `k(x)`. So `2g + 2` fixed rational places do
not force an automorphism to be the identity, while `2g + 3` do, by
`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`. -/
theorem exists_ne_one_and_card_eq_two_mul_genus_add_two_of_sq_eq (hdeg : 0 < f.natDegree) :
    ∃ (σ : F ≃ₐ[RatFunc k] F) (S : Finset (Place k F)), σ y = -y ∧
      σ.restrictScalars k ≠ 1 ∧ S.card = 2 * genus k F + 2 ∧
      ∀ P ∈ S, P.degree = 1 ∧ σ.restrictScalars k • P = P := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hf hdeg hgen hy
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq
    (finrank_ratFunc_eq_two_of_sq_eq hf hdeg hgen hy) hgen hy
  refine ⟨σ, (Divisor.different k F (IsFunctionField.ratFunc k)).support, hσ, fun h ↦ ?_,
    card_support_different_ratFunc_of_sq_eq h2 hf hsplit hgen hy hdeg, fun P hP ↦
      ⟨Place.degree_eq_one_of_mem_support_different_of_sq_eq h2 hf hsplit hgen hy hP,
        Place.smul_eq_self_of_mem_support_different_of_sq_eq h2 hgen hy σ hP⟩⟩
  -- the involution moves `y`, which is nonzero since `y ^ 2 = f ≠ 0`
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (by simpa [eq_comm (a := (0 : F))] using hy)
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap k F) 2]
    exact (map_ne_zero_iff _ (algebraMap k F).injective).mpr h2
  have hfix : σ y = y := by simpa using congrArg (fun τ : F ≃ₐ[k] F ↦ τ y) h
  rw [hfix, eq_neg_iff_add_eq_zero, ← two_mul] at hσ
  exact mul_ne_zero h2F hy0 hσ

end Split

end TauCeti
