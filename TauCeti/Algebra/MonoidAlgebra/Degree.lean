/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Degree
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Leading coefficients and coefficient maps

A coefficient map preserves the existing generic leading coefficient when it does not kill that
coefficient. This applies to quotient maps at unit leading coefficients, even when lower
coefficients disappear. The separate-variable Laurent intersection uses this to retain a unit
highest coefficient over a possibly nonreduced coefficient quotient.

An additive map `D` from the exponents to an ordered cancellative monoid gives the monomial `X ^ γ`
the level `D γ`. The pairs `(a, P)` such that `X ^ a` is the only monomial of `P` of highest level,
with coefficient `1`, form a monoid `TauCeti.leadingMonomials`, so products and powers of such
elements have the product of the leading monomials as their leading monomial
(`TauCeti.single_sub_single_mem_leadingMonomials` for binomials `X ^ x - X ^ y`).

## Provenance

`TauCeti.leadingMonomials` is adapted from `New.Orbital.leadingMonomials` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
level is a dot product with an integer vector and the exponents are also required to be
nonnegative.
-/

public section

namespace AddMonoidAlgebra

variable {R S A B : Type*} [Semiring R] [Semiring S] [AddMonoid A]
  [LinearOrder B] [OrderBot B] {D : A → B}

/-- A coefficient homomorphism cannot increase the supremum of the exponent degrees. -/
theorem supDegree_mapRingHom_le (f : R →+* S) (p : R[A]) :
    (mapRingHom A f p).supDegree D ≤ p.supDegree D := by
  classical
  apply Finset.sup_le
  intro a ha
  apply Finset.le_sup
  simp only [Finsupp.mem_support_iff, coeff_mapRingHom] at ha ⊢
  exact fun h ↦ ha (by simp [h])

/-- A coefficient homomorphism preserves the supremum degree if it retains the leading term. -/
theorem supDegree_mapRingHom_eq_of_leadingCoeff_ne_zero (hD : Function.Injective D)
    (f : R →+* S) {p : R[A]} (hp : f (p.leadingCoeff D) ≠ 0) :
    (mapRingHom A f p).supDegree D = p.supDegree D := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨a, -, he⟩ := exists_supDegree_mem_support D hp0
  have hl : p.leadingCoeff D = p.coeff a := by
    rw [leadingCoeff, he, Function.leftInverse_invFun hD a]
  apply le_antisymm (supDegree_mapRingHom_le f p)
  rw [he]
  apply Finset.le_sup
  simpa only [Finsupp.mem_support_iff, coeff_mapRingHom, ← hl] using hp

/-- A coefficient homomorphism preserves the leading coefficient when it does not kill it. -/
theorem leadingCoeff_mapRingHom_of_leadingCoeff_ne_zero (hD : Function.Injective D)
    (f : R →+* S) {p : R[A]} (hp : f (p.leadingCoeff D) ≠ 0) :
    (mapRingHom A f p).leadingCoeff D = f (p.leadingCoeff D) := by
  rw [leadingCoeff, supDegree_mapRingHom_eq_of_leadingCoeff_ne_zero hD f hp,
    coeff_mapRingHom, leadingCoeff]

/-- A coefficient homomorphism preserves a unit leading coefficient, including in a zero ring. -/
theorem isUnit_leadingCoeff_mapRingHom (hD : Function.Injective D) (f : R →+* S)
    {p : R[A]} (hp : IsUnit (p.leadingCoeff D)) :
    IsUnit ((mapRingHom A f p).leadingCoeff D) := by
  cases subsingleton_or_nontrivial S
  · exact isUnit_of_subsingleton _
  rw [leadingCoeff_mapRingHom_of_leadingCoeff_ne_zero hD f (hp.map f).ne_zero]
  exact hp.map f

end AddMonoidAlgebra

namespace TauCeti

variable {R A B : Type*} [AddMonoid A] [AddCommMonoid B] [PartialOrder B]
  [IsOrderedCancelAddMonoid B]

variable (R) in
/-- The monoid of pairs `(a, P)`, where `P` is a Laurent polynomial with coefficient `1` at `X ^ a`
and every other exponent `γ` of `P` has a lower level for the additive map `D`: `D γ < D a`. -/
def leadingMonomials [Semiring R] (D : A →+ B) :
    Submonoid (Multiplicative A × AddMonoidAlgebra R A) where
  carrier := {p | p.2.coeff p.1.toAdd = 1 ∧
    ∀ γ, p.2.coeff γ ≠ 0 → γ = p.1.toAdd ∨ D γ < D p.1.toAdd}
  mul_mem' {a b} ha hb := by
    classical
    -- An exponent of the product is a sum of exponents of the factors. Levels add, so the sum of
    -- the two top exponents arises in one way only and every other sum has a lower level.
    have h_supp (γ : A) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y, a.2.coeff y ≠ 0 ∧ ∃ z, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [Finset.mem_add] using
        a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    have h_unique : UniqueAdd a.2.coeff.support b.2.coeff.support a.1.toAdd b.1.toAdd := by
      intro y z hy hz hyz
      have hlevel : D y + D z = D a.1.toAdd + D b.1.toAdd := by rw [← map_add, ← map_add, hyz]
      -- Only the two top exponents reach the top level, so no cancellation in `A` is needed.
      rcases ha.2 y (Finsupp.mem_support_iff.1 hy) with rfl | hy' <;>
        rcases hb.2 z (Finsupp.mem_support_iff.1 hz) with rfl | hz'
      · exact ⟨rfl, rfl⟩
      · exact absurd hlevel (add_lt_add_of_le_of_lt le_rfl hz').ne
      · exact absurd hlevel (add_lt_add_of_lt_of_le hy' le_rfl).ne
      · exact absurd hlevel (add_lt_add hy' hz').ne
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · exact (AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h_unique).trans
        (by rw [ha.1, hb.1, one_mul])
    · obtain ⟨y, hy, z, hz, rfl⟩ := h_supp γ hγ
      rw [Prod.fst_mul, toAdd_mul, map_add, map_add]
      rcases ha.2 y hy with rfl | hy' <;> rcases hb.2 z hz with rfl | hz'
      · exact .inl rfl
      · exact .inr (add_lt_add_of_le_of_lt le_rfl hz')
      · exact .inr (add_lt_add_of_lt_of_le hy' le_rfl)
      · exact .inr (add_lt_add hy' hz')
  one_mem' := by
    classical
    refine ⟨by simp [AddMonoidAlgebra.one_def], fun γ hγ ↦ .inl ?_⟩
    by_contra h
    have h0 : γ ≠ 0 := by simpa using h
    exact hγ (by simp [AddMonoidAlgebra.one_def, h0])

/-- The defining property of `TauCeti.leadingMonomials`. -/
theorem mem_leadingMonomials [Semiring R] {D : A →+ B} {a : A} {P : AddMonoidAlgebra R A} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials R D ↔
      P.coeff a = 1 ∧ ∀ γ, P.coeff γ ≠ 0 → γ = a ∨ D γ < D a :=
  Iff.rfl

/-- The only exponents of the binomial `X ^ x - X ^ y` are `x` and `y`. -/
private theorem eq_or_eq_of_coeff_single_sub_single_ne_zero [Ring R] {x y γ : A}
    (h : (.single x 1 - .single y 1 : AddMonoidAlgebra R A).coeff γ ≠ 0) : γ = x ∨ γ = y := by
  contrapose! h
  simp [h.1.symm, h.2.symm]

/-- If `D y < D x`, then `X ^ x` is the monomial of highest level of the binomial
`X ^ x - X ^ y`. -/
theorem single_sub_single_mem_leadingMonomials [Ring R] {D : A →+ B} {x y : A} (h : D y < D x) :
    (Multiplicative.ofAdd x, (.single x 1 - .single y 1 : AddMonoidAlgebra R A)) ∈
      leadingMonomials R D := by
  have hxy : y ≠ x := fun hxy ↦ h.ne (by rw [hxy])
  refine mem_leadingMonomials.2 ⟨by simp [hxy], fun γ hγ ↦ ?_⟩
  obtain rfl | rfl := eq_or_eq_of_coeff_single_sub_single_ne_zero hγ
  · exact .inl rfl
  · exact .inr h

end TauCeti
