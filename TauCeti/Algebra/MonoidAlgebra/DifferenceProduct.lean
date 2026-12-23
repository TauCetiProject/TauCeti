/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Pi

/-!
# Products of differences of variables and their leading monomials

Let `ι` be a finite type and `r` a relation on `ι`. In the ring of Laurent polynomials in variables
`X_a`, for `a : ι`, this file studies the product `∏ (X_a - X_b)` over the pairs with `r a b`. For
the relation `ε a ≠ ε b ∧ l b < l a`, with signs `ε`, it is the product `D` over the positive
noncompact roots of `U(p, q)`. Multiplying an elliptic orbital integral of a discrete series
coefficient by a power of `D` and by the product over the positive compact roots gives a Laurent
polynomial.

An additive map `D` from the exponents to an ordered monoid gives the monomial `X ^ γ` the level
`D γ`. Pairs `(a, P)` such that `X ^ a` is the only monomial of `P` of highest level, with
coefficient `1`, form a monoid, so products and powers of such Laurent polynomials have the
product of the leading monomials as their leading monomial. If `D (X_b) < D (X_a)` whenever
`r a b`, the product of differences has a single monomial of highest level, the product of the
first terms `X_a`, and its coefficient is `1`.

## Main definitions and results

* `TauCeti.leadingMonomials`: the monoid of pairs `(a, P)` where `X ^ a` is the only monomial of
  highest level of `P`, with coefficient `1`.
* `TauCeti.differenceProd`: the product of the differences `X_a - X_b` over the pairs with `r a b`.
* `TauCeti.differenceProd_mem_leadingMonomials`: its leading monomial.
* `TauCeti.nonneg_of_coeff_differenceProd_ne_zero`: its exponents are nonnegative.
* `TauCeti.differenceProd_eq_prod_mul`: reversing pairs of the relation changes the product by a
  sign.
* `TauCeti.coeff_differenceProd_comp_perm`: if the relation is asymmetric and a permutation
  preserves some orientation of the unordered pairs that it relates, then permuting the exponents
  by it does not change the coefficients of the product.

## Provenance

Adapted from `New.Orbital.leadingMonomials`, `New.HCParam.rootProd`,
`New.Orbital.rootProd_mem_leadingMonomials`, `New.Orbital.torusEval_rootProd_noncompact` and
`New.Orbital.torusEval_rootProd_noncompact_comp` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
level is a dot product with an integer vector, the exponents are also required to be nonnegative,
the relation is a condition on the signs and the order of a Harish-Chandra parameter, and the
invariance is stated for values on the torus.
-/

public section

open Finset

namespace TauCeti

section Leading

variable {R A B : Type*} [AddMonoid A] [IsCancelAdd A] [AddCommMonoid B] [PartialOrder B]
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
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    have h_unique : UniqueAdd a.2.coeff.support b.2.coeff.support a.1.toAdd b.1.toAdd := by
      intro y z hy hz hyz
      have hlevel : D y + D z = D a.1.toAdd + D b.1.toAdd := by rw [← map_add, ← map_add, hyz]
      rcases ha.2 y (Finsupp.mem_support_iff.1 hy) with rfl | hy'
      · exact ⟨rfl, add_left_cancel hyz⟩
      rcases hb.2 z (Finsupp.mem_support_iff.1 hz) with rfl | hz'
      · exact ⟨add_right_cancel hyz, rfl⟩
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

omit [IsCancelAdd A] in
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

end Leading

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

variable (R) in
/-- The Laurent polynomial `∏ (X_a - X_b)`, over the pairs `(a, b)` with `r a b`. -/
noncomputable def differenceProd (r : ι → ι → Prop) [DecidableRel r] :
    AddMonoidAlgebra R (ι → ℤ) :=
  ∏ a, ∏ b with r a b, (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

variable (r s : ι → ι → Prop) [DecidableRel r]

/-- The defining formula of `TauCeti.differenceProd`. -/
theorem differenceProd_def :
    differenceProd R r =
      ∏ a, ∏ b with r a b, (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1) := by
  rw [differenceProd]

/-- The product of the `X_a - X_b` as a product over a set of pairs. -/
theorem differenceProd_eq_prod_filter :
    differenceProd R r = ∏ p : ι × ι with r p.1 p.2,
      (.single (Pi.single p.1 1) 1 - .single (Pi.single p.2 1) 1) := by
  rw [differenceProd_def]
  exact (prod_finset_product' _ univ _ (by simp)).symm

/-- A ring homomorphism maps the product of differences with coefficients in `R` to that with
coefficients in `S`. -/
@[simp]
theorem mapRingHom_differenceProd {S : Type*} [CommRing S] (f : R →+* S) :
    AddMonoidAlgebra.mapRingHom (ι → ℤ) f (differenceProd R r) = differenceProd S r := by
  simp [differenceProd_def]

variable {r s}

/-- Let `D` be an additive map to an ordered monoid with `D (X_b) < D (X_a)` whenever `r a b`. Then
the only monomial of highest level of `∏ (X_a - X_b)` is the product of the first terms: the
exponent of `X_a` is the number of the `b` with `r a b`. -/
theorem differenceProd_mem_leadingMonomials {B : Type*} [AddCommMonoid B] [PartialOrder B]
    [IsOrderedCancelAddMonoid B] {D : (ι → ℤ) →+ B}
    (h : ∀ a b, r a b → D (Pi.single b 1) < D (Pi.single a 1)) :
    (Multiplicative.ofAdd fun a ↦ (#{b | r a b} : ℤ), differenceProd R r) ∈
      leadingMonomials R D := by
  have h_exponent : (fun a ↦ (#{b | r a b} : ℤ)) =
      ∑ a, ∑ b with r a b, (Pi.single a 1 : ι → ℤ) := by
    simp [pi_eq_sum_univ' fun a ↦ (#{b | r a b} : ℤ)]
  rw [h_exponent, differenceProd_def]
  simp_rw [ofAdd_sum, prod_mk_prod]
  exact prod_mem fun a _ ↦ prod_mem fun b hb ↦
    single_sub_single_mem_leadingMonomials (h a b (mem_filter.1 hb).2)

/-- The exponents of `∏ (X_a - X_b)` are nonnegative: it is a polynomial. -/
theorem nonneg_of_coeff_differenceProd_ne_zero {γ : ι → ℤ}
    (hγ : (differenceProd R r).coeff γ ≠ 0) : 0 ≤ γ := by
  -- The Laurent polynomials with nonnegative exponents form a monoid.
  let S : Submonoid (AddMonoidAlgebra R (ι → ℤ)) :=
    { carrier := {P | ∀ γ, P.coeff γ ≠ 0 → 0 ≤ γ}
      mul_mem' {P Q} hP hQ γ hγ := by
        obtain ⟨y, hy, z, hz, rfl⟩ : ∃ y ∈ P.coeff.support, ∃ z ∈ Q.coeff.support, y + z = γ := by
          simpa [mem_add] using P.support_coeff_mul_subset Q (Finsupp.mem_support_iff.2 hγ)
        exact fun i ↦ add_nonneg (hP y (Finsupp.mem_support_iff.1 hy) i)
          (hQ z (Finsupp.mem_support_iff.1 hz) i)
      one_mem' γ hγ := by
        by_contra h
        have h0 : γ ≠ 0 := fun h0 ↦ h (h0 ▸ le_rfl)
        exact hγ (by simp [AddMonoidAlgebra.one_def, h0]) }
  have h_mem : differenceProd R r ∈ S := by
    rw [differenceProd_def]
    refine prod_mem fun a _ ↦ prod_mem fun b _ γ hγ ↦ ?_
    obtain rfl | rfl := eq_or_eq_of_coeff_single_sub_single_ne_zero hγ <;>
      exact Pi.single_nonneg.2 zero_le_one
  exact h_mem γ hγ

/-- Let `r` and `s` be asymmetric relations that relate the same unordered pairs. The products of
differences for `r` and `s` differ by the sign `-1` for each pair that they order differently. -/
theorem differenceProd_eq_prod_mul [DecidableRel s] (hr : ∀ a b, r a b → ¬ r b a)
    (hs : ∀ a b, s a b → ¬ s b a)
    (h : ∀ a b, r a b ∨ r b a ↔ s a b ∨ s b a) :
    differenceProd R r =
      (∏ p : ι × ι with s p.1 p.2, if r p.1 p.2 then 1 else -1) * differenceProd R s := by
  rw [differenceProd_eq_prod_filter, differenceProd_eq_prod_filter, ← prod_mul_distrib]
  refine prod_nbij' (fun p ↦ if s p.1 p.2 then p else p.swap)
    (fun p ↦ if r p.1 p.2 then p else p.swap) ?_ ?_ ?_ ?_ ?_
  -- Each condition is a case split on the order of the pair for `r` and for `s`.
  all_goals
    rintro ⟨a, b⟩
    grind

/-- Permuting the exponents of `∏ (X_a - X_b)` by `w` pulls the relation back along `w`. -/
theorem coeff_differenceProd_onFun_comp_perm (w : Equiv.Perm ι) (γ : ι → ℤ) :
    (differenceProd R (Function.onFun r w)).coeff (γ ∘ w) = (differenceProd R r).coeff γ := by
  -- `e` precomposes the exponents with `w`.
  let e : (ι → ℤ) ≃+ (ι → ℤ) := AddEquiv.arrowCongr w.symm (.refl ℤ)
  have he_apply (γ : ι → ℤ) : e γ = γ ∘ w := by
    ext
    simp [e]
  have h : AddMonoidAlgebra.domCongr R R e (differenceProd R r) =
      differenceProd R (Function.onFun r w) := by
    simp only [differenceProd_eq_prod_filter, map_prod, map_sub, AddMonoidAlgebra.domCongr_single,
      he_apply, Pi.single_comp_equiv]
    exact prod_equiv (w.symm.prodCongr w.symm) (by simp [Function.onFun]) fun _ _ ↦ rfl
  rw [← h, ← he_apply, AddMonoidAlgebra.coeff_domCongr, e.symm_apply_apply]

/-- Let the asymmetric relations `r` and `s` relate the same unordered pairs, and let the
permutation `w` preserve `s`. Then the coefficients of the product of differences for `r` do not
change when the exponents are permuted by `w`. -/
theorem coeff_differenceProd_comp_perm (hr : ∀ a b, r a b → ¬ r b a) (hs : ∀ a b, s a b → ¬ s b a)
    (h : ∀ a b, r a b ∨ r b a ↔ s a b ∨ s b a) {w : Equiv.Perm ι}
    (hw : ∀ a b, s (w a) (w b) ↔ s a b) (γ : ι → ℤ) :
    (differenceProd R r).coeff (γ ∘ w) = (differenceProd R r).coeff γ := by
  classical
  have hsign : ∃ c : R, differenceProd R r = c • differenceProd R s := by
    refine ⟨∏ p : ι × ι with s p.1 p.2, if r p.1 p.2 then 1 else -1, ?_⟩
    rw [differenceProd_eq_prod_mul hr hs h, Algebra.smul_def, map_prod]
    congr 1
    exact prod_congr rfl fun p _ ↦ by
      split_ifs
      · exact (map_one _).symm
      · rw [map_neg, map_one]
  obtain ⟨c, hc⟩ := hsign
  have hsw : (differenceProd R s).coeff (γ ∘ w) = (differenceProd R s).coeff γ := by
    have hs : Function.onFun s w = s := funext₂ fun a b ↦ propext (hw a b)
    convert coeff_differenceProd_onFun_comp_perm (R := R) (r := s) w γ using 4
    exact hs.symm
  simp [hc, hsw]

end TauCeti
