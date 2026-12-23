/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Pi

/-!
# Products of differences of variables and their leading monomials

Let `ι` be a finite type and `r` a relation on `ι`. In the ring of Laurent polynomials in variables
`X_a`, for `a : ι`, this file studies the product `∏ (X_a - X_b)` over the pairs with `r a b`. For
the relation `ε a ≠ ε b ∧ l b < l a`, with signs `ε`, it is the product over the positive noncompact
roots of `U(p, q)`, by which Harish-Chandra multiplies an orbital integral to obtain a Laurent
polynomial.

An integer vector `o` gives the monomial `X ^ γ` the level `o ⬝ᵥ γ`. If `o b < o a` whenever
`r a b`, the product has a single monomial of highest level, the product of the first terms `X_a`,
and its coefficient is `1`. Pairs of an exponent and a Laurent polynomial with this property form
a monoid, so the same holds for products and powers.

## Main definitions and results

* `TauCeti.leadingMonomials`: the monoid of pairs `(γ, P)` where `X ^ γ` is the only monomial of
  highest level of `P`, with coefficient `1`, and `P` is a polynomial.
* `TauCeti.differenceProd`: the product of the differences `X_a - X_b` over the pairs with `r a b`.
* `TauCeti.differenceProd_mem_leadingMonomials`: its leading monomial.
* `TauCeti.differenceProd_eq_prod_mul`: reversing pairs of the relation changes the product by a
  sign.
* `TauCeti.coeff_differenceProd_comp_perm`: if a permutation preserves some orientation of the
  relation, then permuting the exponents by it does not change the coefficients of the product.

## Provenance

Adapted from `New.Orbital.leadingMonomials`, `New.HCParam.rootProd`,
`New.Orbital.rootProd_mem_leadingMonomials`, `New.Orbital.torusEval_rootProd_noncompact` and
`New.Orbital.torusEval_rootProd_noncompact_comp` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
relation is a condition on the signs and the order of a Harish-Chandra parameter, and the
invariance is stated for values on the torus.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The monoid of pairs `(a, P)`, where `P` is a Laurent polynomial with coefficient `1` at `X ^ a`,
all exponents `γ` of `P` are nonnegative, and every exponent `γ` other than `a` has a lower level:
`o ⬝ᵥ γ < o ⬝ᵥ a`. -/
def leadingMonomials (R : Type*) [CommRing R] (o : ι → ℤ) :
    Submonoid (Multiplicative (ι → ℤ) × AddMonoidAlgebra R (ι → ℤ)) where
  carrier := {p | p.2.coeff p.1.toAdd = 1 ∧
    ∀ γ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ o ⬝ᵥ γ < o ⬝ᵥ p.1.toAdd)}
  mul_mem' {a b} ha hb := by
    classical
    -- An exponent of the product is a sum of exponents of the factors. Levels add, so the sum of
    -- the two top exponents arises in one way only and every other sum has a lower level.
    have h_supp (γ : ι → ℤ) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y, a.2.coeff y ≠ 0 ∧ ∃ z, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    have h_unique : UniqueAdd a.2.coeff.support b.2.coeff.support a.1.toAdd b.1.toAdd := by
      intro y z hy hz hyz
      have hlevel : o ⬝ᵥ y + o ⬝ᵥ z = o ⬝ᵥ a.1.toAdd + o ⬝ᵥ b.1.toAdd := by
        rw [← dotProduct_add, ← dotProduct_add, hyz]
      rcases (ha.2 y (Finsupp.mem_support_iff.1 hy)).2 with rfl | hy'
      · exact ⟨rfl, add_left_cancel hyz⟩
      rcases (hb.2 z (Finsupp.mem_support_iff.1 hz)).2 with rfl | hz'
      · exact ⟨add_right_cancel hyz, rfl⟩
      · lia
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · exact (AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h_unique).trans
        (by rw [ha.1, hb.1, one_mul])
    · obtain ⟨y, hy, z, hz, rfl⟩ := h_supp γ hγ
      refine ⟨fun i ↦ add_nonneg ((ha.2 y hy).1 i) ((hb.2 z hz).1 i), ?_⟩
      rw [Prod.fst_mul, toAdd_mul, dotProduct_add, dotProduct_add]
      rcases (ha.2 y hy).2 with rfl | hy' <;> rcases (hb.2 z hz).2 with rfl | hz'
      · exact .inl rfl
      all_goals right; lia
  one_mem' := by
    classical
    refine ⟨by simp [AddMonoidAlgebra.one_def], fun γ hγ ↦ ?_⟩
    obtain rfl : γ = 0 := by
      by_contra h
      exact hγ (by simp [AddMonoidAlgebra.one_def, Ne.symm h])
    simp

/-- The defining property of `TauCeti.leadingMonomials`. -/
theorem mem_leadingMonomials {o a : ι → ℤ} {P : AddMonoidAlgebra R (ι → ℤ)} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials R o ↔
      P.coeff a = 1 ∧ ∀ γ, P.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = a ∨ o ⬝ᵥ γ < o ⬝ᵥ a) :=
  Iff.rfl

variable [DecidableEq ι]

/-- If `o b < o a`, then `X_a` is the monomial of highest level of the binomial `X_a - X_b`. -/
theorem single_sub_single_mem_leadingMonomials {o : ι → ℤ} {a b : ι} (h : o b < o a) :
    (Multiplicative.ofAdd (Pi.single a 1),
      (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1 : AddMonoidAlgebra R (ι → ℤ))) ∈
        leadingMonomials R o := by
  have h_level : o ⬝ᵥ Pi.single b 1 < o ⬝ᵥ Pi.single a 1 := by simpa using h
  refine mem_leadingMonomials.2 ⟨by simp [ne_of_apply_ne (o ⬝ᵥ ·) h_level.ne], fun γ hγ ↦ ?_⟩
  obtain rfl | rfl : γ = Pi.single a 1 ∨ γ = Pi.single b 1 := by
    contrapose! hγ
    simp [hγ.1.symm, hγ.2.symm]
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inl rfl⟩
  · exact ⟨Pi.single_nonneg.2 zero_le_one, .inr h_level⟩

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

/-- If `o b < o a` whenever `r a b`, then the only monomial of highest level of `∏ (X_a - X_b)` is
the product of the first terms: the exponent of `X_a` is the number of the `b` with `r a b`. -/
theorem differenceProd_mem_leadingMonomials {o : ι → ℤ} (h : ∀ a b, r a b → o b < o a) :
    (Multiplicative.ofAdd fun a ↦ (#{b | r a b} : ℤ), differenceProd R r) ∈
      leadingMonomials R o := by
  have h_exponent : (fun a ↦ (#{b | r a b} : ℤ)) =
      ∑ a, ∑ b with r a b, (Pi.single a 1 : ι → ℤ) := by
    simp [pi_eq_sum_univ' fun a ↦ (#{b | r a b} : ℤ)]
  rw [h_exponent, differenceProd_def]
  simp_rw [ofAdd_sum, prod_mk_prod]
  exact prod_mem fun a _ ↦ prod_mem fun b hb ↦
    single_sub_single_mem_leadingMonomials (h a b (mem_filter.1 hb).2)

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

/-- Permuting the exponents of `∏ (X_a - X_b)` by `w` permutes the relation. -/
theorem coeff_differenceProd_comp_perm_eq (w : Equiv.Perm ι) (γ : ι → ℤ) :
    (differenceProd R fun a b ↦ r (w a) (w b)).coeff (γ ∘ w) = (differenceProd R r).coeff γ := by
  let e : (ι → ℤ) ≃+ (ι → ℤ) := { w.symm.arrowCongr (.refl ℤ) with map_add' _ _ := rfl }
  have he (a : ι) : e (Pi.single a 1) = Pi.single (w.symm a) 1 := by
    ext b
    change (Pi.single a 1 : ι → ℤ) (w b) = _
    simp [Pi.single_apply, Equiv.eq_symm_apply]
  have h : AddMonoidAlgebra.domCongr R R e (differenceProd R r) =
      differenceProd R fun a b ↦ r (w a) (w b) := by
    simp only [differenceProd_eq_prod_filter, map_prod, map_sub, AddMonoidAlgebra.domCongr_single,
      he]
    exact prod_equiv (w.symm.prodCongr w.symm) (by simp) fun _ _ ↦ rfl
  rw [← h]
  exact (AddMonoidAlgebra.coeff_domCongr e (differenceProd R r) (e γ)).trans
    (by rw [e.symm_apply_apply])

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
  have hsw := coeff_differenceProd_comp_perm_eq (R := R) (r := s) w γ
  simp only [hw] at hsw
  simp [hc, hsw]

end TauCeti
