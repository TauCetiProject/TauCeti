/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Degree
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.Submonoid
import TauCeti.Algebra.MonoidAlgebra.Supported

/-!
# Products of differences of variables and their leading monomials

Let `ι` be a finite type and `r` a relation on `ι`. In the ring of Laurent polynomials in variables
`X_a`, for `a : ι`, this file studies the product `∏ (X_a - X_b)` over the pairs with `r a b`. For
the relation `ε a ≠ ε b ∧ l b < l a`, with signs `ε`, it is the product `D` over the positive
noncompact roots of `U(p, q)`. Multiplying an elliptic orbital integral of a discrete series
coefficient by a power of `D` and by the product over the positive compact roots gives a Laurent
polynomial.

For an additive map `D` from the exponents to an ordered monoid with `D (X_b) < D (X_a)` whenever
`r a b`, the product of differences has a single monomial of highest level for `D`, the product of
the first terms `X_a`, and its coefficient is `1`: it lies in the monoid
`TauCeti.leadingMonomials` of `TauCeti.Algebra.MonoidAlgebra.Degree`.

## Main definitions and results

* `TauCeti.differenceProd`: the product of the differences `X_a - X_b` over the pairs with `r a b`.
* `TauCeti.differenceProd_mem_leadingMonomials`: its leading monomial.
* `TauCeti.nonneg_of_coeff_differenceProd_ne_zero`: its exponents are nonnegative.
* `TauCeti.differenceProd_eq_prod_mul`: reversing pairs of the relation changes the product by a
  sign.
* `TauCeti.coeff_differenceProd_comp_perm`: if the relation is asymmetric and a permutation
  preserves some orientation of the unordered pairs that it relates, then permuting the exponents
  by it does not change the coefficients of the product.

## Provenance

Adapted from `New.HCParam.rootProd`, `New.Orbital.rootProd_mem_leadingMonomials`,
`New.Orbital.torusEval_rootProd_noncompact` and `New.Orbital.torusEval_rootProd_noncompact_comp` in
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
  -- The Laurent polynomials with nonnegative exponents are the image of the monoid algebra of
  -- the nonnegative exponents, a subring.
  let P := AddSubmonoid.nonneg (ι → ℤ)
  have h_single (a : ι) :
      AddMonoidAlgebra.single (Pi.single a 1 : ι → ℤ) (1 : R) ∈
        (AddMonoidAlgebra.mapDomainRingHom R P.subtype).range :=
    P.mem_range_mapDomainRingHom_subtype.2
      (AddMonoidAlgebra.single_mem_supported 1 (Pi.single_nonneg.2 zero_le_one))
  have h_mem : differenceProd R r ∈ (AddMonoidAlgebra.mapDomainRingHom R P.subtype).range := by
    rw [differenceProd_def]
    exact prod_mem fun a _ ↦ prod_mem fun b _ ↦ sub_mem (h_single a) (h_single b)
  exact AddMonoidAlgebra.mem_supported.1 (P.mem_range_mapDomainRingHom_subtype.1 h_mem)
    (Finsupp.mem_support_iff.2 hγ)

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
