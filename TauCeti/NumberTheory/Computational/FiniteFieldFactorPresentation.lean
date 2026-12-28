/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TauCeti.FieldTheory.Finite.Irreducible.Rabin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.LinearCombination

/-!
# Factor presentations of polynomials over finite fields

Let `F` be a finite field and `f ∈ F[X]`. A *finite-field factor presentation* of `f` is finite
data presenting the factorization of `f` into irreducibles, together with proofs that check it: a
nonzero scalar `c ∈ F` and a list of pairs `(gᵢ, eᵢ)` with positive exponents `eᵢ` and pairwise
distinct `gᵢ`, such that

* every `gᵢ` satisfies Rabin's irreducibility conditions `Polynomial.RabinCriterion`, and in
  particular is monic;
* `f = C c * ∏ᵢ gᵢ ^ eᵢ` exactly.

Repeated factors are recorded by their exponents, not by repeating them in the list. The only
irreducibility certificates are Rabin's conditions, which consist of one divisibility and one
coprimality condition for each prime divisor of the degree.

Such a presentation is sound: `f` is nonzero, its leading coefficient is `c`, and the multiset
`∑ᵢ eᵢ • {gᵢ}` is Mathlib's `UniqueFactorizationMonoid.normalizedFactors f`. In particular any two
presentations of `f` have the same scalar and the same factor list up to order. Conversely every
nonzero polynomial over a finite field has a presentation, so a polynomial has one exactly when it
is nonzero.

## Main definitions

* `Polynomial.FiniteFieldFactorPresentation f`: a factor presentation of `f ∈ F[X]`, with its
  checks as proof fields.
* `Polynomial.FiniteFieldFactorPresentation.factorMultiset`: the multiset `∑ᵢ eᵢ • {gᵢ}` of
  presented factors, with multiplicity.

## Main results

* `Polynomial.FiniteFieldFactorPresentation.ne_zero`: only nonzero polynomials are presented.
* `Polynomial.FiniteFieldFactorPresentation.scalar_eq_leadingCoeff`: the scalar of a presentation
  is the leading coefficient of the presented polynomial.
* `Polynomial.FiniteFieldFactorPresentation.normalizedFactors_eq`: the presented factors, with
  multiplicity, are the normalized irreducible factors of `f` (soundness).
* `Polynomial.FiniteFieldFactorPresentation.factors_perm`: two presentations of the same polynomial
  have the same factor list up to order.
* `Polynomial.nonempty_finiteFieldFactorPresentation_iff`: a polynomial over a finite field has a
  factor presentation exactly when it is nonzero (completeness).

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §20.3, p. 527
  (factoring a polynomial into monic irreducibles) and Exercise 20.2(a), p. 524 (Rabin's test).
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Finite F]

/-- A *factor presentation* of a polynomial `f` over a finite field `F`: a nonzero scalar `c` and
a list of pairs `(gᵢ, eᵢ)`, with the `gᵢ` pairwise distinct, every exponent `eᵢ` positive and every
`gᵢ` certified irreducible by Rabin's conditions, such that `f = C c * ∏ᵢ gᵢ ^ eᵢ`. Repeated
factors are recorded by their exponents. -/
structure FiniteFieldFactorPresentation (f : F[X]) where
  /-- The scalar `c`, which is the leading coefficient of `f`. -/
  scalar : F
  /-- The scalar is nonzero. -/
  scalar_ne_zero : scalar ≠ 0
  /-- The factors `gᵢ` with their exponents `eᵢ`. -/
  factors : List (F[X] × ℕ)
  /-- The factors are pairwise distinct. -/
  nodup_map_fst : (factors.map Prod.fst).Nodup
  /-- Every exponent is positive. -/
  exponent_pos : ∀ p ∈ factors, 0 < p.2
  /-- Every factor satisfies Rabin's irreducibility conditions. -/
  rabinCriterion : ∀ p ∈ factors, RabinCriterion p.1
  /-- The exact identity `f = C c * ∏ᵢ gᵢ ^ eᵢ`. -/
  eq_C_mul_prod : f = C scalar * (factors.map fun p => p.1 ^ p.2).prod

namespace FiniteFieldFactorPresentation

variable {f : F[X]} (P : FiniteFieldFactorPresentation f)

/-- The multiset `∑ᵢ eᵢ • {gᵢ}` of factors of a presentation, each repeated as often as its
exponent says. -/
def factorMultiset : Multiset F[X] :=
  (P.factors : Multiset (F[X] × ℕ)).bind fun p => Multiset.replicate p.2 p.1

theorem factorMultiset_def :
    P.factorMultiset =
      (P.factors : Multiset (F[X] × ℕ)).bind fun p => Multiset.replicate p.2 p.1 := (rfl)

/-- A polynomial is in the factor multiset exactly when it is one of the listed factors. -/
@[simp]
theorem mem_factorMultiset {g : F[X]} : g ∈ P.factorMultiset ↔ g ∈ P.factors.map Prod.fst := by
  simp only [factorMultiset_def, Multiset.mem_bind, Multiset.mem_coe, Multiset.mem_replicate,
    List.mem_map]
  constructor
  · rintro ⟨p, hp, -, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (P.exponent_pos p hp).ne', rfl⟩

/-- The product of the factor multiset is the product `∏ᵢ gᵢ ^ eᵢ`. -/
theorem prod_factorMultiset :
    P.factorMultiset.prod = (P.factors.map fun p => p.1 ^ p.2).prod := by
  simp [factorMultiset_def, Multiset.prod_replicate]

/-- The pairs of a presentation are pairwise distinct. -/
theorem nodup_factors : P.factors.Nodup :=
  P.nodup_map_fst.of_map _

/-- The multiplicity of a listed factor in the factor multiset is its exponent. -/
theorem count_factorMultiset [DecidableEq F] {g : F[X]} {e : ℕ} (h : (g, e) ∈ P.factors) :
    P.factorMultiset.count g = e := by
  rw [factorMultiset_def, Multiset.count_bind, Multiset.map_coe, Multiset.sum_coe,
    ← List.sum_toFinset _ P.nodup_factors, Finset.sum_eq_single_of_mem (g, e)
      (List.mem_toFinset.2 h)]
  · simp
  · -- Another pair `(g', e')` has `g' ≠ g`, since the listed factors are distinct.
    rintro p hp hne
    rw [Multiset.count_replicate]
    exact ite_eq_right_iff.2 fun hg =>
      absurd (List.inj_on_of_nodup_map P.nodup_map_fst (List.mem_toFinset.1 hp) h hg) hne

/-- Every listed factor satisfies Rabin's conditions. -/
theorem rabinCriterion_of_mem {g : F[X]} (hg : g ∈ P.factors.map Prod.fst) :
    RabinCriterion g := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  exact P.rabinCriterion p hp

/-- Every listed factor is monic. -/
theorem monic_of_mem {g : F[X]} (hg : g ∈ P.factors.map Prod.fst) : g.Monic :=
  (P.rabinCriterion_of_mem hg).monic

/-- Every listed factor is irreducible. -/
theorem irreducible_of_mem {g : F[X]} (hg : g ∈ P.factors.map Prod.fst) : Irreducible g :=
  (rabin_iff_irreducible g (P.monic_of_mem hg)).1 (P.rabinCriterion_of_mem hg)

/-- The polynomial is the scalar times the product of the factor multiset. -/
theorem eq_C_mul_prod_factorMultiset : f = C P.scalar * P.factorMultiset.prod := by
  rw [prod_factorMultiset]
  exact P.eq_C_mul_prod

/-- The product `∏ᵢ gᵢ ^ eᵢ` of a presentation is monic. -/
theorem monic_prod : (P.factors.map fun p : F[X] × ℕ => p.1 ^ p.2).prod.Monic := by
  rw [← prod_factorMultiset]
  simpa using monic_multiset_prod_of_monic _ id fun g hg =>
    P.monic_of_mem (P.mem_factorMultiset.1 hg)

/-- Only nonzero polynomials have factor presentations. -/
theorem ne_zero (P : FiniteFieldFactorPresentation f) : f ≠ 0 := by
  rw [P.eq_C_mul_prod]
  exact mul_ne_zero (C_ne_zero.2 P.scalar_ne_zero) P.monic_prod.ne_zero

/-- The scalar of a presentation is the leading coefficient of the presented polynomial. In
particular any two presentations of the same polynomial have the same scalar. -/
@[simp]
theorem scalar_eq_leadingCoeff : P.scalar = f.leadingCoeff := by
  conv_rhs => rw [P.eq_C_mul_prod]
  rw [leadingCoeff_mul, leadingCoeff_C, P.monic_prod.leadingCoeff, mul_one]

/-- Two factor presentations of the same polynomial are equal as soon as their factor lists are:
the scalars agree by `scalar_eq_leadingCoeff`. -/
@[ext]
theorem ext {P Q : FiniteFieldFactorPresentation f} (h : P.factors = Q.factors) : P = Q := by
  have hs : P.scalar = Q.scalar := by rw [P.scalar_eq_leadingCoeff, Q.scalar_eq_leadingCoeff]
  cases P
  cases Q
  cases hs
  cases h
  rfl

/-- **Soundness of finite-field factor presentations**: the presented factors, repeated with
their exponents, are the normalized irreducible factors of the presented polynomial. -/
theorem normalizedFactors_eq [DecidableEq F] : normalizedFactors f = P.factorMultiset := by
  have hirr : ∀ g ∈ P.factorMultiset, Irreducible g :=
    fun g hg => P.irreducible_of_mem (P.mem_factorMultiset.1 hg)
  have hprod : P.factorMultiset.prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => (hirr 0 h0).ne_zero rfl
  conv_lhs => rw [P.eq_C_mul_prod_factorMultiset]
  rw [normalizedFactors_mul (C_ne_zero.2 P.scalar_ne_zero) hprod,
    normalizedFactors_of_isUnit (isUnit_C.2 P.scalar_ne_zero.isUnit), zero_add,
    normalizedFactors_prod_eq _ hirr]
  conv_rhs => rw [← Multiset.map_id P.factorMultiset]
  exact Multiset.map_congr rfl fun g hg =>
    (P.monic_of_mem (P.mem_factorMultiset.1 hg)).normalize_eq_self

/-- A polynomial is a normalized irreducible factor of `f` exactly when it is listed in a
presentation of `f`. -/
theorem mem_normalizedFactors_iff [DecidableEq F] {g : F[X]} :
    g ∈ normalizedFactors f ↔ g ∈ P.factors.map Prod.fst := by
  rw [P.normalizedFactors_eq, mem_factorMultiset]

/-- The multiplicity of a listed factor in the factorization of `f` is its exponent. -/
theorem count_normalizedFactors [DecidableEq F] {g : F[X]} {e : ℕ} (h : (g, e) ∈ P.factors) :
    (normalizedFactors f).count g = e := by
  rw [P.normalizedFactors_eq, P.count_factorMultiset h]

/-- Two factor presentations of the same polynomial list the same factors with the same
exponents, up to order. -/
theorem factors_perm (Q : FiniteFieldFactorPresentation f) : P.factors.Perm Q.factors := by
  classical
  -- A pair of one presentation is a pair of the other: the factor is a normalized factor of `f`,
  -- and both exponents are its multiplicity there.
  have key : ∀ P Q : FiniteFieldFactorPresentation f, ∀ p ∈ P.factors, p ∈ Q.factors := by
    rintro P Q ⟨g, e⟩ hp
    obtain ⟨⟨g', e'⟩, hq, rfl⟩ := List.mem_map.1
      ((Q.mem_normalizedFactors_iff).1 ((P.mem_normalizedFactors_iff).2
        (List.mem_map_of_mem (f := Prod.fst) hp)))
    rwa [← P.count_normalizedFactors hp, Q.count_normalizedFactors hq]
  exact (List.perm_ext_iff_of_nodup P.nodup_factors Q.nodup_factors).2
    fun p => ⟨key P Q p, key Q P p⟩

end FiniteFieldFactorPresentation

/-- **Completeness of finite-field factor presentations**: every nonzero polynomial over a finite
field has a factor presentation. Its factors are the distinct normalized irreducible factors, each
with its multiplicity as exponent. -/
theorem nonempty_finiteFieldFactorPresentation {f : F[X]} (hf : f ≠ 0) :
    Nonempty (FiniteFieldFactorPresentation f) := by
  classical
  set s := normalizedFactors f
  refine ⟨⟨f.leadingCoeff, leadingCoeff_ne_zero.2 hf, s.toFinset.toList.map fun g => (g, s.count g),
    ?_, ?_, ?_, ?_⟩⟩
  · rw [List.map_map]
    exact (Finset.nodup_toList _).map_on fun _ _ _ _ => id
  · simp only [List.mem_map, Finset.mem_toList, Multiset.mem_toFinset]
    rintro _ ⟨g, hg, rfl⟩
    exact Multiset.count_pos.2 hg
  · simp only [List.mem_map, Finset.mem_toList, Multiset.mem_toFinset]
    rintro _ ⟨g, hg, rfl⟩
    have hmonic : g.Monic :=
      ((Polynomial.mem_normalizedFactors_iff hf).1 hg).2.1
    exact (rabin_iff_irreducible g hmonic).2 (irreducible_of_normalized_factor g hg)
  · rw [List.map_map, Function.comp_def, Finset.prod_map_toList, ← Finset.prod_multiset_count,
      leadingCoeff_mul_prod_normalizedFactors]

/-- A polynomial over a finite field has a factor presentation exactly when it is nonzero. -/
@[simp]
theorem nonempty_finiteFieldFactorPresentation_iff {f : F[X]} :
    Nonempty (FiniteFieldFactorPresentation f) ↔ f ≠ 0 :=
  ⟨fun ⟨P⟩ => P.ne_zero, nonempty_finiteFieldFactorPresentation⟩

/-! ### Examples -/

/-- The polynomial `1` is presented by the scalar `1` and no factors. -/
example : FiniteFieldFactorPresentation (1 : F[X]) :=
  ⟨1, one_ne_zero, [], List.nodup_nil, by simp, by simp, by simp⟩

/-- The zero polynomial has no factor presentation. -/
example : ¬Nonempty (FiniteFieldFactorPresentation (0 : F[X])) := by simp

/-- `5` is prime, so `ZMod 5` is a field. -/
private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `ZMod 5`, `X ^ 2 + 1 = (X - 2) * (X - 3)`, each factor with exponent one. -/
noncomputable example : FiniteFieldFactorPresentation (X ^ 2 + 1 : (ZMod 5)[X]) where
  scalar := 1
  scalar_ne_zero := one_ne_zero
  factors := [(X - C 2, 1), (X - C 3, 1)]
  nodup_map_fst := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, and_true, not_false_eq_true, sub_right_inj, C_inj]
    decide
  exponent_pos := by simp
  rabinCriterion := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(rabin_iff_irreducible _ (monic_X_sub_C _)).2 (irreducible_X_sub_C _),
      (rabin_iff_irreducible _ (monic_X_sub_C _)).2 (irreducible_X_sub_C _)⟩
  eq_C_mul_prod := by
    have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← C_ofNat, show (5 : ZMod 5) = 0 from rfl, C_0]
    simp only [List.map_cons, List.map_nil, pow_one, List.prod_cons, List.prod_nil, mul_one,
      map_one, one_mul, C_ofNat]
    linear_combination (X - 1) * h5

/-- Over `ZMod 5`, no presentation of `X ^ 2 + 1` lists it as its own single factor: it has the
root `2`, so it is reducible and fails Rabin's conditions. -/
example (P : FiniteFieldFactorPresentation (X ^ 2 + 1 : (ZMod 5)[X])) :
    P.factors ≠ [(X ^ 2 + 1, 1)] := by
  intro h
  have hirr := P.irreducible_of_mem (g := X ^ 2 + 1) (by simp [h])
  have hdeg : (X ^ 2 + 1 : (ZMod 5)[X]).degree = 2 := by compute_degree!
  have := degree_eq_one_of_irreducible_of_root hirr (x := 2)
    (by simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; decide)
  rw [hdeg] at this
  exact absurd this (by decide)

end Polynomial
