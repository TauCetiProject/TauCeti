/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Prime

/-!
# Splitting from the degrees of irreducible factors, and evaluating split polynomials

A polynomial over a field splits as soon as each of its irreducible factors has degree at most
one. This is the converse of Mathlib's `Polynomial.Splits.natDegree_le_one_of_irreducible`, read
through divisibility; it is the form in which splitting is detected when only the irreducible
factors of a polynomial are under control, as in Kummer's theorem on the places above a place of
a function field.

Divisors over a domain of a mapped split polynomial descend up to a unit constant when the
mapped leading coefficient is a unit. This classifies units after polynomial localization
and scalar extension.

## Main results

* `Polynomial.Splits.of_forall_irreducible_dvd_natDegree_le_one`: a polynomial whose irreducible
  factors all have degree at most one splits.
* `Polynomial.Splits.eval₂_eq_prod_roots`: evaluated along any ring homomorphism, a split
  polynomial is its leading coefficient times the product of the linear factors over its roots.
* `Polynomial.Splits.eval_root_derivative_eq_leadingCoeff_mul`: at a root `x`, the derivative of a
  split polynomial is its leading coefficient times the product of `x - a` over the other roots.
* `Polynomial.Splits.eq_C_mul_prod_roots_of_coeff_zero_ne_zero`: a split polynomial with nonzero
  constant coefficient is that coefficient times the product of the factors `1 - α⁻¹ X` over its
  roots `α`.
* `Polynomial.Splits.eq_prod_roots_of_coeff_zero_eq_one`: the case of constant coefficient `1`,
  where the polynomial is the product of the factors `1 - α⁻¹ X` alone.
* `Polynomial.Splits.exists_eq_prod_X_sub_C`, `Polynomial.Splits.exists_eq_prod_X_sub_C_units`,
  and `Polynomial.Splits.exists_injective_eq_prod_X_sub_C_units`: over a commutative ring `R`, a
  split monic polynomial factors as a product of `natDegree` linear factors `X - C (a i)` indexed
  by `a : Fin f.natDegree → R`, with `a` taking values in `Rˣ` when `f.coeff 0` is a unit and
  injective when `f` is squarefree.
* `Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C`: over an integral domain `R`, the root
  tuple of a finite product `∏ i, (X - C (y i))` is unique up to permutation.
* `Polynomial.Splits.eval_nonpos_of_forall_mem_erase_le`: over an ordered domain, a split
  polynomial with nonnegative leading coefficient is nonpositive between its largest root and the
  remaining ones.
* `Polynomial.Splits.exists_eq_C_mul_map_of_dvd_map`: descent up to a unit constant of divisors
  of mapped split polynomials whose mapped leading coefficient is a unit.
* `Units.exists_pow_eq_of_splits`: a unit `a` is an `m`-th power of a unit when `Xᵐ - a` splits.

## Provenance

* `Polynomial.Splits.exists_eq_prod_X_sub_C_units` and
  `Polynomial.Splits.exists_injective_eq_prod_X_sub_C_units` are adapted from
  `src/Lib/LocalGL/Green/LabelCharacters.lean` in `grh-lean` (`https://github.com/lsernau/grh-lean`,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.IsLabel.exists_eq_prod_charName_of_splits`,
  generalized from finite fields to commutative rings with unit constant term.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

/-- **A polynomial whose irreducible factors are linear splits.** -/
theorem Splits.of_forall_irreducible_dvd_natDegree_le_one {f : K[X]}
    (h : ∀ g : K[X], Irreducible g → g ∣ f → g.natDegree ≤ 1) : f.Splits := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact .zero
  | unit u hu => exact hu.splits
  | mul a i _ hi ih =>
    exact (Splits.of_natDegree_le_one (h i hi (dvd_mul_right i a))).mul
      (ih fun g hg hga ↦ h g hg (hga.mul_left i))

/-- **Evaluating a split polynomial along a ring homomorphism**: the value at `x` is the image of
the leading coefficient times the product of `x - φ a` over the roots `a`. This is
`Polynomial.Splits.eval_eq_prod_roots` with the evaluation taking place in another ring. -/
theorem Splits.eval₂_eq_prod_roots {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {f : R[X]} (hf : f.Splits) (φ : R →+* S) (x : S) :
    f.eval₂ φ x = φ f.leadingCoeff * (f.roots.map fun a ↦ x - φ a).prod := by
  conv_lhs => rw [hf.eq_prod_roots]
  simp [eval₂_multiset_prod]

/-- **The derivative of a split polynomial at a root** `x` is the leading coefficient times the
product of `x - a` over the other roots `a`, the multiplicity of `x` reduced by one. This is
`Polynomial.Splits.eval_root_derivative` without the hypothesis that `f` is monic. -/
theorem Splits.eval_root_derivative_eq_leadingCoeff_mul {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : R[X]} (hf : f.Splits) {x : R} (hx : x ∈ f.roots) :
    f.derivative.eval x = f.leadingCoeff * ((f.roots.erase x).map (x - ·)).prod := by
  conv_lhs => rw [hf.eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hx]

/-- **A split polynomial with nonzero constant coefficient** is that coefficient times the product
of the factors `1 - α⁻¹ X` over its roots `α`, counted with multiplicity. This is the
normalisation of `Polynomial.Splits.eq_prod_roots` at `0` rather than at the leading
coefficient. -/
theorem Splits.eq_C_mul_prod_roots_of_coeff_zero_ne_zero {f : K[X]} (hf : f.Splits)
    (h0 : f.coeff 0 ≠ 0) : f = C (f.coeff 0) * (f.roots.map fun α ↦ 1 - C α⁻¹ * X).prod := by
  have hne : ∀ α ∈ f.roots, α ≠ 0 := by
    rintro α hα rfl
    simp_all [coeff_zero_eq_eval_zero]
  have hlc : f.coeff 0 = f.leadingCoeff * (f.roots.map (-·)).prod := by
    simpa [coeff_zero_eq_eval_zero] using hf.eval_eq_prod_roots 0
  -- `1 - α⁻¹ X = (-α)⁻¹ (X - α)`, and the value of `f` at `0` absorbs the factors `(-α)⁻¹`.
  have hfac : (f.roots.map fun α ↦ 1 - C α⁻¹ * X) =
      f.roots.map fun α ↦ C (-α)⁻¹ * (X - C α) :=
    Multiset.map_congr rfl fun α hα ↦ by
      simp [mul_sub, ← C_mul, hne α hα, inv_neg, neg_add_eq_sub]
  rw [hfac, Multiset.prod_map_mul, Multiset.prod_hom' _ C, Multiset.prod_map_inv, ← mul_assoc,
    ← C_mul, hlc, mul_inv_cancel_right₀ (right_ne_zero_of_mul (hlc ▸ h0))]
  exact hf.eq_prod_roots

/-- **A split polynomial with constant coefficient `1`** is the product of the factors
`1 - α⁻¹ X` over its roots `α`, counted with multiplicity. -/
theorem Splits.eq_prod_roots_of_coeff_zero_eq_one {f : K[X]} (hf : f.Splits)
    (h0 : f.coeff 0 = 1) : f = (f.roots.map fun α ↦ 1 - C α⁻¹ * X).prod := by
  simpa [h0] using hf.eq_C_mul_prod_roots_of_coeff_zero_ne_zero (by simp [h0])

/-- **A split monic polynomial** over a commutative ring factors as a product of `f.natDegree`
linear factors `X - C (a i)` indexed by `a : Fin f.natDegree → R`. -/
theorem Splits.exists_eq_prod_X_sub_C {R : Type*} [CommRing R] {f : R[X]}
    (hf_splits : f.Splits) (hf_monic : f.Monic) :
    ∃ a : Fin f.natDegree → R, f = ∏ i : Fin f.natDegree, (X - C (a i)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hf_splits
  have hf_prod : f = (s.map fun r ↦ X - C r).prod := by
    simpa [hf_monic.leadingCoeff] using hs
  have hlen : s.toList.length = f.natDegree := by
    rw [hf_prod, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.length_toList]
  let r : Fin f.natDegree → R := fun i ↦ s.toList.get (i.cast hlen.symm)
  refine ⟨r, ?_⟩
  conv_lhs => rw [hf_prod]
  rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  exact congrArg List.prod (List.ext_getElem (by simp [hlen]) fun n hn _ ↦ by simp [r])

/-- **A split monic polynomial with unit constant term** over a commutative ring factors as a
product of `f.natDegree` linear factors `X - C (a i : R)` indexed by units
`a : Fin f.natDegree → Rˣ`. -/
theorem Splits.exists_eq_prod_X_sub_C_units {R : Type*} [CommRing R] {f : R[X]}
    (hf_splits : f.Splits) (hf_monic : f.Monic) (hf_coeff : IsUnit (f.coeff 0)) :
    ∃ a : Fin f.natDegree → Rˣ, f = ∏ i : Fin f.natDegree, (X - C (a i : R)) := by
  obtain ⟨r, hfac⟩ := hf_splits.exists_eq_prod_X_sub_C hf_monic
  have hunit (i : Fin f.natDegree) : IsUnit (r i) := by
    have hroot : f.IsRoot (r i) := by
      rw [IsRoot, hfac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact isUnit_of_dvd_unit hroot.dvd_coeff_zero hf_coeff
  exact ⟨fun i ↦ (hunit i).unit, by simpa only [IsUnit.unit_spec] using hfac⟩

/-- **Uniqueness of linear factorization up to permutation.** Over an integral domain `R`, if two
finite products `∏ i, (X - C (y i))` and `∏ i, (X - C (y' i))` are equal, then `y'` is a
permutation of `y`. -/
theorem exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C
    {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι]
    {y y' : ι → R}
    (h : ∏ i : ι, (X - C (y i)) = ∏ i : ι, (X - C (y' i))) :
    ∃ σ : Equiv.Perm ι, ∀ i : ι, y' i = y (σ i) := by
  classical
  have hroots : Finset.univ.val.map y' = Finset.univ.val.map y := by
    have hprod (f : ι → R) :
        ∏ i : ι, (X - C (f i)) = ((Finset.univ.val.map f).map fun t ↦ X - C t).prod := by
      simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map y'),
      ← roots_multiset_prod_X_sub_C (Finset.univ.val.map y),
      ← hprod y', ← hprod y, h]
  have hfib (a : R) :
      Fintype.card {i : ι // y' i = a} = Fintype.card {i : ι // y i = a} := by
    have hc := congrArg (Multiset.count a) hroots
    simpa [Multiset.count_map, Fintype.card_subtype, eq_comm, Finset.card_def] using hc
  exact ⟨Equiv.ofFiberEquiv (fun a ↦ Fintype.equivOfCardEq (hfib a)), fun i ↦
    (Equiv.ofFiberEquiv_map (fun a ↦ Fintype.equivOfCardEq (hfib a)) i).symm⟩

/-- **A split monic squarefree polynomial with unit constant term** over a commutative ring factors
as a product of distinct linear factors `X - C (a i : R)` indexed by units
`a : Fin f.natDegree → Rˣ`. -/
theorem Splits.exists_injective_eq_prod_X_sub_C_units {R : Type*} [CommRing R]
    {f : R[X]} (hf_splits : f.Splits) (hf_monic : f.Monic) (hf_sqfree : Squarefree f)
    (hf_coeff : IsUnit (f.coeff 0)) :
    ∃ a : Fin f.natDegree → Rˣ,
      Function.Injective a ∧ f = ∏ i : Fin f.natDegree, (X - C (a i : R)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · refine ⟨fun _ ↦ 1, fun i ↦ ?_, Subsingleton.elim _ _⟩
    rw [Subsingleton.elim f 0, natDegree_zero] at i
    exact i.elim0
  obtain ⟨a, ha⟩ := hf_splits.exists_eq_prod_X_sub_C_units hf_monic hf_coeff
  refine ⟨a, fun i j hij ↦ ?_, ha⟩
  by_contra hne
  have hdvd : (X - C (a i : R)) * (X - C (a i : R)) ∣ f := by
    rw [ha]
    have hpair : (X - C (a i : R)) * (X - C (a i : R)) =
        ∏ l ∈ ({i, j} : Finset _), (X - C (a l : R)) := by
      rw [Finset.prod_pair hne, hij]
    rw [hpair]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  exact not_isUnit_X_sub_C (a i : R) (hf_sqfree _ hdvd)

section Order

variable {R : Type*} [CommRing R] [IsDomain R] [PartialOrder R] [IsOrderedRing R] {f : R[X]}
  {x : R}

/-- **Sign between the two largest roots.** A split polynomial with nonnegative leading
coefficient is nonpositive at every point `x` that lies below one of its roots `a` and above all
the other roots, `a` itself counted once less. -/
theorem Splits.eval_nonpos_of_forall_mem_erase_le [DecidableEq R] (hf : f.Splits)
    (hlc : 0 ≤ f.leadingCoeff) {a : R} (ha : a ∈ f.roots) (hxa : x ≤ a)
    (hx : ∀ b ∈ f.roots.erase a, b ≤ x) : f.eval x ≤ 0 := by
  rw [hf.eval_eq_prod_roots, ← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons]
  refine mul_nonpos_of_nonneg_of_nonpos hlc
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxa) (Multiset.prod_nonneg fun c hc ↦ ?_))
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
  exact sub_nonneg.2 (hx b hb)

end Order

end Polynomial

open Polynomial

/-- A divisor of a split polynomial mapped to a domain descends up to a unit constant when
its mapped leading coefficient is a unit. -/
theorem Polynomial.Splits.exists_eq_C_mul_map_of_dvd_map
    {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    {i : R →+* A} {f : R[X]} (hsplit : f.Splits) (hu : IsUnit (i f.leadingCoeff))
    {p : A[X]} (hp : p ∣ f.map i) :
    ∃ u : Aˣ, ∃ factor : R[X], factor ∣ f ∧ p = C (u : A) * factor.map i := by
  classical
  obtain ⟨roots, hroots⟩ := splits_iff_exists_multiset.mp hsplit
  let l := roots.toList
  have hlist : (List.ofFn fun j : Fin l.length ↦ X - C (l.get j)) =
      l.map (fun x ↦ X - C x) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      congrArg (List.map fun x : R ↦ X - C x) (List.ofFn_get l)
  have hf : f = C f.leadingCoeff * ∏ j : Fin l.length, (X - C (l.get j)) := by
    rw [← List.prod_ofFn, hlist]
    simpa [l, ← Multiset.prod_coe, ← Multiset.map_coe] using hroots
  have hmap : f.map i = C (i f.leadingCoeff) *
      ∏ j : Fin l.length, (X - C (i (l.get j))) := by
    conv_lhs => rw [hf]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_sub, map_X]
  obtain ⟨q, hq⟩ := hp
  obtain ⟨t, u, b, c, _, _, hbc, hp, _⟩ :=
    mul_eq_mul_prime_prod (s := Finset.univ)
      (p := fun j : Fin l.length ↦ X - C (i (l.get j)))
      (fun j _ ↦ prime_X_sub_C _) (by simpa [hmap] using hq.symm)
  have hb : IsUnit b := isUnit_of_dvd_unit ⟨c, hbc⟩ (hu.map C)
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hb
  refine ⟨ha.unit, ∏ j ∈ t, (X - C (l.get j)), ?_, ?_⟩
  · rw [hf]
    exact (Finset.prod_dvd_prod_of_subset t Finset.univ _ (Finset.subset_univ t)).mul_left _
  · simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, IsUnit.unit_spec] using hp

/-- **Roots of units from splitting.** If `m ≠ 0` and `Xᵐ - a` splits for a unit `a` of a
commutative ring, then `a` is the `m`-th power of a unit. -/
theorem Units.exists_pow_eq_of_splits {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {a : Rˣ}
    (h : (X ^ m - C (a : R)).Splits) : ∃ v : Rˣ, v ^ m = a := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := h.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hm)]
    exact_mod_cast hm)
  rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hc
  obtain ⟨v, rfl⟩ := (isUnit_pow_iff hm).1 (hc ▸ a.isUnit)
  exact ⟨v, Units.ext (by simpa using hc)⟩
