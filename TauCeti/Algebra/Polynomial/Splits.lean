/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Data.Fintype.Fiber.Basic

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

The derivative of a split polynomial `f` is the sum of the quotients `f / (X - a)` over its roots,
and the remainder of `f' g` modulo `f` is `∑ g(a) · f / (X - a)`: the polynomial form of the
partial fraction decomposition of the logarithmic derivative `f' / f = ∑ 1 / (X - a)` multiplied
by `g`.

## Main results

* `Polynomial.Splits.of_forall_irreducible_dvd_natDegree_le_one`: a polynomial whose irreducible
  factors all have degree at most one splits.
* `Polynomial.Splits.of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow`: if every irreducible
  polynomial has degree a power of `p`, every polynomial of degree less than `p` splits.
* `Polynomial.Splits.induction_on_X_sub_C_mul`: induction on a nonzero split polynomial by
  splitting off one linear factor `X - C z` at a time.
* `Polynomial.Splits.dvd_of_forall_exists_dvd_mul`: divisibility by a split polynomial can be
  checked at each of its roots, up to a factor that does not vanish there.
* `Polynomial.Splits.dvd_of_comp_mul_eq_comp_mul`: a split `q` divides `p` if `p / q` is invariant
  under a substitution whose iterates move every root of `q` off the roots of `q`.
* `Polynomial.Splits.eval₂_eq_prod_roots`: evaluated along any ring homomorphism, a split
  polynomial is its leading coefficient times the product of the linear factors over its roots.
* `Polynomial.Splits.exists_isRoot_of_eval₂_eq_zero`: a root in a domain of the image of a split
  polynomial, whose leading coefficient does not map to zero, is the image of a root.
* `Polynomial.Splits.map_aroots_algHom`: the roots of a polynomial split over `A` in a domain `B`
  are the images of its roots in `A` under any algebra homomorphism `A →ₐ B`.
* `Polynomial.Splits.eq_of_roots_eq_of_leadingCoeff_eq`: split polynomials over a domain with the
  same roots and leading coefficient are equal.
* `Polynomial.Splits.exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity`: divisibility of
  all root multiplicities by `n` gives a monic `n`th power up to the leading coefficient.
* `Polynomial.Splits.eq_C_leadingCoeff_mul_X_sub_C_pow_of_forall_mem_roots`: a split polynomial
  whose roots are all `a` is its leading coefficient times a power of `X - a`.
* `Polynomial.Splits.eq_X_sub_C_pow_of_forall_mem_roots`: a split monic polynomial over a domain
  whose roots are all `a` is `(X - a) ^ natDegree`.
* `Polynomial.Splits.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero`,
  `Polynomial.Splits.sum_aroots_of_monic`: a polynomial over `R` which splits over a domain `A` has
  `natDegree` roots in `A` if its leading coefficient does not vanish in `A`; if it is monic, their
  sum is the image of `-nextCoeff`.
* `Polynomial.Splits.exists_eq_C_leadingCoeff_mul_prod_and_card_eq_natDegree`: over a
  commutative semiring, a split polynomial is its leading coefficient times `natDegree` linear
  factors `X + C x`.
* `Polynomial.Splits.exists_splits_natDegree_le_and_prod_eq`: over a commutative semiring, a split
  polynomial of degree at most `Σ_{i ∈ s} d_i`, with `s` nonempty, is a product of split
  polynomials of degrees at most `d_i`.
* `Polynomial.Splits.eval_root_derivative_eq_leadingCoeff_mul`: at a root `x`, the derivative of a
  split polynomial is its leading coefficient times the product of `x - a` over the other roots.
* `Polynomial.Splits.derivative_eq_sum_roots_divByMonic`: the derivative of a split polynomial is
  the sum of the quotients `f / (X - a)` over its roots `a`.
* `Polynomial.Splits.derivative_mul_mod_eq_sum_roots`: the remainder of `f' g` modulo a split `f`
  is `∑ g(a) · f / (X - a)` over the roots `a` of `f`.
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

/-- **Small polynomials split when irreducible degrees are powers of `p`.** If every irreducible
polynomial over `K` has degree a power of `p`, every polynomial of degree less than `p` splits:
each irreducible factor has degree a power of `p` below `p`, which is `1`. -/
theorem Splits.of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow {p : ℕ}
    (hK : ∀ g : K[X], Irreducible g → ∃ k, g.natDegree = p ^ k) {f : K[X]}
    (hf : f.natDegree < p) : f.Splits := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact .zero
  refine Splits.of_forall_irreducible_dvd_natDegree_le_one fun g hg hgf ↦ ?_
  obtain ⟨k, hk⟩ := hK g hg
  have hle : g.natDegree ≤ f.natDegree := natDegree_le_of_dvd hgf hf0
  rcases k with _ | k
  · rw [hk, pow_zero]
  · have : p ≤ p ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero p
    omega

/-- **Induction along the roots of a split polynomial.** A property of the nonzero constants that
passes from every nonzero split polynomial `q` to `(X - C z) * q` holds for every nonzero split
polynomial. -/
@[elab_as_elim]
theorem Splits.induction_on_X_sub_C_mul {motive : K[X] → Prop} {p : K[X]} (hs : p.Splits)
    (hp : p ≠ 0) (hC : ∀ c : K, c ≠ 0 → motive (C c))
    (hmul : ∀ (z : K) (q : K[X]), q ≠ 0 → q.Splits → motive q → motive ((X - C z) * q)) :
    motive p := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with | _ d ih
  by_cases hd0 : p.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd0
    exact hC c (C_ne_zero.mp hp)
  obtain ⟨z, hz⟩ := exists_isRoot_of_roots_ne_zero (hs.roots_ne_zero hd0)
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hz
  have hq := right_ne_zero_of_mul hp
  have hqs := hs.of_dvd hp (dvd_mul_left q (X - C z))
  have hlt : q.natDegree < d := by
    rw [← hd, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C]
    omega
  exact hmul z q hq hqs (ih _ hlt hqs hq rfl)

/-- **Divisibility by a split polynomial is local at its roots.** A split polynomial `q` divides
`p` as soon as, for each root `a` of `q`, it divides some multiple `v * p` with `v(a) ≠ 0`. -/
theorem Splits.dvd_of_forall_exists_dvd_mul {p q : K[X]} (hq : q.Splits)
    (h : ∀ a, q.IsRoot a → ∃ v : K[X], ¬v.IsRoot a ∧ q ∣ v * p) : q ∣ p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · exact dvd_zero q
  have hmul {v : K[X]} {a : K} (hv : ¬v.IsRoot a) : v * p ≠ 0 :=
    mul_ne_zero (by rintro rfl; exact hv eval_zero) hp
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain ⟨v, hv, hdvd⟩ := h 0 eval_zero
    exact absurd (zero_dvd_iff.1 hdvd) (hmul hv)
  rw [hq.dvd_iff_roots_le_roots hq0 hp, Multiset.le_iff_count]
  intro a
  rw [count_roots, count_roots]
  by_cases ha : q.IsRoot a
  · obtain ⟨v, hv, hdvd⟩ := h a ha
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd (hmul hv) hdvd a
    rwa [rootMultiplicity_mul (hmul hv), rootMultiplicity_eq_zero hv, zero_add] at hle
  · rw [rootMultiplicity_eq_zero ha]
    exact Nat.zero_le _

/-- **Divisibility from invariance of a quotient.** Let `q` be a split polynomial, and suppose that
`p / q` is invariant under a substitution `r`, in the form `p(r(X)) q(X) = q(r(X)) p(X)`. If
iterating `r` moves each root of `q` to a point which is not a root of `q`, then `q ∣ p`. -/
theorem Splits.dvd_of_comp_mul_eq_comp_mul {p q r : K[X]} (hq : q.Splits)
    (h : p.comp r * q = q.comp r * p)
    (horb : ∀ a, q.IsRoot a → ∃ s : ℕ, ¬q.IsRoot (r.eval^[s] a)) : q ∣ p := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs⟩ := horb 0 eval_zero
    exact hs eval_zero
  refine hq.dvd_of_forall_exists_dvd_mul fun a ha ↦ ?_
  obtain ⟨s, hs⟩ := horb a ha
  rcases eq_or_ne r.natDegree 0 with hr | hr
  · -- A constant `r` moves `a` to its value, so that value is not a root of `q`.
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hr
    refine ⟨q.comp (C c), fun hc ↦ ?_, p.comp (C c), by rw [← h, mul_comm]⟩
    cases s with
    | zero => exact hs ha
    | succ s => exact hs (by simpa [IsRoot, Function.iterate_succ_apply', eval_comp] using hc)
  -- The relation holds for every iterate of `r`.
  have hiter (s : ℕ) : p.comp (r.comp^[s] X) * q = q.comp (r.comp^[s] X) * p := by
    induction s with
    | zero => simp [mul_comm]
    | succ s ih =>
      have hdeg : 0 < (r.comp^[s] X).natDegree := by
        simpa [natDegree_iterate_comp] using pow_pos (Nat.pos_of_ne_zero hr) s
      have hne : q.comp (r.comp^[s] X) ≠ 0 := fun h0 ↦
        hq0 (comp_left_injective hdeg (h0.trans zero_comp.symm))
      have hs := congrArg (fun f : K[X] ↦ f.comp (r.comp^[s] X)) h
      simp only [mul_comp, comp_assoc, ← Function.iterate_succ_apply' r.comp] at hs
      refine mul_left_cancel₀ hne ?_
      linear_combination q * hs + q.comp (r.comp^[s + 1] X) * ih
  refine ⟨q.comp (r.comp^[s] X), ?_, p.comp (r.comp^[s] X), by rw [← hiter s, mul_comm]⟩
  rwa [IsRoot, eval_comp, iterate_comp_eval, eval_X]

/-- **Evaluating a split polynomial along a ring homomorphism**: the value at `x` is the image of
the leading coefficient times the product of `x - φ a` over the roots `a`. This is
`Polynomial.Splits.eval_eq_prod_roots` with the evaluation taking place in another ring. -/
theorem Splits.eval₂_eq_prod_roots {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {f : R[X]} (hf : f.Splits) (φ : R →+* S) (x : S) :
    f.eval₂ φ x = φ f.leadingCoeff * (f.roots.map fun a ↦ x - φ a).prod := by
  conv_lhs => rw [hf.eq_prod_roots]
  simp [eval₂_multiset_prod]

/-- **Lifting roots of split polynomials.** Let `p` split over a commutative ring `R`, and let `f`
map `R` to a domain. If the leading coefficient of `p` does not map to zero, then every root of the
image of `p` is the image of a root of `p` in `R`. -/
theorem Splits.exists_isRoot_of_eval₂_eq_zero {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {p : R[X]} (hp : p.Splits) (f : R →+* S) (hf : f p.leadingCoeff ≠ 0) {x : S}
    (hx : p.eval₂ f x = 0) : ∃ a : R, p.IsRoot a ∧ f a = x := by
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.1 hp
  rw [hs] at hx
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ s, x = f a := by
    simpa [eval₂_multiset_prod, Multiset.prod_eq_zero_iff, hf, sub_eq_zero] using hx
  refine ⟨a, ?_, hax.symm⟩
  rw [hs]
  exact root_mul_left_of_isRoot _ (isRoot_multiset_prod_X_sub_C_of_mem ha)

/-- **Roots along an algebra homomorphism.** If `f` splits over the field `A`, then for every
`R`-algebra homomorphism `g : A →ₐ[R] B` into a domain, the roots of `f` in `B` are the images under
`g` of its roots in `A`. This is `Polynomial.Splits.map_aroots_algebraMap` for an arbitrary algebra
homomorphism in place of a scalar tower; for instance, the roots in any algebraically closed field
are the images of those in an algebraic closure. -/
theorem Splits.map_aroots_algHom {R A B : Type*} [CommRing R] [Field A] [Algebra R A] [CommRing B]
    [IsDomain B] [Algebra R B] {f : R[X]} (hf : (f.map (algebraMap R A)).Splits)
    (g : A →ₐ[R] B) : (f.aroots A).map g = f.aroots B := by
  rw [aroots_def, aroots_def, ← g.comp_algebraMap, ← map_map, ← g.coe_toRingHom,
    ← hf.roots_map]

/-- **A split polynomial is determined by its roots and leading coefficient**: two split
polynomials over a domain with the same root multiset and the same leading coefficient are
equal. -/
theorem Splits.eq_of_roots_eq_of_leadingCoeff_eq {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} (hf : f.Splits) (hg : g.Splits) (hr : f.roots = g.roots)
    (hl : f.leadingCoeff = g.leadingCoeff) : f = g := by
  rw [hf.eq_prod_roots, hg.eq_prod_roots, hr, hl]

/-- Over a domain, if `n` divides the multiplicity of every root of a polynomial `p` that splits,
then `p` is its leading coefficient times the `n`th power of a monic polynomial. -/
theorem Splits.exists_eq_C_leadingCoeff_mul_pow_of_dvd_rootMultiplicity {R : Type*}
    [CommRing R] [IsDomain R] {p : R[X]} (hp : p.Splits) {n : ℕ}
    (h : ∀ x, n ∣ p.rootMultiplicity x) :
    ∃ q : R[X], q.Monic ∧ p = C p.leadingCoeff * q ^ n := by
  classical
  obtain ⟨s, hs⟩ := Multiset.exists_smul_of_dvd_count p.roots (k := n) fun x _ ↦ by
    rw [count_roots]
    exact h x
  refine ⟨(s.map (X - C ·)).prod, monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a, ?_⟩
  conv_lhs => rw [hp.eq_prod_roots, hs, Multiset.map_nsmul, Multiset.prod_nsmul]

/-- A split polynomial whose roots are all `a` is its leading coefficient times a power of
`X - C a`. -/
theorem Splits.eq_C_leadingCoeff_mul_X_sub_C_pow_of_forall_mem_roots {R : Type*}
    [CommRing R] [IsDomain R] {f : R[X]} (hf : f.Splits) {a : R} (h : ∀ x ∈ f.roots, x = a) :
    f = C f.leadingCoeff * (X - C a) ^ f.natDegree := by
  conv_lhs => rw [hf.eq_prod_roots, Multiset.eq_replicate_card.2 h,
    Multiset.map_replicate, Multiset.prod_replicate, ← hf.natDegree_eq_card_roots]

/-- **A split monic polynomial with a single root**: if every root of `f` is `a`, then `f` is
`(X - a) ^ f.natDegree`. -/
theorem Splits.eq_X_sub_C_pow_of_forall_mem_roots {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.Splits) (hm : f.Monic) {a : R} (h : ∀ x ∈ f.roots, x = a) :
    f = (X - C a) ^ f.natDegree := by
  simpa [hm.leadingCoeff] using hf.eq_C_leadingCoeff_mul_X_sub_C_pow_of_forall_mem_roots h

/-- If `f` splits over a domain `A` in which its leading coefficient does not vanish, then `f` has
`f.natDegree` roots in `A`, counted with multiplicity. -/
theorem Splits.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero {R A : Type*} [CommRing R]
    [CommRing A] [IsDomain A] [Algebra R A] {f : R[X]} (hf : (f.map (algebraMap R A)).Splits)
    (hlc : algebraMap R A f.leadingCoeff ≠ 0) : (f.aroots A).card = f.natDegree := by
  rw [aroots_def, ← hf.natDegree_eq_card_roots, natDegree_map_of_leadingCoeff_ne_zero _ hlc]

/-- If a monic polynomial `f` splits over a domain `A`, then the sum of its roots in `A`, counted
with multiplicity, is the image of `-f.nextCoeff`. -/
theorem Splits.sum_aroots_of_monic {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {f : R[X]} (hf : (f.map (algebraMap R A)).Splits) (hm : f.Monic) :
    (f.aroots A).sum = -algebraMap R A f.nextCoeff := by
  rw [← nextCoeff_map_of_leadingCoeff_ne_zero (p := f) (algebraMap R A) (by simp [hm.leadingCoeff]),
    hf.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _), neg_neg, aroots_def]

/-- A product of linear factors `X + C x` over a multiset `m` splits and has degree at most
the cardinality of `m`. -/
private theorem splits_prod_X_add_C_and_natDegree_le {R : Type*} [CommSemiring R]
    (m : Multiset R) : ((m.map fun x ↦ X + C x).prod).Splits ∧
      ((m.map fun x ↦ X + C x).prod).natDegree ≤ m.card := by
  refine ⟨Splits.multisetProd fun f hf ↦ ?_, natDegree_multiset_prod_X_add_C_le m⟩
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hf
  exact Splits.X_add_C x

/-- **A split polynomial is its leading coefficient times `natDegree` linear factors.** Over a
commutative semiring, a split polynomial `P` is `C P.leadingCoeff` times a product of factors
`X + C x` over a multiset with `P.natDegree` elements. This is Mathlib's
`Polynomial.splits_iff_exists_multiset'` with the number of linear factors recorded. -/
theorem Splits.exists_eq_C_leadingCoeff_mul_prod_and_card_eq_natDegree {R : Type*}
    [CommSemiring R] {P : R[X]} (hP : P.Splits) : ∃ m : Multiset R,
      P = C P.leadingCoeff * (m.map fun x ↦ X + C x).prod ∧ m.card = P.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact ⟨0, by simp, by simp⟩
  have : Nontrivial R := nontrivial_iff.mp (nontrivial_of_ne P 0 hP0)
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hP
  have hmon : (m.map fun x ↦ X + C x).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun x _ ↦ monic_X_add_C x
  refine ⟨m, hm, ?_⟩
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  conv_rhs => rw [hm, mul_comm, hmon.natDegree_mul' (by simpa using hc), natDegree_C, add_zero,
    natDegree_multiset_prod_of_monic _ fun f hf ↦ by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hf
      exact monic_X_add_C x]
  simp

/-- **Distributing a split polynomial among degree bounds.** Over a commutative semiring, a split
polynomial of degree at most `Σ_{i ∈ s} d_i`, with `s` nonempty, is a product of split polynomials
`p_i` of degrees at most `d_i`. This is the order-free analogue, for split polynomials, of
`Polynomial.exists_natDegree_le_and_prod_eq_iff` over a real closed field. -/
theorem Splits.exists_splits_natDegree_le_and_prod_eq {R ι : Type*} [CommSemiring R]
    {s : Finset ι} (hs : s.Nonempty) {d : ι → ℕ} {P : R[X]} (hP : P.Splits)
    (hdeg : P.natDegree ≤ ∑ i ∈ s, d i) :
    ∃ p : ι → R[X], (∀ i ∈ s, (p i).Splits ∧ (p i).natDegree ≤ d i) ∧ ∏ i ∈ s, p i = P := by
  classical
  -- Each factor takes as many linear factors as its bound allows, and the leading coefficient
  -- goes with the remaining ones. The distribution of the linear factors follows that of the
  -- roots in the proof of `Polynomial.exists_natDegree_le_and_prod_eq_iff` and its private helper
  -- `exists_mul_eq`.
  obtain ⟨m, hPm, hm⟩ := hP.exists_eq_C_leadingCoeff_mul_prod_and_card_eq_natDegree
  replace hm := hm.le.trans hdeg
  rw [hPm]
  generalize P.leadingCoeff = c
  clear hP hdeg hPm
  induction hs using Finset.Nonempty.cons_induction generalizing m with
  | singleton a =>
    refine ⟨fun _ ↦ C c * (m.map fun x ↦ X + C x).prod, fun i hi ↦ ?_, by simp⟩
    obtain rfl := Finset.mem_singleton.mp hi
    have hlin := splits_prod_X_add_C_and_natDegree_le m
    exact ⟨hlin.1.C_mul c, (natDegree_C_mul_le _ _).trans (hlin.2.trans (by simpa using hm))⟩
  | cons a s ha _ ih =>
    rw [Finset.sum_cons] at hm
    -- The factor at `a` takes a sub-multiset `t` of `min (d a) #m` linear factors.
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [Multiset.card_powersetCard]; exact Nat.choose_pos (min_le_right _ _) :
        0 < (Multiset.powersetCard (min (d a) m.card) m).card)
    obtain ⟨htm, htcard⟩ := Multiset.mem_powersetCard.mp ht
    obtain ⟨p, hp, hprod⟩ := ih (m - t) (by rw [Multiset.card_sub htm]; omega)
    refine ⟨Function.update p a (t.map fun x ↦ X + C x).prod, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.mp hi with rfl | hi
      · rw [Function.update_self]
        have hlin := splits_prod_X_add_C_and_natDegree_le t
        exact ⟨hlin.1, hlin.2.trans (by omega)⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hp i hi
    · rw [Finset.prod_cons, Function.update_self, Finset.prod_update_of_notMem ha, hprod]
      conv_rhs => rw [← add_tsub_cancel_of_le htm]
      rw [Multiset.map_add, Multiset.prod_add]
      ring

/-- **The derivative of a split polynomial at a root** `x` is the leading coefficient times the
product of `x - a` over the other roots `a`, the multiplicity of `x` reduced by one. This is
`Polynomial.Splits.eval_root_derivative` without the hypothesis that `f` is monic. -/
theorem Splits.eval_root_derivative_eq_leadingCoeff_mul {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {f : R[X]} (hf : f.Splits) {x : R} (hx : x ∈ f.roots) :
    f.derivative.eval x = f.leadingCoeff * ((f.roots.erase x).map (x - ·)).prod := by
  conv_lhs => rw [hf.eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hx]

/-- **The derivative of a split polynomial** is the sum of the quotients `f / (X - a)` over its
roots `a`, counted with multiplicity: the polynomial form of `f' / f = ∑ 1 / (X - a)`. -/
theorem Splits.derivative_eq_sum_roots_divByMonic {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.Splits) :
    derivative f = (f.roots.map fun a ↦ f /ₘ (X - C a)).sum := by
  classical
  conv_lhs => rw [hf.eq_prod_roots]
  rw [derivative_C_mul, derivative_prod, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ ?_)
  rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hf' : f = (X - C a) * (C f.leadingCoeff * ((f.roots.erase a).map (X - C ·)).prod) := by
    conv_lhs => rw [hf.eq_prod_roots, ← Multiset.cons_erase ha]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
  conv_rhs => rw [hf']
  rw [mul_divByMonic_cancel_left _ (monic_X_sub_C a)]

/-- **The remainder of `f' g` modulo a split polynomial `f`** is `∑ g(a) · f / (X - a)`, the sum
over the roots `a` of `f`, counted with multiplicity. Divided by `f`, this is the partial fraction
decomposition `f' g / f = q + ∑ g(a) / (X - a)`, where the polynomial `q` is the quotient of `f' g`
by `f`. The proof follows the inline remainder identity in Mathlib's
`exists_derivative_mul_eq_and_isIntegral_coeff`
(`Mathlib/RingTheory/Smooth/IntegralClosure.lean`). -/
theorem Splits.derivative_mul_mod_eq_sum_roots {f : K[X]} (hf : f.Splits) (g : K[X]) :
    derivative f * g % f = (f.roots.map fun a ↦ C (g.eval a) * (f /ₘ (X - C a))).sum := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rw [mod_eq_of_dvd_sub (p₂ := (f.roots.map fun a ↦ C (g.eval a) * (f /ₘ (X - C a))).sum),
    (mod_eq_self_iff hf0).2]
  · -- Each quotient `f / (X - a)` has degree less than `deg f`.
    rw [degree_eq_natDegree hf0, ← mem_degreeLT]
    refine multiset_sum_mem _ fun p hp ↦ ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_degreeLT, ← degree_eq_natDegree hf0]
    exact degree_divByMonic_lt _ _ hf0 (by rw [degree_X_sub_C]; exact zero_lt_one)
  · -- `f' g - ∑ g(a) f / (X - a) = ∑ (f / (X - a)) (g - g(a))`, and `f ∣ (f / (X - a)) (X - a)`.
    rw [hf.derivative_eq_sum_roots_divByMonic, ← Multiset.sum_map_mul_right,
      ← Multiset.sum_map_sub]
    refine Multiset.dvd_sum fun p hp ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have h := mul_dvd_mul_left (f /ₘ (X - C a)) (X_sub_C_dvd_sub_C_eval (p := g) (a := a))
    rw [mul_comm, mul_divByMonic_eq_iff_isRoot.2 (isRoot_of_mem_roots ha)] at h
    convert h using 1
    ring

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
  have hcard : s.card = Fintype.card (Fin f.natDegree) := by
    rw [hf_prod, natDegree_multiset_prod_X_sub_C_eq_card, Fintype.card_fin]
  obtain ⟨r, hr⟩ := s.exists_map_univ_eq hcard
  exact ⟨r, hf_prod.trans (by
    simp only [← hr, Multiset.map_map, Function.comp_def, Finset.prod_map_val])⟩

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

/-! Outside the roots, the absolute value increases on the right and the product of the
polynomial with its derivative is nonpositive on the left. The first proof adapts B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/MonotoneWeights.lean`. For the second, indexing roots with
multiplicity, we use `f(t) f'(t) = lc² ∑ᵢ (t - zᵢ) ∏_{j ≠ i} (t - zⱼ)²`. -/

section

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : R[X]}

/-- If every root of a split polynomial `f` is at most `x`, then `t ↦ |f(t)|` is monotone on
`[x, ∞)`. -/
theorem Splits.monotoneOn_abs_eval (hf : f.Splits) {x : R} (hx : ∀ z ∈ f.roots, z ≤ x) :
    MonotoneOn (fun t => |f.eval t|) (Set.Ici x) := by
  intro u hu v hv huv
  have hprod {t : R} (ht : x ≤ t) : 0 ≤ (f.roots.map (t - ·)).prod :=
    Multiset.prod_map_nonneg fun z hz => sub_nonneg.2 ((hx z hz).trans ht)
  simp only [hf.eval_eq_prod_roots, abs_mul, abs_of_nonneg (hprod hu),
    abs_of_nonneg (hprod hv)]
  refine mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _ (fun z hz => ?_)
    fun z _ => sub_le_sub_right huv z) (abs_nonneg _)
  exact sub_nonneg.2 ((hx z hz).trans hu)

/-- If every root of a split polynomial `f` is at least `t`, then `f(t) f'(t) ≤ 0`. -/
theorem Splits.eval_mul_eval_derivative_nonpos (hf : f.Splits) {t : R}
    (ht : ∀ z ∈ f.roots, t ≤ z) : f.eval t * f.derivative.eval t ≤ 0 := by
  classical
  -- Erasing one occurrence of z leaves a square times the nonpositive factor t - z.
  rw [hf.eval_derivative, hf.eval_eq_prod_roots, mul_mul_mul_comm, ← Multiset.sum_map_mul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    ((Multiset.sum_le_card_nsmul _ 0 fun c hc => ?_).trans_eq (nsmul_zero _))
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
  rw [← Multiset.prod_map_erase hz, mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ht z hz)) (mul_self_nonneg _)

end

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
