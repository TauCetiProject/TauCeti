/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import TauCeti.Algebra.Polynomial.Degree.Operations
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination

/-!
# Binary homogenization of a product of linear factors

Mathlib's `Polynomial.homogenize p n` is the binary form `Y ^ n p(X / Y)` of degree `n`, with
`X` the variable `0` and `Y` the variable `1`. This file computes it on a product of linear
factors: the homogenization of `∏ (X - a)` is `∏ (X - a Y)`. Consequently, a polynomial with as
many roots as its degree, `p = c ∏ (X - a)`, has degree-`(natDegree p)` homogenization
`F(x, y) = c ∏ (x - a y)` at *every* point `(x, y)`, including the points with `y = 0`.

More generally, the homogenization of degree `n ≥ natDegree p` of such a `p` is
`c X₁ ^ (n - natDegree p) ∏ (X₀ - a X₁)`; since every binary form `F` of degree `n` is the
homogenization of its dehomogenization `F(X, 1)`, of degree at most `n`, this factors binary forms
over an algebraically closed field into linear forms. If `F` has no squared linear factor, then
`X₁` occurs at most once and the roots of `F(X, 1)` are simple, so the linear factors are pairwise
non-proportional. Conversely, the homogenization of degree `natDegree p` of a squarefree
polynomial `p` has no squared linear factor.

This factorisation is the starting point of Liouville- and Roth-type lower bounds for binary forms
at integer points.

`Polynomial.aeval_homogenize` gives the value `p(a / b) b ^ n` for the degree-`n` homogenization
at `(a, b)` when `b ≠ 0` and `natDegree p ≤ n`. The general sum expansion is
`Polynomial.aeval_homogenize_eq_sum` in `TauCeti.Algebra.Polynomial.Homogenize.Evaluation`.
Substituting linear
polynomials `a X + b` and `c X + d` for the two variables, this is the action
`p ↦ (c X + d) ^ n p((a X + b) / (c X + d))` of a Möbius transformation on polynomials of degree at
most `n`.

Homogenization also turns integral normalization into a change of variables. If `p` has degree
`d ≥ 1` and leading coefficient `a`, and `F` and `G` are the homogenizations of `p` and of the
monic polynomial `p.integralNormalization`, then `G(a x, y) = a ^ (d - 1) F(x, y)`. Over a domain,
`(x, y) ↦ (a x, y)` therefore matches the solutions of the Thue equation `F(x, y) = m` with the
solutions `(x', y)` of `G(x', y) = a ^ (d - 1) m` with `a ∣ x'`. This reduces Thue equations to
the monic case: for `p ∈ ℤ[X]` the roots of the monic `G(X, 1)` are algebraic integers, namely the
roots of `F(X, 1)` multiplied by `a`.

## Main results

* `Polynomial.homogenize_multiset_prod_X_sub_C`: `homogenize (∏ (X - a)) (card s) = ∏ (X - a Y)`.
* `Polynomial.eval_homogenize_natDegree_of_card_roots`: if `p` has `natDegree p` roots, then
  `F(x) = leadingCoeff p * ∏_{a ∈ roots p} (x 0 - a x 1)`.
* `Polynomial.sub_mul_dvd_eval_homogenize`: for any root `a` of `p` and `n ≥ natDegree p`, the
  linear form `x 0 - a x 1` divides the value at `x` of the homogenization of degree `n`.
* `Polynomial.homogenize_eq_C_mul_X_pow_mul_prod`: if `p` has `natDegree p` roots and
  `natDegree p ≤ n`, then its homogenization of degree `n` is
  `leadingCoeff p * X₁ ^ (n - natDegree p) * ∏ (X₀ - a X₁)`.
* `Polynomial.homogenize_eq_C_mul_multiset_prod`: the same factorization as
  `leadingCoeff p * ∏ (ℓ.1 X₀ + ℓ.2 X₁)` over the multiset of the forms `X₀ - a X₁` and
  `n - natDegree p` copies of `X₁`.
* `Multiset.pairwise_det_ne_zero_map_add_replicate`: these linear forms are pairwise
  non-proportional.
* `Polynomial.sub_natDegree_le_one_of_not_sq_dvd_homogenize`,
  `Polynomial.nodup_roots_of_not_sq_dvd_homogenize`: if neither `X₁ ^ 2` nor any
  `(X₀ - a X₁) ^ 2` divides the homogenization of degree `n` (with `n ≥ natDegree p` for the
  second), then `n ≤ natDegree p + 1` and the roots of `p` are simple.
* `Squarefree.not_sq_dvd_homogenize_natDegree`: conversely, the homogenization of degree
  `natDegree p` of a squarefree polynomial `p` has no squared linear factor.
* `Polynomial.eval_homogenize_integralNormalization`: `G(a x, y) = a ^ (d - 1) F(x, y)` for the
  homogenizations `F` of `p` and `G` of `p.integralNormalization`.
* `Polynomial.bijOn_eval_homogenize_integralNormalization`: over a domain, `(x, y) ↦ (a x, y)` is
  a bijection from the solutions of `F(x, y) = m` onto those of `G(x', y) = a ^ (d - 1) m` with
  `a ∣ x'`.
* `Polynomial.aeval_homogenize`: for `b ≠ 0` in a semifield algebra and `natDegree p ≤ n`,
  the homogenization of degree `n` takes the value `p(a / b) b ^ n` at `(a, b)`.
* `Polynomial.aeval_homogenize_reflect`: reflecting `p` at `n` exchanges the two coordinates.
* `Polynomial.coeff_aeval_homogenize_X_one`: dehomogenizing the homogenization of degree `n`
  recovers the coefficients of index at most `n`.
* `Polynomial.homogenize_mul_of_degree_lt`: homogenizing a product with a strict degree bound on
  the second factor.
* `Polynomial.homogenize_comp`: homogenizing `p.comp q` at degree `m n` substitutes
  `(q.homogenize n, X₁ ^ n)` into the homogenization of degree `m` of `p`.
* `Polynomial.homogenize_expand`: for `p ≠ 0`, homogenizing `q(X ^ p)` at degree `p n` is
  substituting `(X₀ ^ p, X₁ ^ p)` into the homogenization of `q` at degree `n`.
* `Polynomial.eval_homogenize_geom_sum`: the homogenization of degree `m (p - 1)` of the geometric
  sum `∑_{i < p} (X ^ m) ^ i` takes the value `∑_{i < p} (a ^ m) ^ i (b ^ m) ^ (p - 1 - i)`.
* `MvPolynomial.aeval_X_one_map`: the dehomogenization `F(X, 1)` commutes with mapping the
  coefficients along a ring homomorphism.
* `MvPolynomial.eval_aeval_X_one`: the value of `F(X, 1)` at `t` is `F(t, 1)`.
* `MvPolynomial.coeff_zero_aeval_X_one`: the constant coefficient of `F(X, 1)` is `F(0, 1)`.
* `MvPolynomial.IsHomogeneous.coeff_aeval_X_one`: for a binary form `F` of degree `n`, the
  coefficient of `X ^ n` in `F(X, 1)` is `F(1, 0)`.
* `MvPolynomial.IsHomogeneous.exists_linear_factors`: a binary form of degree `d` with no
  squared linear factor, whose dehomogenization splits, is `a ∏_{ℓ ∈ T} (ℓ.1 X₀ + ℓ.2 X₁)` for `d`
  pairwise non-proportional linear forms.
* `MvPolynomial.IsHomogeneous.exists_eq_C_mul_multiset_prod`: with repeated factors allowed, a
  binary form of degree `d` whose dehomogenization splits is a scalar times a product of `d`
  linear forms.
* `MvPolynomial.IsHomogeneous.mem_span_X_one_pow_of_aeval_eq_smul`: over a domain, a binary form
  of degree `d` that is semi-invariant under the universal substitution `x ↦ x - t y` is a
  multiple of `X₁ ^ d`.

## References

* [J.-H. Evertse, *Diophantine Approximation*, lecture notes, Leiden/Mastermath, 2019],
  Chapter 5, proof of Theorem 5.13, p. 97 (the reduction of Thue equations to the monic case).
-/

public section

namespace Multiset

variable {R : Type*} [CommRing R]

/-- The linear forms `X₀ - α X₁` for `α ∈ s`, together with copies of `X₁`, are pairwise
non-proportional: distinct coefficient vectors `ℓ, ℓ'` among them have
`ℓ.1 ℓ'.2 - ℓ.2 ℓ'.1 ≠ 0`. For `s` the roots of `g`, these are the factors of
`Polynomial.homogenize_eq_C_mul_multiset_prod`. -/
theorem pairwise_det_ne_zero_map_add_replicate (s : Multiset R) (k : ℕ) :
    {ℓ : R × R | ℓ ∈ s.map (fun α ↦ ((1 : R), -α)) + Multiset.replicate k (0, 1)}.Pairwise
      fun ℓ ℓ' ↦ ℓ.1 * ℓ'.2 - ℓ.2 * ℓ'.1 ≠ 0 := by
  intro ℓ hℓ ℓ' hℓ' hne
  -- Over the zero ring all pairs are equal, so there are no distinct `ℓ, ℓ'`.
  cases subsingleton_or_nontrivial R
  · exact absurd (Subsingleton.elim ℓ ℓ') hne
  simp only [Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate]
    at hℓ hℓ'
  rcases hℓ with ⟨α, -, rfl⟩ | ⟨-, rfl⟩ <;> rcases hℓ' with ⟨β, -, rfl⟩ | ⟨-, rfl⟩
  · intro h
    obtain rfl : α = β := by linear_combination h
    exact hne rfl
  all_goals simp_all

end Multiset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The homogenization of `∏_{a ∈ s} (X - a)` in degree `card s` is the product of the linear
binary forms `X₀ - a X₁`. -/
theorem homogenize_multiset_prod_X_sub_C (s : Multiset R) :
    (s.map fun a ↦ X - C a).prod.homogenize (Multiset.card s) =
      (s.map fun a ↦ MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      homogenize_mul _ _ (natDegree_X_sub_C_le a) (natDegree_multiset_prod_X_sub_C_le s), ih,
      Multiset.map_cons, Multiset.prod_cons]
    congr 1
    rw [homogenize_sub, homogenize_X one_ne_zero, homogenize_C]
    simp

/-- The homogenization of `p` of degree `n ≥ natDegree p` is `X₁ ^ (n - natDegree p)` times its
homogenization of degree `natDegree p`. -/
theorem homogenize_eq_X_pow_mul_homogenize_natDegree {R : Type*} [CommSemiring R]
    {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n) :
    p.homogenize n = MvPolynomial.X 1 ^ (n - p.natDegree) * p.homogenize p.natDegree := by
  have h := homogenize_mul p 1 le_rfl (natDegree_one.trans_le (Nat.zero_le (n - p.natDegree)))
  rw [mul_one, Nat.add_sub_cancel' hn, homogenize_one] at h
  rw [h, mul_comm]

/-- If `p` has as many roots as its degree, its homogenization of degree `n ≥ natDegree p` is
the binary form `leadingCoeff p * X₁ ^ (n - natDegree p) * ∏_{a ∈ roots p} (X₀ - a X₁)`. -/
theorem homogenize_eq_C_mul_X_pow_mul_prod [IsDomain R] {p : R[X]} {n : ℕ}
    (hn : p.natDegree ≤ n) (hroots : Multiset.card p.roots = p.natDegree) :
    p.homogenize n = MvPolynomial.C p.leadingCoeff * MvPolynomial.X 1 ^ (n - p.natDegree) *
      (p.roots.map fun a ↦ MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1).prod := by
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  rw [homogenize_eq_X_pow_mul_homogenize_natDegree hn, mul_right_comm _ (MvPolynomial.X 1 ^ _),
    mul_comm (MvPolynomial.X 1 ^ _)]
  congr 1
  calc p.homogenize p.natDegree
      = (C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod).homogenize
          (Multiset.card p.roots) := by rw [hp, hroots]
    _ = _ := by rw [homogenize_C_mul, homogenize_multiset_prod_X_sub_C, MvPolynomial.C_mul']

/-- If `natDegree g ≤ d` and `g` has as many roots as its degree, the homogenization of degree `d`
of `g` is `lc(g) ∏ (ℓ.1 X₀ + ℓ.2 X₁)` over the explicit multiset of linear forms `X₀ - α X₁`
for the roots `α` of `g` and `d - deg g` copies of `X₁`. -/
theorem homogenize_eq_C_mul_multiset_prod [IsDomain R] {g : R[X]} {d : ℕ}
    (hgd : g.natDegree ≤ d) (hroots : Multiset.card g.roots = g.natDegree) :
    g.homogenize d = MvPolynomial.C g.leadingCoeff *
      ((g.roots.map (fun α ↦ ((1 : R), -α)) + Multiset.replicate (d - g.natDegree) (0, 1)).map
        fun ℓ : R × R ↦ MvPolynomial.C ℓ.1 * MvPolynomial.X 0 +
          MvPolynomial.C ℓ.2 * MvPolynomial.X 1).prod := by
  rw [g.homogenize_eq_C_mul_X_pow_mul_prod hgd hroots]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.prod_replicate, Function.comp_def, map_one, one_mul, map_zero, zero_mul, zero_add,
    map_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-- If `p` has as many roots as its degree, its homogenization `F` of degree `natDegree p`
factors at every point as `F(x) = leadingCoeff p * ∏_{a ∈ roots p} (x 0 - a x 1)`. -/
theorem eval_homogenize_natDegree_of_card_roots [IsDomain R] {p : R[X]}
    (hroots : Multiset.card p.roots = p.natDegree) (x : Fin 2 → R) :
    MvPolynomial.eval x (p.homogenize p.natDegree) =
      p.leadingCoeff * (p.roots.map fun a ↦ x 0 - a * x 1).prod := by
  rw [homogenize_eq_C_mul_X_pow_mul_prod le_rfl hroots, Nat.sub_self, pow_zero, mul_one]
  simp [map_multiset_prod, Multiset.map_map]

/-- If `a` is a root of `p` and `natDegree p ≤ n`, then at every point `x` the value of the
linear form `x 0 - a x 1` divides the value of the homogenization of `p` of degree `n`. No
splitting of `p` is needed, and `R` is an arbitrary commutative ring. -/
theorem sub_mul_dvd_eval_homogenize {p : R[X]} {a : R} (ha : p.IsRoot a) {n : ℕ}
    (hn : p.natDegree ≤ n) (x : Fin 2 → R) :
    x 0 - a * x 1 ∣ MvPolynomial.eval x (p.homogenize n) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hpq := (mul_divByMonic_eq_iff_isRoot.2 ha).symm
  set q := p /ₘ (X - C a)
  have hq : q ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hpq
    exact hp hpq
  have : Nontrivial R := nontrivial_iff.mp (nontrivial_of_ne p 0 hp)
  have hdeg : p.natDegree = 1 + q.natDegree := by
    rw [hpq, (monic_X_sub_C a).natDegree_mul' hq, natDegree_X_sub_C]
  -- `p = (X - a) q` homogenizes to `(X₀ - a X₁) Q` with `Q` of degree `n - 1`.
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  rw [hpq, homogenize_mul _ _ (natDegree_X_sub_C_le a) (by omega), map_mul]
  exact dvd_mul_of_dvd_left (by simp [homogenize_X one_ne_zero]) _

/-- If `X₁ ^ 2` does not divide the homogenization of `p` of degree `n`, then
`n ≤ natDegree p + 1`, stated as `n - natDegree p ≤ 1`. -/
theorem sub_natDegree_le_one_of_not_sq_dvd_homogenize {p : R[X]} {n : ℕ}
    (h : ¬MvPolynomial.X 1 ^ 2 ∣ p.homogenize n) : n - p.natDegree ≤ 1 := by
  by_contra! hk
  have hn : p.natDegree ≤ n := by omega
  rw [homogenize_eq_X_pow_mul_homogenize_natDegree hn] at h
  exact h ((pow_dvd_pow _ hk).mul_right _)

/-- If no square `(X₀ - a X₁) ^ 2` divides the homogenization of `p` of degree `n ≥ natDegree p`,
then the roots of `p` are simple. -/
theorem nodup_roots_of_not_sq_dvd_homogenize [IsDomain R] {p : R[X]} {n : ℕ}
    (hn : p.natDegree ≤ n)
    (h : ∀ a, ¬(MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1) ^ 2 ∣ p.homogenize n) :
    p.roots.Nodup := by
  rw [Multiset.nodup_iff_ne_cons_cons]
  rintro a t ht
  have hp : p ≠ 0 := fun hp ↦ by simp [hp] at ht
  set s : Multiset R := a ::ₘ a ::ₘ 0
  have hs : s ≤ p.roots :=
    ht ▸ Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
  obtain ⟨q, hq⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s).2 hs
  have hq₀ : q ≠ 0 := by rintro rfl; exact hp (by rw [hq, mul_zero])
  have hdeg : Multiset.card s + q.natDegree = p.natDegree := by
    rw [hq, natDegree_mul (Monic.ne_zero (monic_multiset_prod_of_monic _ _ fun a _ ↦
      monic_X_sub_C a)) hq₀, natDegree_multiset_prod_X_sub_C_eq_card]
  refine h a ⟨q.homogenize (n - Multiset.card s), ?_⟩
  rw [hq, ← Nat.add_sub_cancel' (show Multiset.card s ≤ n by omega),
    homogenize_mul _ _ (natDegree_multiset_prod_X_sub_C_le s) (by omega),
    homogenize_multiset_prod_X_sub_C]
  simp [s, sq]

/-- The homogenization of degree `natDegree p` of a squarefree polynomial `p` over a domain has no
squared linear factor `(a X₀ + b X₁) ^ 2`. -/
theorem _root_.Squarefree.not_sq_dvd_homogenize_natDegree [IsDomain R] {p : R[X]}
    (hp : Squarefree p) {a b : R} :
    ¬(MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ^ 2 ∣
      p.homogenize p.natDegree := by
  intro h
  rcases eq_or_ne a 0 with rfl | ha
  · -- `X₁` would divide the homogenization, whose `X₀ ^ natDegree p` coefficient is the leading
    -- coefficient of `p`.
    obtain ⟨q, hq⟩ := (dvd_pow_self _ two_ne_zero).trans h
    have hc := congr_arg
      (fun P : MvPolynomial (Fin 2) R ↦ P.coeff (Finsupp.single 0 p.natDegree)) hq
    classical
    simp only [coeff_homogenize, map_zero, zero_mul, zero_add, mul_assoc,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul'] at hc
    simp [hp.ne_zero] at hc
  · -- Setting `X₁ = 1` gives `(a X + b) ^ 2 ∣ p`, so `a X + b` would be a unit.
    obtain ⟨q, hq⟩ := h
    have hd := congr_arg (MvPolynomial.aeval ![(X : R[X]), 1]) hq
    rw [aeval_homogenize_X_one _ le_rfl] at hd
    simp only [map_pow, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, algebraMap_eq] at hd
    have hu := natDegree_eq_zero_of_isUnit (hp _ ⟨_, by rw [hd, sq]⟩)
    rw [natDegree_linear ha] at hu
    exact one_ne_zero hu

section IntegralNormalization

variable {S : Type*} [CommSemiring S]

/-- **Homogenized integral normalization.** Let `p` have degree `d ≥ 1` and leading coefficient
`a`, and let `F` and `G` be the homogenizations of degree `n` of `p` and of the monic polynomial
`p.integralNormalization = a ^ (d - 1) p(X / a)`. Then `G(a x, y) = a ^ (d - 1) F(x, y)` for all
`x, y`. This is the binary-form version of
`Polynomial.integralNormalization_eval₂_leadingCoeff_mul`; it holds for every `n`, also below the
degree. -/
theorem eval_homogenize_integralNormalization {p : S[X]} (hp : 1 ≤ p.natDegree) (n : ℕ)
    (x y : S) :
    MvPolynomial.eval ![p.leadingCoeff * x, y] (p.integralNormalization.homogenize n) =
      p.leadingCoeff ^ (p.natDegree - 1) * MvPolynomial.eval ![x, y] (p.homogenize n) := by
  simp only [homogenize, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two]
  -- The coefficients satisfy `G_k a ^ k = a ^ (d - 1) F_k`.
  have h := integralNormalization_coeff_mul_leadingCoeff_pow kl.1 hp
  simp only [Finsupp.update_apply, Finsupp.single_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, ite_true, ite_false, zero_ne_one, mul_pow]
  calc _ = p.integralNormalization.coeff kl.1 * p.leadingCoeff ^ kl.1 * (x ^ kl.1 * y ^ kl.2) := by
        ring
    _ = _ := by rw [h]; ring

/-- **Thue equations and integral normalization** (Evertse, proof of Theorem 5.13). Over a domain,
let `p` have degree `d ≥ 1` and leading coefficient `a`, and let `F` and `G` be the
homogenizations of degree `n` of `p` and of `p.integralNormalization`. Then
`(x, y) ↦ (a x, y)` is a bijection from the solutions of `F(x, y) = m` onto the solutions
`(x', y)` of `G(x', y) = a ^ (d - 1) m` with `a ∣ x'`. -/
theorem bijOn_eval_homogenize_integralNormalization [IsDomain S] {p : S[X]}
    (hp : 1 ≤ p.natDegree) (n : ℕ) (m : S) :
    Set.BijOn (fun v : S × S ↦ (p.leadingCoeff * v.1, v.2))
      {v | MvPolynomial.eval ![v.1, v.2] (p.homogenize n) = m}
      {v | MvPolynomial.eval ![v.1, v.2] (p.integralNormalization.homogenize n) =
        p.leadingCoeff ^ (p.natDegree - 1) * m ∧ p.leadingCoeff ∣ v.1} := by
  have ha : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (Nat.lt_of_lt_of_le zero_lt_one hp))
  refine ⟨fun v hv ↦ ⟨?_, dvd_mul_right _ _⟩, fun v _ w _ h ↦ ?_, ?_⟩
  · rw [eval_homogenize_integralNormalization hp, hv.out]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (mul_left_cancel₀ ha h1) h2
  · rintro ⟨_, y⟩ ⟨hG, x, rfl⟩
    refine ⟨(x, y), ?_, rfl⟩
    rw [eval_homogenize_integralNormalization hp] at hG
    exact mul_left_cancel₀ (pow_ne_zero _ ha) hG

end IntegralNormalization

section Expand

variable {S : Type*} [CommSemiring S]

/-- Homogenization commutes with expansion: for `p ≠ 0`, the homogenization of degree `p n` of
`q(X ^ p)` is the homogenization of degree `n` of `q` with `X₀ ^ p` and `X₁ ^ p` substituted
for the two variables. Coefficients of `q` beyond degree `n` are dropped on both sides. The
hypothesis is needed: for `p = 0` the left side is the constant `q(1)` while the right side
is the sum of the coefficients of `q` up to degree `n`. -/
theorem homogenize_expand {p : ℕ} (hp : p ≠ 0) (q : S[X]) (n : ℕ) :
    (expand S p q).homogenize (p * n) = MvPolynomial.expand p (q.homogenize n) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial k c =>
    rw [expand_monomial]
    rcases le_or_gt k n with hkn | hnk
    · rw [homogenize_monomial (by grw [hkn, mul_comm]), homogenize_monomial hkn,
        MvPolynomial.expand_monomial]
      congr 2
      ext i
      fin_cases i <;> simp [Nat.mul_sub, mul_comm]
    · rw [homogenize_monomial_of_lt hnk, homogenize_monomial_of_lt (by rw [mul_comm]; gcongr),
        map_zero]

end Expand

section Mul

variable {S : Type*} [CommSemiring S]

/-- A variant of `Polynomial.homogenize_mul` with a strict degree bound on the second factor: for
`natDegree p ≤ m` and `degree q < n`, homogenizing `p * q` in degree `m + n - 1` multiplies the
homogenizations of degrees `m` and `n - 1`. For `n = 0` both sides vanish, since then `q = 0`. -/
theorem homogenize_mul_of_degree_lt (p q : S[X]) {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.degree < n) :
    (p * q).homogenize (m + n - 1) = p.homogenize m * q.homogenize (n - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hqn : q.natDegree < n := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [Nat.add_sub_assoc (by lia : 1 ≤ n), homogenize_mul _ _ hp (by lia)]

/-- Homogenization turns composition into substitution of binary forms: for `natDegree p ≤ m`
and `natDegree q ≤ n`, the homogenization of degree `m * n` of `p.comp q` is the homogenization
of degree `m` of `p` with `q.homogenize n` and `X₁ ^ n` substituted for the two variables. -/
theorem homogenize_comp (p q : S[X]) {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p.comp q).homogenize (m * n) =
      MvPolynomial.aeval ![q.homogenize n, MvPolynomial.X 1 ^ n] (p.homogenize m) := by
  refine homogenize_eq_of_isHomogeneous ?_ ?_
  · rw [mul_comm]
    refine (isHomogeneous_homogenize p).aeval _ fun i ↦ ?_
    fin_cases i
    · exact isHomogeneous_homogenize q
    · exact MvPolynomial.isHomogeneous_X_pow 1 n
  · rw [MvPolynomial.comp_aeval_apply]
    have h : (fun i ↦ MvPolynomial.aeval ![X, 1]
        (![q.homogenize n, MvPolynomial.X 1 ^ n] i : MvPolynomial (Fin 2) S)) = ![q, 1] := by
      ext1 i
      fin_cases i <;> simp [hq]
    rw [h, aeval_homogenize_of_eq_one hp _ rfl, comp_eq_aeval, Matrix.cons_val_zero]

end Mul

section ToTuple

variable {S : Type*} [CommSemiring S]

/-- Mapping coefficients along `f` commutes with the pair `(p.homogenize n, X₁ ^ n)`, `n` the degree
of `p`, when `f` preserves the degree of `p`. -/
theorem toTupleMvPolynomial_map {T : Type*} [CommSemiring T] {f : S →+* T} {p : S[X]}
    (h : (p.map f).natDegree = p.natDegree) (i : Fin 2) :
    (p.map f).toTupleMvPolynomial i = MvPolynomial.map f (p.toTupleMvPolynomial i) := by
  fin_cases i <;> simp [toTupleMvPolynomial, h, homogenize_map]

end ToTuple

section Evaluation

variable {S : Type*} [CommSemiring S]

/-- Dehomogenizing the homogenization of degree `n` of `p` recovers the coefficients of `p` of
index at most `n`. Unlike `Polynomial.aeval_homogenize_X_one`, this needs no bound on
`natDegree p`. -/
@[simp]
theorem coeff_aeval_homogenize_X_one (p : S[X]) {n i : ℕ} (hi : i ≤ n) :
    (MvPolynomial.aeval ![X, 1] (p.homogenize n) : S[X]).coeff i = p.coeff i := by
  rw [aeval_homogenize_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Nat.lt_succ_of_le hi]

/-- For `natDegree p ≤ n` and `x 1 ≠ 0`, the homogenization of degree `n` of `p` takes the value
`p(x 0 / x 1) x 1 ^ n` at `x`, in any semifield that is an algebra over the coefficients. This is
`Polynomial.eval_homogenize` with the coefficients mapped into the semifield. -/
theorem aeval_homogenize {K : Type*} [Semifield K] [Algebra S K] {p : S[X]} {n : ℕ}
    (hn : p.natDegree ≤ n) (x : Fin 2 → K) (hx : x 1 ≠ 0) :
    MvPolynomial.aeval x (p.homogenize n) = aeval (x 0 / x 1) p * x 1 ^ n := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← homogenize_map,
    eval_homogenize (natDegree_map_le.trans hn) x hx, eval_map_algebraMap]

/-- Reflecting `p` at `n` exchanges the two variables of its homogenization of degree `n`: the
homogenization of `p.reflect n` takes at `(a, b)` the value that the homogenization of `p`
takes at `(b, a)`. -/
theorem aeval_homogenize_reflect {A : Type*} [CommSemiring A] [Algebra S A] (p : S[X]) (n : ℕ)
    (a b : A) :
    MvPolynomial.aeval ![a, b] ((p.reflect n).homogenize n) =
      MvPolynomial.aeval ![b, a] (p.homogenize n) := by
  rw [aeval_homogenize_eq_sum, aeval_homogenize_eq_sum,
    ← Finset.Nat.sum_antidiagonal_swap (n := n)]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [Prod.fst_swap, Prod.snd_swap, coeff_reflect, revAt_le (by omega),
    show n - kl.2 = kl.1 by omega, mul_comm (a ^ kl.2)]

/-- The homogenization of the geometric sum `∑_{i < p} (X ^ m) ^ i` at degree `m (p - 1)` takes
the value `∑_{i < p} (a ^ m) ^ i (b ^ m) ^ (p - 1 - i)` at `(a, b)`. -/
theorem eval_homogenize_geom_sum (m p : ℕ) (a b : S) :
    MvPolynomial.eval ![a, b]
        ((∑ i ∈ Finset.range p, (X ^ m) ^ i : S[X]).homogenize (m * (p - 1))) =
      ∑ i ∈ Finset.range p, (a ^ m) ^ i * (b ^ m) ^ (p - 1 - i) := by
  rw [homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ p - 1 := by
    rw [Finset.mem_range] at hi
    omega
  rw [← pow_mul, homogenize_X_pow (Nat.mul_le_mul_left m hi), ← Nat.mul_sub, pow_mul, pow_mul]
  simp

end Evaluation

end Polynomial

namespace MvPolynomial

open Finset

/-- The dehomogenization `F(X, 1)` of a binary form commutes with mapping the coefficients along a
ring homomorphism `φ`. -/
theorem aeval_X_one_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : MvPolynomial (Fin 2) R) :
    aeval ![Polynomial.X, 1] (F.map φ) = (aeval ![Polynomial.X, 1] F : Polynomial R).map φ := by
  rw [← Polynomial.coe_mapRingHom, map_aeval, aeval_def, eval₂_map]
  congr 1
  · ext n
    simp
  · funext i
    fin_cases i <;> simp

/-- The dehomogenization `F(X, 1)` of a polynomial in two variables takes the value `F(t, 1)`
at `t`. -/
@[simp]
theorem eval_aeval_X_one {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R) (t : R) :
    (aeval ![Polynomial.X, 1] F : Polynomial R).eval t = eval ![t, 1] F := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← coe_aeval_eq_eval]
  refine congrArg (aeval · F) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- The constant coefficient of the dehomogenization `F(X, 1)` of a binary form is its value
`F(0, 1)`. -/
@[simp]
theorem coeff_zero_aeval_X_one {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, 1] F : Polynomial R).coeff 0 = eval ![0, 1] F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_aeval_X_one]

/-- The coefficient of `X ^ n` in the dehomogenization `F(X, 1)` of a binary form `F` of degree
`n` is its value `F(1, 0)`. -/
theorem IsHomogeneous.coeff_aeval_X_one {R : Type*} [CommSemiring R]
    {F : MvPolynomial (Fin 2) R} {n : ℕ} (hF : F.IsHomogeneous n) :
    (_root_.MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).coeff n =
      eval ![1, 0] F := by
  conv_rhs => rw [← Polynomial.homogenize_eq_of_isHomogeneous hF rfl]
  rw [← _root_.MvPolynomial.aeval_eq_eval, Polynomial.aeval_homogenize_one_zero,
    Algebra.algebraMap_self_apply]

/-- **Splitting of binary forms.** Let `F` be a binary form of degree `d` over a domain, with no
squared linear factor (so `F ≠ 0`), whose dehomogenization `F(X, 1)` has as many roots as its
degree (for instance, over an algebraically closed field). Then
`F = a ∏_{ℓ ∈ T} (ℓ.1 X₀ + ℓ.2 X₁)` with `a ≠ 0` and `d` pairwise non-proportional linear forms,
each either `X₁` or `X₀ - α X₁` with `α` a root of `F(X, 1)`. -/
theorem IsHomogeneous.exists_linear_factors {R : Type*} [CommRing R] [IsDomain R]
    {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hroots : Multiset.card (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).roots =
      (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).natDegree)
    (hsq : ∀ a b : R, (a, b) ≠ (0, 0) → ¬(C a * X 0 + C b * X 1) ^ 2 ∣ F) :
    ∃ a : R, a ≠ 0 ∧ ∃ T : Finset (R × R), #T = d ∧
      (T : Set (R × R)).Pairwise (fun ℓ ℓ' ↦ ℓ.1 * ℓ'.2 - ℓ.2 * ℓ'.1 ≠ 0) ∧
      (∀ ℓ ∈ T, ℓ = (0, 1) ∨
        ∃ α ∈ (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).roots, ℓ = (1, -α)) ∧
      F = C a * ∏ ℓ ∈ T, (C ℓ.1 * X 0 + C ℓ.2 * X 1) := by
  classical
  -- `F = g.homogenize d` for the dehomogenization `g = F(X, 1)`.
  set g : Polynomial R := MvPolynomial.aeval ![Polynomial.X, 1] F
  have hgd : g.natDegree ≤ d := hF.natDegree_aeval_X_one_le
  have hG : g.homogenize d = F := Polynomial.homogenize_eq_of_isHomogeneous hF rfl
  have hF₀ : F ≠ 0 := fun h ↦ hsq 0 1 (by simp) (by simp [h])
  have hg₀ : g ≠ 0 := fun hg ↦ hF₀ (by rw [← hG, hg, Polynomial.homogenize_zero])
  -- No squared linear factor: `X₁ ^ 2 ∤ F` gives `k ≤ 1`, and `(X₀ - α X₁) ^ 2 ∤ F` gives
  -- simple roots.
  have hk := g.sub_natDegree_le_one_of_not_sq_dvd_homogenize (n := d) <| by
    simpa [hG] using hsq 0 1 (by simp)
  have hnodup := g.nodup_roots_of_not_sq_dvd_homogenize hgd fun α ↦ by
    have e : C 1 * X 0 + C (-α) * X 1 = (X 0 - C α * X 1 : MvPolynomial (Fin 2) R) := by
      rw [map_one, map_neg]
      ring
    rw [hG, ← e]
    exact hsq 1 (-α) (by simp)
  have hfac := g.homogenize_eq_C_mul_multiset_prod hgd hroots
  rw [hG] at hfac
  have hdk : g.natDegree + (d - g.natDegree) = d := Nat.add_sub_cancel' hgd
  generalize d - g.natDegree = k at hfac hdk hk
  -- The linear forms `X₀ - α X₁` for the roots `α`, and `k` copies of `X₁`.
  set s : Multiset (R × R) := g.roots.map (fun α ↦ ((1 : R), -α)) + Multiset.replicate k (0, 1)
  have hmem : ∀ ℓ ∈ s, (∃ α ∈ g.roots, ℓ = (1, -α)) ∨ ℓ = (0, 1) := fun ℓ hℓ ↦ by
    rcases Multiset.mem_add.1 hℓ with h | h
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 h
      exact Or.inl ⟨α, hα, rfl⟩
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  have hs : s.Nodup := by
    refine Multiset.nodup_add.2 ⟨hnodup.map fun α β h ↦ neg_injective (Prod.ext_iff.1 h).2,
      ?_, Multiset.disjoint_left.2 fun h1 h2 ↦ ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals simp
    · obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 h1
      exact one_ne_zero (Prod.ext_iff.1 (Multiset.eq_of_mem_replicate h2)).1
  set T : Finset (R × R) := ⟨s, hs⟩
  refine ⟨g.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hg₀, T, ?_, ?_, ?_, ?_⟩
  · simp [T, s, hroots, hdk]
  · exact (g.roots.pairwise_det_ne_zero_map_add_replicate k).mono
      fun ℓ hℓ ↦ Finset.mem_mk.1 hℓ
  · intro ℓ hℓ
    rcases hmem ℓ (Finset.mem_mk.1 hℓ) with ⟨α, hα, rfl⟩ | rfl
    · exact Or.inr ⟨α, hα, rfl⟩
    · exact Or.inl rfl
  · rw [Finset.prod_mk]
    exact hfac

/-- **Splitting of binary forms**, with multiplicity. Let `F` be a binary form of degree `d` over a
domain whose dehomogenization `F(X, 1)` has as many roots as its degree (for instance, over an
algebraically closed field). Then `F = a ∏_{ℓ ∈ s} (ℓ.1 X₀ + ℓ.2 X₁)` for a multiset `s` of `d`
linear forms. No hypothesis `F ≠ 0` is needed: the zero form is `0` times such a product. -/
theorem IsHomogeneous.exists_eq_C_mul_multiset_prod {R : Type*} [CommRing R] [IsDomain R]
    {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hroots : Multiset.card (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).roots =
      (MvPolynomial.aeval ![Polynomial.X, 1] F : Polynomial R).natDegree) :
    ∃ a : R, ∃ s : Multiset (R × R), Multiset.card s = d ∧
      F = C a * (s.map fun ℓ ↦ C ℓ.1 * X 0 + C ℓ.2 * X 1).prod :=
  ⟨_, _, by simp [hroots, Nat.add_sub_cancel' hF.natDegree_aeval_X_one_le],
    (Polynomial.homogenize_eq_of_isHomogeneous hF rfl).symm.trans
      (Polynomial.homogenize_eq_C_mul_multiset_prod hF.natDegree_aeval_X_one_le hroots)⟩


open scoped Polynomial in
/-- **Binary forms semi-invariant under `x ↦ x - t y` are multiples of `yᵈ`.** Over a domain, if a
binary form `f` of degree `d` satisfies `f(x - t y, y) = c f(x, y)` in `R[t][x, y]` for some
`c ∈ R[t]`, then `f` is a multiple of `X₁ ^ d`. -/
theorem IsHomogeneous.mem_span_X_one_pow_of_aeval_eq_smul {R : Type*} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin 2) R} {d : ℕ} (hf : f.IsHomogeneous d) (c : R[X])
    (h : MvPolynomial.aeval ![X 0 - C Polynomial.X * X 1, X 1] f = c • f.map (algebraMap R R[X])) :
    f ∈ R ∙ (X 1 ^ d : MvPolynomial (Fin 2) R) := by
  -- The dehomogenization `p = f(x, 1)` and the value `a = f(0, 1)`.
  set p : R[X] := MvPolynomial.aeval ![(Polynomial.X : R[X]), 1] f with hp
  set a : R := MvPolynomial.aeval ![(0 : R), 1] f with ha
  -- Evaluating the semi-invariance at a point `(x, y)` gives `f(x - t y, y) = c f(x, y)`.
  have ev (x y : R[X]) : MvPolynomial.aeval ![x - Polynomial.X * y, y] f =
      c * MvPolynomial.aeval ![x, y] f := by
    have e := congrArg (MvPolynomial.aeval ![x, y]) h
    rw [map_smul, smul_eq_mul, aeval_map_algebraMap, ← AlgHom.coe_restrictScalars' (R := R),
      comp_aeval_apply] at e
    convert e using 3
    ext i; fin_cases i <;> simp
  have hC : MvPolynomial.aeval ![(0 : R[X]), 1] f = Polynomial.C a := by
    rw [ha, ← Polynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1; ext i; fin_cases i <;> simp
  -- Evaluate at `(x, y) = (t, 1)` and at `(x, y) = (0, 1)`.
  have h1 : Polynomial.C a = c * p := by simpa [hC] using ev Polynomial.X 1
  have h2 : Polynomial.aeval (-Polynomial.X) p = c * Polynomial.C a := by
    rw [hp, comp_aeval_apply, ← hC, ← ev]
    congr 1; ext i; fin_cases i <;> simp
  have hdeg : p.natDegree = 0 := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · rw [hp0, Polynomial.natDegree_zero]
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, zero_mul, ← Polynomial.comp_eq_aeval, Polynomial.comp_eq_zero_iff] at h2
      rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd h2 hp0
      · have := congrArg Polynomial.natDegree h2
        simp at this
    · have := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hc0 hp0] at this
      omega
  -- `f` is the homogenization of its dehomogenization `p`, which is constant.
  have hf' : f = C (p.coeff 0) * X 1 ^ d := by
    rw [← Polynomial.homogenize_C, ← Polynomial.eq_C_of_natDegree_eq_zero hdeg,
      Polynomial.homogenize_eq_of_isHomogeneous hf hp.symm]
  exact Submodule.mem_span_singleton.mpr ⟨p.coeff 0, by rw [hf', smul_eq_C_mul]⟩

end MvPolynomial
