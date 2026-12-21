/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Analysis.Normed.Monoid.MulUnit
import TauCeti.Analysis.Normed.Ring.Multiset

/-!
# Locating a root of a split polynomial

Let `p` be a split polynomial over a domain with a multiplicative seminorm. If
`p.natDegree ≠ 0`, the root `b` of `p` nearest to `u` has
`‖p.leadingCoeff‖ * ‖u - b‖ ^ p.natDegree ≤ ‖p.eval u‖`. Indeed `p.eval u` is the leading
coefficient times the product of `u - b` over the roots `b`, and there are `p.natDegree` of
them. Consequently, if `p` is small at `u` compared with its leading coefficient,
`‖p.eval u‖ < ‖p.leadingCoeff‖ * r ^ p.natDegree` with `0 ≤ r`, then some root of `p` lies
within `r` of `u`. Equivalently, if every root of `p` lies at distance at least `d ≥ 0` from `u`,
then `‖p.leadingCoeff‖ * d ^ p.natDegree ≤ ‖p.eval u‖`.

For the upper bound, the seminorm need only be submultiplicative. For each point `u` some
root `b` of a nonconstant split polynomial `p` satisfies
`‖p.eval u‖ ≤ ‖p.leadingCoeff‖ * ‖u - b‖ ^ p.natDegree`
(`Polynomial.Splits.exists_mem_roots_norm_eval_le_norm_mul_pow`).

For monic `p` we can omit the leading coefficient even when `‖1‖ ≠ 1`. In particular, if
`1 ≤ ‖p.coeff 0‖`, some root has norm at least one. This monic unit-radius test
(`Polynomial.Monic.exists_mem_roots_one_le_norm`) is used in
`TauCeti.Analysis.Polynomial.Irreducible.Basic`. The lower bound is used in
`TauCeti.Analysis.Polynomial.ContinuityOfRoots.Approximation`.
-/

public section

open Polynomial

namespace Polynomial.Splits

/-- **A root near every point.** If a split polynomial `p` has positive degree `n`, then for
every point `u` the nearest root `b` of `p` has `‖p.leadingCoeff‖ * ‖u - b‖ ^ n ≤ ‖p.eval u‖`,
since `‖p.eval u‖` is `‖p.leadingCoeff‖` times the product of the distances from `u` to the `n`
roots of `p`, counted with multiplicity. For monic `p` over a normed field, `u` lies within
`‖p.eval u‖^(1/n)` of a root. The seminorm only needs to be multiplicative. -/
theorem exists_mem_roots_norm_sub_pow_le {R : Type*} [SeminormedCommRing R] [IsDomain R]
    [NormMulClass R] {p : R[X]} (hp : p.Splits) (hn : p.natDegree ≠ 0) (u : R) :
    ∃ b ∈ p.roots, ‖p.leadingCoeff‖ * ‖u - b‖ ^ p.natDegree ≤ ‖p.eval u‖ := by
  classical
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, ← hp.natDegree_eq_card_roots]
    exact Nat.pos_of_ne_zero hn
  obtain ⟨b, hb, hmin⟩ := p.roots.toFinset.exists_min_image (fun b ↦ ‖u - b‖) hne
  refine ⟨b, Multiset.mem_toFinset.1 hb, ?_⟩
  -- A leading coefficient of norm zero makes the claim trivial; otherwise `‖1‖ = 1`.
  rcases eq_or_ne ‖p.leadingCoeff‖ 0 with hlc | hlc
  · rw [hlc, zero_mul]
    exact norm_nonneg _
  have : NormOneClass R :=
    ⟨TauCeti.NormedRing.norm_one_of_norm_mul hlc fun x ↦ norm_mul _ x⟩
  rw [hp.eval_eq_prod_roots, norm_mul, Multiset.norm_prod_map, hp.natDegree_eq_card_roots]
  gcongr
  calc ‖u - b‖ ^ Multiset.card p.roots = (p.roots.map fun _ ↦ ‖u - b‖).prod := by simp
    _ ≤ _ := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
      fun c hc ↦ hmin c (Multiset.mem_toFinset.2 hc)

/-- A split polynomial that is small at `u` compared with its leading coefficient has a root
near `u`: if `‖p.eval u‖ < ‖p.leadingCoeff‖ * r ^ p.natDegree` and `0 ≤ r`, some root `b` of
`p` satisfies `‖u - b‖ < r`. The seminorm only needs to be multiplicative. -/
theorem exists_mem_roots_norm_sub_lt {R : Type*} [SeminormedCommRing R] [IsDomain R]
    [NormMulClass R] {p : R[X]} (hp : p.Splits) {u : R} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖p.eval u‖ < ‖p.leadingCoeff‖ * r ^ p.natDegree) :
    ∃ b ∈ p.roots, ‖u - b‖ < r := by
  -- A constant `p` has `p.eval u = p.leadingCoeff`, which contradicts `h`.
  rcases eq_or_ne p.natDegree 0 with h0 | h0
  · have he : p.eval u = p.leadingCoeff := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      rw [eval_C, leadingCoeff, h0]
    rw [he, h0, pow_zero, mul_one] at h
    exact absurd h (lt_irrefl _)
  obtain ⟨b, hb, hle⟩ := hp.exists_mem_roots_norm_sub_pow_le h0 u
  exact ⟨b, hb, lt_of_pow_lt_pow_left₀ _ hr
    (lt_of_mul_lt_mul_left (hle.trans_lt h) (norm_nonneg _))⟩

/-- **A lower bound away from the roots.** If every root of a split polynomial `p` lies at
distance at least `d ≥ 0` from `u`, then `‖p.leadingCoeff‖ * d ^ p.natDegree ≤ ‖p.eval u‖`.
This includes constant `p`. The seminorm only needs to be multiplicative. -/
theorem norm_leadingCoeff_mul_pow_le_norm_eval {R : Type*} [SeminormedCommRing R] [IsDomain R]
    [NormMulClass R] {p : R[X]} (hp : p.Splits) {u : R} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ b ∈ p.roots, d ≤ ‖u - b‖) :
    ‖p.leadingCoeff‖ * d ^ p.natDegree ≤ ‖p.eval u‖ := by
  by_contra! hlt
  obtain ⟨b, hb, hub⟩ := hp.exists_mem_roots_norm_sub_lt hd hlt
  exact (h b hb).not_gt hub

variable {R : Type*} [SeminormedCommRing R] [IsDomain R] {p : R[X]}

private theorem norm_prod_sub_roots_le_pow (hp : p.Splits) (hn : p.natDegree ≠ 0)
    {u : R} {r : ℝ} (h : ∀ b ∈ p.roots, ‖u - b‖ ≤ r) :
    ‖(p.roots.map fun b ↦ u - b).prod‖ ≤ r ^ p.natDegree := by
  let s := p.roots.map fun b ↦ u - b
  have hs : s ≠ 0 := Multiset.map_eq_zero.not.mpr (hp.roots_ne_zero hn)
  have hcard : s.card = p.natDegree := (Multiset.card_map _ _).trans hp.natDegree_eq_card_roots.symm
  rw [← hcard]
  refine (s.norm_prod_le' hs).trans ?_
  rw [← coe_normAddGroupSeminorm R]
  apply Multiset.prod_map_le_pow_card
  · simp
  · simpa [s] using h

/-- For each point `u`, some root `b` of a nonconstant split polynomial `p` satisfies
`‖p.eval u‖ ≤ ‖p.leadingCoeff‖ * ‖u - b‖ ^ p.natDegree`.
One may take `b` to be any root farthest from `u`. -/
theorem exists_mem_roots_norm_eval_le_norm_mul_pow (hp : p.Splits) (hn : p.natDegree ≠ 0)
    (u : R) : ∃ b ∈ p.roots, ‖p.eval u‖ ≤ ‖p.leadingCoeff‖ * ‖u - b‖ ^ p.natDegree := by
  obtain ⟨b, hb, hmax⟩ := Multiset.exists_max_image (fun b ↦ ‖u - b‖) (hp.roots_ne_zero hn)
  refine ⟨b, hb, ?_⟩
  rw [hp.eval_eq_prod_roots]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hp.norm_prod_sub_roots_le_pow hn hmax) (norm_nonneg _))

/-- A nonconstant split polynomial has a root outside the open unit disc if its constant
coefficient has norm at least that of its leading coefficient and the latter is positive.
This generalizes the root-product step of Prasolov, *Polynomials*, §7.2, Theorem 7.2(a). -/
theorem exists_mem_roots_one_le_norm (hp : p.Splits) (hn : p.natDegree ≠ 0)
    (hlc : 0 < ‖p.leadingCoeff‖) (hzero : ‖p.leadingCoeff‖ ≤ ‖p.coeff 0‖) :
    ∃ b ∈ p.roots, 1 ≤ ‖b‖ := by
  obtain ⟨b, hb, hle⟩ := hp.exists_mem_roots_norm_eval_le_norm_mul_pow hn 0
  rw [← coeff_zero_eq_eval_zero, zero_sub, norm_neg] at hle
  refine ⟨b, hb, le_of_pow_le_pow_left₀ hn (norm_nonneg _) ?_⟩
  apply le_of_mul_le_mul_left _ hlc
  simpa using hzero.trans hle

end Polynomial.Splits

namespace Polynomial.Monic

variable {R : Type*} [SeminormedCommRing R] [IsDomain R] {p : R[X]}

/-- If every root of a nonconstant monic split polynomial lies within distance `r` of `u`,
then `‖p.eval u‖ ≤ r ^ p.natDegree`. The positive degree ensures that the product is nonempty,
so no normalization of the seminorm at one is needed. -/
theorem norm_eval_le_pow_of_forall_mem_roots (hm : p.Monic) (hp : p.Splits)
    (hn : p.natDegree ≠ 0) {u : R} {r : ℝ} (h : ∀ b ∈ p.roots, ‖u - b‖ ≤ r) :
    ‖p.eval u‖ ≤ r ^ p.natDegree := by
  rw [hp.eval_eq_prod_roots_of_monic hm]
  exact hp.norm_prod_sub_roots_le_pow hn h

/-- If `‖p.eval u‖` exceeds `r ^ p.natDegree` for a nonconstant monic split polynomial,
some root lies at distance strictly greater than `r` from `u`. -/
theorem exists_mem_roots_lt_norm_sub (hm : p.Monic) (hp : p.Splits) (hn : p.natDegree ≠ 0)
    {u : R} {r : ℝ} (h : r ^ p.natDegree < ‖p.eval u‖) :
    ∃ b ∈ p.roots, r < ‖u - b‖ := by
  by_contra! hall
  exact h.not_ge (hm.norm_eval_le_pow_of_forall_mem_roots hp hn hall)

/-- A nonconstant monic split polynomial whose constant coefficient has norm at least one
has a root of norm at least one, even when `‖1‖ > 1`. This generalizes the root-product step
of Prasolov, *Polynomials*, §7.2, Theorem 7.2(a). -/
theorem exists_mem_roots_one_le_norm (hm : p.Monic) (hp : p.Splits) (hn : p.natDegree ≠ 0)
    (hzero : 1 ≤ ‖p.coeff 0‖) : ∃ b ∈ p.roots, 1 ≤ ‖b‖ := by
  obtain ⟨b, hb, hmax⟩ := Multiset.exists_max_image norm (hp.roots_ne_zero hn)
  have hle := hm.norm_eval_le_pow_of_forall_mem_roots hp hn (u := 0) (r := ‖b‖)
    (by simpa using hmax)
  rw [← coeff_zero_eq_eval_zero] at hle
  exact ⟨b, hb, le_of_pow_le_pow_left₀ hn (norm_nonneg b) (by simpa using hzero.trans hle)⟩

end Polynomial.Monic
