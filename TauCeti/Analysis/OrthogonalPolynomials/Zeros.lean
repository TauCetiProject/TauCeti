/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# The zeros of the monic orthogonal polynomials

For an orthogonality measure `μ`, the monic orthogonal polynomial `monic μ n` has `n` distinct
real zeros, and every zero has points of the support of `μ` on both sides; in particular, if
`μ` is concentrated on `[a, b]`, all zeros lie in `(a, b)`. The proof is the classical sign
argument: let `q` be the product of the `X - x` over the zeros `x` of odd multiplicity with
points of the support on both sides. Then `monic μ n * q` does not change sign on the support,
so its integral vanishes only if it vanishes on the support, which is infinite. Hence `q` cannot
have degree less than `n`, and `monic μ n` has at least `n` such zeros.

## Main definitions

* `TauCeti.OrthogonalPolynomials.zeros μ n i`: the `i`-th smallest root of `monic μ n`, for
  `i : Fin n`.

## Main results

* `IsOrthogonalityMeasure.card_roots_monic`, `IsOrthogonalityMeasure.nodup_roots_monic`:
  `monic μ n` has `n` real roots, all simple.
* `IsOrthogonalityMeasure.exists_lt_and_exists_gt_of_mem_roots_monic`: if `μ` is concentrated on
  a set `S`, every root of `monic μ n` has points of `S` on both sides; with `S = μ.support`, the
  zeros lie in the interior of the convex hull of the support.
* `IsOrthogonalityMeasure.zeros_spec`: the zeros are strictly increasing, are roots, and
  `monic μ n = ∏ i, (X - zeros μ n i)` (DLMF 18.2.19).
* `IsOrthogonalityMeasure.neg_one_pow_mul_eval_derivative_monic_zeros_pos`: the derivative of
  `monic μ n` alternates in sign at its zeros, `(-1)^{n-1-j} p_n'(x_j) > 0`.
* `IsOrthogonalityMeasure.zeros_mem_Ioo`: if `μ` is concentrated on `[a, b]`, every zero lies in
  `(a, b)`.
* `zeros_one`: the zero of `monic μ 1` is the mean `∫ x dμ / μ(ℝ)`.

The argument for the reality and simplicity of the zeros follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/OrthogonalPolynomials/General.lean`
(`orthogonal_polynomials_roots` and `eval_nonneg_or_nonpos`); here it is run on the zeros
separating the support, which also gives their location.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.1, p. 253.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 5.2, p. 27.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.19, p. 7.
* *NIST Digital Library of Mathematical Functions*, §18.2(vi).
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- The zeros of `monic μ n` in increasing order: `zeros μ n i` is the `i`-th smallest root,
counted with multiplicity, and `0` if `monic μ n` has at most `i` real roots. For an
orthogonality measure the roots are `n` distinct reals (`IsOrthogonalityMeasure.zeros_spec`). -/
noncomputable def zeros (μ : Measure ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  ((monic μ n).roots.sort (· ≤ ·)).getD i 0

theorem zeros_def (μ : Measure ℝ) (n : ℕ) (i : Fin n) :
    zeros μ n i = ((monic μ n).roots.sort (· ≤ ·)).getD i 0 := (rfl)

/-- The zero of `monic μ 1 = X - m` is the mean `m = ∫ x dμ / μ(ℝ)`, for every measure `μ`. -/
@[simp]
theorem zeros_one (μ : Measure ℝ) (i : Fin 1) :
    zeros μ 1 i = (∫ x, x ∂μ) / μ.real Set.univ := by
  rw [zeros_def, monic_one, roots_X_sub_C, Fin.val_eq_zero i]
  simp

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- The sign argument: if `μ` is concentrated on `S`, then `monic μ n` has at least `n` roots of
odd multiplicity with points of `S` on both sides. -/
private theorem le_card_roots_separating {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) :
    open scoped Classical in n ≤ ((monic μ n).roots.toFinset.filter fun x =>
      Odd ((monic μ n).rootMultiplicity x) ∧ (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t).card := by
  classical
  set P := monic μ n
  set s := P.roots.toFinset.filter fun x =>
    Odd (P.rootMultiplicity x) ∧ (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t
  by_contra! hlt
  set q : ℝ[X] := ∏ x ∈ s, (X - C x)
  have hq0 : q ≠ 0 := (monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x).ne_zero
  have hPq : P * q ≠ 0 := mul_ne_zero (monic_ne_zero μ n) hq0
  have horth : pairing μ P q = 0 := pairing_monic_eq_zero hμ.integrable_pow
    (by rwa [natDegree_finsetProd_X_sub_C_eq_card])
  -- `P * q` has constant sign on `S`: its roots of odd multiplicity do not separate `S`
  have hsign : (∀ t ∈ S, 0 ≤ (P * q).eval t) ∨ ∀ t ∈ S, (P * q).eval t ≤ 0 := by
    refine forall_eval_nonneg_or_forall_eval_nonpos_of_forall_odd_rootMultiplicity fun x hx => ?_
    by_contra hsep
    simp only [not_or, not_forall, not_le, exists_prop] at hsep
    have hqx : q.rootMultiplicity x = if x ∈ s then 1 else 0 := by
      rw [← count_roots, roots_prod_X_sub_C]
      split_ifs with hxs
      · exact Multiset.count_eq_one_of_mem s.nodup hxs
      · exact Multiset.count_eq_zero.2 hxs
    rw [rootMultiplicity_mul hPq, hqx] at hx
    split_ifs at hx with hxs
    · exact Nat.odd_add_one.1 hx (Finset.mem_filter.1 hxs).2.1
    · rw [add_zero] at hx
      refine hxs (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots (monic_ne_zero μ n)).2
        ((rootMultiplicity_pos (monic_ne_zero μ n)).1 hx.pos)), hx, hsep.1, hsep.2⟩)
  -- hence `P * q` vanishes `μ`-almost everywhere, against positive definiteness
  have hint := hμ.integrable_eval (P * q)
  have hzero : ∫ t, (P * q).eval t ∂μ = 0 := by simpa [pairing_def] using horth
  have hae : (fun t => (P * q).eval t) =ᵐ[μ] 0 := by
    rcases hsign with hs | hs
    · exact (integral_eq_zero_iff_of_nonneg_ae (hS.mono fun t ht => hs t ht) hint).1 hzero
    · have h := (integral_eq_zero_iff_of_nonneg_ae (hS.mono fun t ht => neg_nonneg.2 (hs t ht))
        hint.neg).1 (by rw [integral_neg, hzero, neg_zero])
      exact h.mono fun t ht => neg_eq_zero.1 ht
  refine (hμ.pairing_self_pos hPq).ne' ?_
  rw [pairing_def]
  exact integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])

/-- The counts behind the sign argument: if `μ` is concentrated on `S`, then `monic μ n` has `n`
roots, all simple, each with points of `S` on both sides. -/
private theorem roots_monic_spec {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) (n : ℕ) :
    (monic μ n).roots.card = n ∧ (monic μ n).roots.Nodup ∧
      ∀ x ∈ (monic μ n).roots, (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t := by
  classical
  have h := hμ.le_card_roots_separating hS n
  have h1 := Finset.card_filter_le (monic μ n).roots.toFinset fun x =>
    Odd ((monic μ n).rootMultiplicity x) ∧ (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t
  have h2 := Multiset.toFinset_card_le (monic μ n).roots
  have h3 : (monic μ n).roots.card ≤ n := by simpa using card_roots' (monic μ n)
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.1 (by omega), fun x hx => ?_⟩
  exact (Finset.card_filter_eq_iff.1 (h1.antisymm (by omega)) x (Multiset.mem_toFinset.2 hx)).2

/-- **The number of zeros.** For an orthogonality measure, `monic μ n` has `n` real roots,
counted with multiplicity (AAR Theorem 5.4.1). -/
theorem card_roots_monic (n : ℕ) : (monic μ n).roots.card = n :=
  (hμ.roots_monic_spec (S := Set.univ) (by simp) n).1

/-- **Simplicity of the zeros.** For an orthogonality measure, the real roots of `monic μ n` are
simple (AAR Theorem 5.4.1). -/
theorem nodup_roots_monic (n : ℕ) : (monic μ n).roots.Nodup :=
  (hμ.roots_monic_spec (S := Set.univ) (by simp) n).2.1

/-- **Location of the zeros.** If an orthogonality measure `μ` is concentrated on a set `S`, every
root of `monic μ n` has points of `S` on both sides of it. With `S = μ.support`, the zeros lie in
the interior of the convex hull of the support (Chihara, Ch. I, Theorem 5.2). -/
theorem exists_lt_and_exists_gt_of_mem_roots_monic {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
    {x : ℝ} (hx : x ∈ (monic μ n).roots) : (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t :=
  (hμ.roots_monic_spec hS n).2.2 x hx

/-- **The zeros are real and simple** (DLMF 18.2.19). For an orthogonality measure, the zeros
`zeros μ n` of `monic μ n` are strictly increasing, each is a root, and
`monic μ n = ∏ i, (X - zeros μ n i)`. -/
theorem zeros_spec (n : ℕ) :
    StrictMono (zeros μ n) ∧ (∀ i, (monic μ n).eval (zeros μ n i) = 0) ∧
      monic μ n = ∏ i, (X - C (zeros μ n i)) := by
  set l := (monic μ n).roots.sort (· ≤ ·)
  have hlen : l.length = n := by rw [Multiset.length_sort, hμ.card_roots_monic]
  have hget (i : Fin n) : zeros μ n i = l[i.val] :=
    List.getD_eq_getElem _ _ (i.isLt.trans_eq hlen.symm)
  have hnd : l.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hμ.nodup_roots_monic n
  have hlt : l.Pairwise (· < ·) :=
    ((Multiset.pairwise_sort _ _).and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [hget, hget]
    exact List.pairwise_iff_getElem.1 hlt _ _ _ _ hij
  · rw [hget, ← IsRoot.def, ← mem_roots (monic_ne_zero μ n), ← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  · conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_monic μ n)
      (by rw [hμ.card_roots_monic, natDegree_monic]), ← Multiset.sort_eq (monic μ n).roots (· ≤ ·)]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun i => by
      simp only [hget, finCongr_apply_coe, l]

/-- The indexed zeros of a monic orthogonal polynomial are strictly increasing. -/
theorem zeros_strictMono (n : ℕ) : StrictMono (zeros μ n) :=
  (hμ.zeros_spec n).1

/-- Distinct indices give distinct zeros of a monic orthogonal polynomial. -/
theorem zeros_injective (n : ℕ) : Function.Injective (zeros μ n) :=
  (hμ.zeros_strictMono n).injective

/-- A monic orthogonal polynomial vanishes at each of its indexed zeros. -/
@[simp]
theorem eval_monic_zeros (n : ℕ) (i : Fin n) : (monic μ n).eval (zeros μ n i) = 0 :=
  (hμ.zeros_spec n).2.1 i

/-- Every indexed zero belongs to the roots of the monic orthogonal polynomial. -/
theorem zeros_mem_roots (n : ℕ) (i : Fin n) : zeros μ n i ∈ (monic μ n).roots :=
  (mem_roots (monic_ne_zero μ n)).2 (hμ.eval_monic_zeros n i)

/-- A monic orthogonal polynomial is the product of the linear factors at its indexed zeros. -/
theorem monic_eq_prod_zeros (n : ℕ) : monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  (hμ.zeros_spec n).2.2

/-- **The derivative alternates in sign at the zeros.** For an orthogonality measure `μ`, the
derivative of `monic μ n` at its `j`-th zero has the sign `(-1)^{n-1-j}`. -/
theorem neg_one_pow_mul_eval_derivative_monic_zeros_pos (n : ℕ) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j : ℕ) * (derivative (monic μ n)).eval (zeros μ n j) := by
  classical
  set y := zeros μ n
  have hy := hμ.zeros_strictMono n
  -- `p'(yⱼ) = ∏_{a ≠ j} (yⱼ - yₐ)`
  have hder : (derivative (monic μ n)).eval (y j) =
      ∏ a ∈ Finset.univ.erase j, (y j - y a) := by
    rw [hμ.monic_eq_prod_zeros]
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := y) (Finset.mem_univ j)
    rw [Lagrange.eval_nodal, Lagrange.nodal] at h
    exact h
  -- split the factors at `j`; those with `a > j` are negative
  have hsplit : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
  have hneg : ∏ a ∈ Finset.Ioi j, (y j - y a) =
      (-1 : ℝ) ^ (n - 1 - j : ℕ) * ∏ a ∈ Finset.Ioi j, (y a - y j) := by
    rw [← Fin.card_Ioi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  rw [hder, hsplit, Finset.prod_union (Finset.disjoint_left.2 fun a ha hb => by
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at ha hb; exact lt_asymm ha hb), hneg]
  have hs : ((-1 : ℝ) ^ (n - 1 - j : ℕ)) * (-1) ^ (n - 1 - j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  convert mul_pos (Finset.prod_pos fun a ha => sub_pos.2 (hy (Finset.mem_Iio.1 ha)))
    (Finset.prod_pos fun a ha => sub_pos.2 (hy (Finset.mem_Ioi.1 ha))) using 1
  linear_combination (∏ a ∈ Finset.Iio j, (y j - y a)) * (∏ a ∈ Finset.Ioi j, (y a - y j)) * hs

/-- The roots of `monic μ n` are exactly the indexed zeros `zeros μ n i`. -/
theorem mem_roots_monic_iff {n : ℕ} {x : ℝ} :
    x ∈ (monic μ n).roots ↔ ∃ i, zeros μ n i = x := by
  rw [mem_roots (monic_ne_zero μ n), IsRoot.def, hμ.monic_eq_prod_zeros]
  simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- **The zeros lie inside the interval of orthogonality.** If an orthogonality measure `μ` is
concentrated on `[a, b]`, every zero of `monic μ n` lies in `(a, b)` (DLMF §18.2(vi)). -/
theorem zeros_mem_Ioo {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) (i : Fin n) :
    zeros μ n i ∈ Set.Ioo a b := by
  obtain ⟨⟨t, ht, hlt⟩, ⟨t', ht', hgt⟩⟩ :=
    hμ.exists_lt_and_exists_gt_of_mem_roots_monic hab (hμ.zeros_mem_roots n i)
  exact ⟨ht.1.trans_lt hlt, hgt.trans_le ht'.2⟩

end IsOrthogonalityMeasure

end TauCeti.OrthogonalPolynomials
