/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.OrthogonalPolynomials.System
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The zeros of the monic orthogonal polynomials

For a measure `μ` with finite moments whose support has at least `n` points, the monic
orthogonal polynomial `monic μ n` has `n` distinct real zeros. If the support has more than `n`
points, every zero has points of the support of `μ` on both sides; in particular, if `μ` is
concentrated on `[a, b]`, all zeros lie in `(a, b)`. If the support has exactly `n` points, the
zeros are the points of the support. Orthogonality measures, whose support is infinite, satisfy
all of this for every `n`; measures with finitely many atoms, such as the spectral measure of a
Hermitian matrix at a vector, satisfy it up to their number of atoms.

The proof is the classical sign argument: let `q` be the product of the `X - x` over the zeros
`x` of odd multiplicity with points of the support on both sides. Then `monic μ n * q` does not
change sign on the support, so its integral vanishes only if it vanishes on the support. The
zeros of `q` are zeros of `monic μ n`, so `monic μ n` would vanish on the support, which has
more than `n` points. Hence `q` cannot have degree less than `n`, and `monic μ n` has at least
`n` such zeros.

## Main definitions

* `TauCeti.OrthogonalPolynomials.zeros μ n i`: the `i`-th smallest root of `monic μ n`, for
  `i : Fin n`.

## Main results

* `zeros_eq_of_monotone`: a factorization `monic μ n = ∏ i, (X - v i)` with `v`
  nondecreasing determines the zeros, `zeros μ n = v`.
* `card_roots_monic_of_le_encard`, `nodup_roots_monic_of_le_encard`, `zeros_spec_of_le_encard`:
  if `μ` has finite moments and its support has at least `n` points, `monic μ n` has `n` real
  roots, all simple, and is the product of the `X - zeros μ n i` with strictly increasing zeros.
* `zeros_strictMono_of_le_encard`, `eval_monic_zeros_of_le_encard`,
  `monic_eq_prod_zeros_of_le_encard`, `mem_roots_monic_iff_of_le_encard` and
  `neg_one_pow_mul_eval_derivative_monic_zeros_pos_of_le_encard`: the separate statements about
  the zeros under the same hypotheses, including the alternating sign of the derivative.
* `aeval_monic_eq_zero_iff_of_le_encard`: under the same hypotheses, the zeros of `monic μ n` in an
  extension of `ℝ`, such as `ℂ`, are the `zeros μ n i`;
  `IsOrthogonalityMeasure.aeval_monic_eq_zero_iff` is the form for orthogonality measures.
* `monic_divByMonic_eq_nodal_erase_of_le_encard`: with `p_n = monic μ n` and `x_i = zeros μ n i`,
  the quotient `p_n /ₘ (X − x_i)` is the nodal polynomial of the other zeros.
* `exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard`, `zeros_mem_Ioo_of_lt_encard`: if
  the support has more than `n` points, the zeros are separated by the support, and lie inside
  every interval carrying `μ`.
* `zeros_mem_of_le_encard`: if the support has at least `n` points, the zeros lie in every
  order-connected set carrying `μ`, such as an interval or a half-line.
* `mem_roots_monic_iff_mem_support`: if the support has exactly `n` points, the roots of
  `monic μ n` are the points of the support; `zeros_eq_of_support_eq_range` lists them in order.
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
  `(a, b)`; `IsOrthogonalityMeasure.lt_zeros` is the one-sided form for `[a, ∞)`.
* `eval_monic_ne_zero_of_ae_le`: if `μ` has finite moments, its support has strictly more than
  `n` points, and `μ` is concentrated on one side of `y`, then `(monic μ n).eval y ≠ 0`.
* `IsOrthogonal.eval_ne_zero_of_ae_le`: if `μ` is concentrated on one side of `y`, no member of
  an orthogonal system vanishes at `y`.
* `IsOrthogonal.roots_eq_map_zeros`: the roots of each member `p n` of an orthogonal system are
  the indexed zeros `zeros μ n i`.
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

/-- **Zeros from a factorization.** If `monic μ n = ∏ i, (X - v i)` with `v` nondecreasing, then
the zeros of `monic μ n` are the `v i`, in this order. This holds for every measure `μ`. -/
theorem zeros_eq_of_monotone {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v)
    (h : monic μ n = ∏ i, (X - C (v i))) : zeros μ n = v := by
  have hroots : (monic μ n).roots = List.ofFn v := by
    rw [h, ← List.prod_ofFn, ← roots_multiset_prod_X_sub_C (List.ofFn v : Multiset ℝ),
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Function.comp_def]
  have hsort : (monic μ n).roots.sort (· ≤ ·) = List.ofFn v :=
    List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hv.sortedLE_ofFn.pairwise
      (Multiset.coe_eq_coe.1 ((Multiset.sort_eq _ _).trans hroots))
  ext i
  rw [zeros_def, hsort, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

section FiniteMoments

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- The sign argument: if `μ` has finite moments and is concentrated on `S`, and its support has
more than `n` points, then `monic μ n` has at least `n` roots of odd multiplicity with points of
`S` on both sides. -/
private theorem le_card_roots_separating {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) :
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
  have horth : pairing μ P q = 0 := pairing_monic_eq_zero hint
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
  -- hence `P * q` vanishes `μ`-almost everywhere
  have hae : (fun t => P.eval t * q.eval t) =ᵐ[μ] 0 :=
    ae_eq_zero_of_integral_eq_zero_of_ae_nonneg_or_nonpos (integrable_eval_mul_eval hint P q)
      (by rwa [pairing_def] at horth)
      (hsign.imp (fun hs => hS.mono fun t ht => by simpa only [eval_mul] using hs t ht)
        (fun hs => hS.mono fun t ht => by simpa only [eval_mul] using hs t ht))
  -- the roots of `q` are roots of `P`, so `P` vanishes on the support, against `n < |supp μ|`
  have hP (x : ℝ) (hx : x ∈ μ.support) : P.eval x = 0 := by
    have h0 : P.eval x * q.eval x = 0 :=
      (Measure.ae_eq_iff_eqOn_support μ (by fun_prop) continuous_zero).1 hae hx
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · simp only [q, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
        sub_eq_zero] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact (mem_roots (monic_ne_zero μ n)).1
        (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hy).1)
  exact (pairing_monic_self_pos hint hn).ne' (pairing_eq_zero_of_forall_mem_support hP _)

/-- The counts behind the sign argument: if `μ` has finite moments, is concentrated on `S`, and
its support has more than `n` points, then `monic μ n` has `n` roots, all simple, each with points
of `S` on both sides. -/
private theorem roots_monic_spec {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) :
    (monic μ n).roots.card = n ∧ (monic μ n).roots.Nodup ∧
      ∀ x ∈ (monic μ n).roots, (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t := by
  classical
  have h := le_card_roots_separating hint hS hn
  have h1 := Finset.card_filter_le (monic μ n).roots.toFinset fun x =>
    Odd ((monic μ n).rootMultiplicity x) ∧ (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t
  have h2 := Multiset.toFinset_card_le (monic μ n).roots
  have h3 : (monic μ n).roots.card ≤ n := by simpa using card_roots' (monic μ n)
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.1 (by omega), fun x hx => ?_⟩
  exact (Finset.card_filter_eq_iff.1 (h1.antisymm (by omega)) x (Multiset.mem_toFinset.2 hx)).2

/-- If the support of `μ` has exactly `n` points, the roots of `monic μ n` are the points of the
support, each once. -/
private theorem roots_monic_eq_toFinset_val {n : ℕ} (hn : μ.support.encard = n) :
    (monic μ n).roots = (Set.finite_of_encard_eq_coe hn).toFinset.val := by
  set hfin := Set.finite_of_encard_eq_coe hn
  refine (Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset hfin.toFinset.nodup).2 fun x hx => ?_) ?_).symm
  · exact (mem_roots (monic_ne_zero μ n)).2
      (eval_monic_eq_zero_of_mem_support hint hn (hfin.mem_toFinset.1 hx))
  · rw [Finset.card_val, ← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card, hn]
    exact_mod_cast (card_roots' (monic μ n)).trans_eq (natDegree_monic μ n)

/-- **The zeros at the size of a finite support.** If `μ` has finite moments and its support has
exactly `n` points, the roots of `monic μ n` are exactly the points of the support. -/
theorem mem_roots_monic_iff_mem_support {n : ℕ} (hn : μ.support.encard = n) {x : ℝ} :
    x ∈ (monic μ n).roots ↔ x ∈ μ.support := by
  rw [roots_monic_eq_toFinset_val hint hn, Finset.mem_val, Set.Finite.mem_toFinset]

/-- **The number of zeros.** If `μ` has finite moments and its support has at least `n` points,
then `monic μ n` has `n` real roots, counted with multiplicity. -/
theorem card_roots_monic_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic μ n).roots.card = n := by
  rcases hn.lt_or_eq with hn | hn
  · exact (roots_monic_spec hint (S := Set.univ) (by simp) hn).1
  · rw [roots_monic_eq_toFinset_val hint hn.symm, Finset.card_val, ← Nat.cast_inj (R := ℕ∞),
      ← Set.Finite.encard_eq_coe_toFinset_card, hn]

/-- **Simplicity of the zeros.** If `μ` has finite moments and its support has at least `n`
points, then the real roots of `monic μ n` are simple. -/
theorem nodup_roots_monic_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic μ n).roots.Nodup := by
  rcases hn.lt_or_eq with hn | hn
  · exact (roots_monic_spec hint (S := Set.univ) (by simp) hn).2.1
  · rw [roots_monic_eq_toFinset_val hint hn.symm]
    exact Finset.nodup _

/-- **Location of the zeros.** If `μ` has finite moments, is concentrated on a set `S`, and its
support has more than `n` points, every root of `monic μ n` has points of `S` on both sides of
it. -/
theorem exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard {S : Set ℝ}
    (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {x : ℝ}
    (hx : x ∈ (monic μ n).roots) : (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t :=
  (roots_monic_spec hint hS hn).2.2 x hx

/-- **The zeros are real and simple.** If `μ` has finite moments and its support has at least
`n` points, the zeros `zeros μ n` of `monic μ n` are strictly increasing, each is a root, and
`monic μ n = ∏ i, (X - zeros μ n i)`. -/
theorem zeros_spec_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    StrictMono (zeros μ n) ∧ (∀ i, (monic μ n).eval (zeros μ n i) = 0) ∧
      monic μ n = ∏ i, (X - C (zeros μ n i)) := by
  set l := (monic μ n).roots.sort (· ≤ ·)
  have hlen : l.length = n := by rw [Multiset.length_sort, card_roots_monic_of_le_encard hint hn]
  have hget (i : Fin n) : zeros μ n i = l[i.val] :=
    List.getD_eq_getElem _ _ (i.isLt.trans_eq hlen.symm)
  have hnd : l.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact nodup_roots_monic_of_le_encard hint hn
  have hlt : l.Pairwise (· < ·) :=
    ((Multiset.pairwise_sort _ _).and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [hget, hget]
    exact List.pairwise_iff_getElem.1 hlt _ _ _ _ hij
  · rw [hget, ← IsRoot.def, ← mem_roots (monic_ne_zero μ n), ← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  · conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_monic μ n)
      (by rw [card_roots_monic_of_le_encard hint hn, natDegree_monic]),
      ← Multiset.sort_eq (monic μ n).roots (· ≤ ·)]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun i => by
      simp only [hget, finCongr_apply_coe, l]

/-- If `μ` has finite moments and its support has at least `n` points, the indexed zeros of
`monic μ n` are strictly increasing. -/
theorem zeros_strictMono_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    StrictMono (zeros μ n) :=
  (zeros_spec_of_le_encard hint hn).1

/-- If `μ` has finite moments and its support has at least `n` points, distinct indices give
distinct zeros of `monic μ n`. -/
theorem zeros_injective_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    Function.Injective (zeros μ n) :=
  (zeros_strictMono_of_le_encard hint hn).injective

/-- If `μ` has finite moments and its support has at least `n` points, `monic μ n` vanishes at
each of its indexed zeros. -/
theorem eval_monic_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    (monic μ n).eval (zeros μ n i) = 0 :=
  (zeros_spec_of_le_encard hint hn).2.1 i

/-- If `μ` has finite moments and its support has at least `n` points, every indexed zero belongs
to the roots of `monic μ n`. -/
theorem zeros_mem_roots_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    zeros μ n i ∈ (monic μ n).roots :=
  (mem_roots (monic_ne_zero μ n)).2 (eval_monic_zeros_of_le_encard hint hn i)

/-- If `μ` has finite moments and its support has at least `n` points, `monic μ n` is the product
of the linear factors at its indexed zeros. -/
theorem monic_eq_prod_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  (zeros_spec_of_le_encard hint hn).2.2

/-- **The derivative alternates in sign at the zeros.** If `μ` has finite moments and its support
has at least `n` points, the derivative of `monic μ n` at its `j`-th zero has the sign
`(-1)^{n-1-j}`. -/
theorem neg_one_pow_mul_eval_derivative_monic_zeros_pos_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j : ℕ) * (derivative (monic μ n)).eval (zeros μ n j) := by
  rw [monic_eq_prod_zeros_of_le_encard hint hn, ← Lagrange.nodal]
  exact Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono
    (zeros_strictMono_of_le_encard hint hn) j

/-- If `μ` has finite moments and its support has at least `n` points, `monic μ n` has no zeros in
an extension domain of `ℝ`, such as `ℂ`, other than the real zeros `zeros μ n i`. -/
theorem aeval_monic_eq_zero_iff_of_le_encard {K : Type*} [CommRing K] [IsDomain K] [Algebra ℝ K]
    {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {z : K} :
    aeval z (monic μ n) = 0 ↔ ∃ i, algebraMap ℝ K (zeros μ n i) = z := by
  rw [monic_eq_prod_zeros_of_le_encard hint hn, map_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, aeval_X, aeval_C, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- If `μ` has finite moments and its support has at least `n` points, the roots of `monic μ n`
are exactly the indexed zeros `zeros μ n i`. -/
theorem mem_roots_monic_iff_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {x : ℝ} :
    x ∈ (monic μ n).roots ↔ ∃ i, zeros μ n i = x := by
  rw [mem_roots (monic_ne_zero μ n), IsRoot.def, ← coe_aeval_eq_eval]
  simpa only [Algebra.algebraMap_self_apply] using
    aeval_monic_eq_zero_iff_of_le_encard (K := ℝ) hint hn

/-- **The zeros at the size of a finite support, in order.** If `μ` has finite moments and its
support consists of the points `v 0 < ⋯ < v (n - 1)`, then the zeros of `monic μ n` are the `v i`,
in this order. -/
theorem zeros_eq_of_support_eq_range {n : ℕ} {v : Fin n → ℝ} (hv : StrictMono v)
    (h : μ.support = Set.range v) : zeros μ n = v := by
  have hn : μ.support.encard = n := by
    rw [h, ← Set.image_univ, hv.injective.encard_image, Set.encard_univ]
    simp
  refine ((zeros_strictMono_of_le_encard hint hn.ge).range_inj_of_wellFoundedLT hv).1 ?_
  ext x
  rw [← h, ← mem_roots_monic_iff_mem_support hint hn, mem_roots_monic_iff_of_le_encard hint hn.ge,
    Set.mem_range]

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` is the
nodal polynomial `∏_{j ≠ i} (X − x_j)` of the other zeros. -/
theorem monic_divByMonic_eq_nodal_erase_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) :
    monic μ n /ₘ (X - C (zeros μ n i)) = Lagrange.nodal (Finset.univ.erase i) (zeros μ n) := by
  rw [monic_eq_prod_zeros_of_le_encard hint hn, ← Lagrange.nodal,
    divByMonic_eq_div _ (monic_X_sub_C _), Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` vanishes
at the other zeros `x_j`, `j ≠ i`. -/
theorem eval_monic_divByMonic_zeros_of_ne_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {i j : Fin n} (hji : j ≠ i) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n j) = 0 := by
  rw [monic_divByMonic_eq_nodal_erase_of_le_encard hint hn]
  exact Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` does not
vanish at `x_i`: the zeros of `p_n` are simple. -/
theorem eval_monic_divByMonic_zeros_ne_zero_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) ≠ 0 := by
  rw [monic_divByMonic_eq_nodal_erase_of_le_encard hint hn]
  exact Lagrange.eval_nodal_not_at_node fun j hj =>
    (zeros_injective_of_le_encard hint hn).ne (Finset.mem_erase.1 hj).1.symm

/-- **The zeros lie inside an interval carrying the measure.** If `μ` has finite moments, is
concentrated on `[a, b]`, and its support has more than `n` points, every zero of `monic μ n` lies
in `(a, b)`. -/
theorem zeros_mem_Ioo_of_lt_encard {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) (i : Fin n) : zeros μ n i ∈ Set.Ioo a b := by
  obtain ⟨⟨t, ht, hlt⟩, ⟨t', ht', hgt⟩⟩ :=
    exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint hab hn
      (zeros_mem_roots_of_le_encard hint hn.le i)
  exact ⟨ht.1.trans_lt hlt, hgt.trans_le ht'.2⟩

/-- **The zeros lie in every interval carrying the measure.** If `μ` has finite moments, is
concentrated on an order-connected set `S`, such as `[a, b]` or `(-∞, b]`, and its support has at
least `n` points, every zero of `monic μ n` lies in `S`. If the support has exactly `n` points, the
zeros can be endpoints of `S`. -/
theorem zeros_mem_of_le_encard {S : Set ℝ} (hSo : S.OrdConnected) (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) : zeros μ n i ∈ S := by
  have hroot := zeros_mem_roots_of_le_encard hint hn i
  rcases hn.lt_or_eq with hlt | heq
  · obtain ⟨⟨t, ht, htx⟩, t', ht', hxt'⟩ :=
      exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint hS hlt hroot
    exact hSo.out ht ht' ⟨htx.le, hxt'.le⟩
  · -- the points of `S` in the finite support form a closed set carrying `μ`
    have hfin := (Set.finite_of_encard_eq_coe heq.symm).subset (Set.inter_subset_right (s := S))
    exact (Measure.support_subset_of_isClosed hfin.isClosed
      (Filter.inter_mem hS Measure.support_mem_ae)
      ((mem_roots_monic_iff_mem_support hint heq.symm).1 hroot)).1

end FiniteMoments

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- **The number of zeros.** For an orthogonality measure, `monic μ n` has `n` real roots,
counted with multiplicity (AAR Theorem 5.4.1). -/
theorem card_roots_monic (n : ℕ) : (monic μ n).roots.card = n :=
  card_roots_monic_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **Simplicity of the zeros.** For an orthogonality measure, the real roots of `monic μ n` are
simple (AAR Theorem 5.4.1). -/
theorem nodup_roots_monic (n : ℕ) : (monic μ n).roots.Nodup :=
  nodup_roots_monic_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **Location of the zeros.** If an orthogonality measure `μ` is concentrated on a set `S`, every
root of `monic μ n` has points of `S` on both sides of it. With `S = μ.support`, the zeros lie in
the interior of the convex hull of the support (Chihara, Ch. I, Theorem 5.2). -/
theorem exists_lt_and_exists_gt_of_mem_roots_monic {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
    {x : ℝ} (hx : x ∈ (monic μ n).roots) : (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t :=
  exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hμ.integrable_pow hS
    (by simp [hμ.encard_support]) hx

/-- **The zeros are real and simple** (DLMF 18.2.19). For an orthogonality measure, the zeros
`zeros μ n` of `monic μ n` are strictly increasing, each is a root, and
`monic μ n = ∏ i, (X - zeros μ n i)`. -/
theorem zeros_spec (n : ℕ) :
    StrictMono (zeros μ n) ∧ (∀ i, (monic μ n).eval (zeros μ n i) = 0) ∧
      monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  zeros_spec_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- The indexed zeros of a monic orthogonal polynomial are strictly increasing. -/
theorem zeros_strictMono (n : ℕ) : StrictMono (zeros μ n) :=
  zeros_strictMono_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- Distinct indices give distinct zeros of a monic orthogonal polynomial. -/
theorem zeros_injective (n : ℕ) : Function.Injective (zeros μ n) :=
  zeros_injective_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- A monic orthogonal polynomial vanishes at each of its indexed zeros. -/
@[simp]
theorem eval_monic_zeros (n : ℕ) (i : Fin n) : (monic μ n).eval (zeros μ n i) = 0 :=
  eval_monic_zeros_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- Every indexed zero belongs to the roots of the monic orthogonal polynomial. -/
theorem zeros_mem_roots (n : ℕ) (i : Fin n) : zeros μ n i ∈ (monic μ n).roots :=
  zeros_mem_roots_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- A monic orthogonal polynomial is the product of the linear factors at its indexed zeros. -/
theorem monic_eq_prod_zeros (n : ℕ) : monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  monic_eq_prod_zeros_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **The derivative alternates in sign at the zeros.** For an orthogonality measure `μ`, the
derivative of `monic μ n` at its `j`-th zero has the sign `(-1)^{n-1-j}`. -/
theorem neg_one_pow_mul_eval_derivative_monic_zeros_pos (n : ℕ) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j : ℕ) * (derivative (monic μ n)).eval (zeros μ n j) :=
  neg_one_pow_mul_eval_derivative_monic_zeros_pos_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) j

/-- The roots of `monic μ n` are exactly the indexed zeros `zeros μ n i`. -/
theorem mem_roots_monic_iff {n : ℕ} {x : ℝ} :
    x ∈ (monic μ n).roots ↔ ∃ i, zeros μ n i = x :=
  mem_roots_monic_iff_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- `monic μ n` has no zeros in an extension domain of `ℝ`, such as `ℂ`, other than the real zeros
`zeros μ n i`. -/
theorem aeval_monic_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K] [Algebra ℝ K] {n : ℕ}
    {z : K} : aeval z (monic μ n) = 0 ↔ ∃ i, algebraMap ℝ K (zeros μ n i) = z :=
  aeval_monic_eq_zero_iff_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- `p_n /ₘ (X − x_i)` vanishes at the other zeros `x_j`, `j ≠ i`. -/
theorem eval_monic_divByMonic_zeros_of_ne (n : ℕ) {i j : Fin n} (hji : j ≠ i) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n j) = 0 :=
  eval_monic_divByMonic_zeros_of_ne_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hji

/-- `p_n /ₘ (X − x_i)` does not vanish at `x_i`: the zeros of `p_n` are simple. -/
theorem eval_monic_divByMonic_zeros_ne_zero (n : ℕ) (i : Fin n) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) ≠ 0 :=
  eval_monic_divByMonic_zeros_ne_zero_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) i

/-- **The zeros lie inside the interval of orthogonality.** If an orthogonality measure `μ` is
concentrated on `[a, b]`, every zero of `monic μ n` lies in `(a, b)` (DLMF §18.2(vi)). -/
theorem zeros_mem_Ioo {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) (i : Fin n) :
    zeros μ n i ∈ Set.Ioo a b :=
  zeros_mem_Ioo_of_lt_encard hμ.integrable_pow hab (by simp [hμ.encard_support]) i

/-- If an orthogonality measure `μ` is concentrated on `[a, ∞)`, every zero of `monic μ n` is
greater than `a`. -/
theorem lt_zeros {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ) (i : Fin n) : a < zeros μ n i := by
  obtain ⟨⟨t, ht, hlt⟩, -⟩ :=
    hμ.exists_lt_and_exists_gt_of_mem_roots_monic (S := Set.Ici a) ha (hμ.zeros_mem_roots n i)
  exact (Set.mem_Ici.1 ht).trans_lt hlt

end IsOrthogonalityMeasure

/-- If `μ` has finite moments, its support has strictly more than `n` points, and `μ` is
concentrated on one side of `y`, then `monic μ n` does not vanish at `y`. -/
theorem eval_monic_ne_zero_of_ae_le (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {y : ℝ}
    (hy : (∀ᵐ x ∂μ, x ≤ y) ∨ ∀ᵐ x ∂μ, y ≤ x) : (monic μ n).eval y ≠ 0 := by
  intro hroot
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hroot
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ monic_ne_zero μ n)
  have hX : (X - C y : ℝ[X]).Monic := monic_X_sub_C y
  have hqdeg : q.natDegree + 1 = n := by
    have := congrArg natDegree hq
    rw [natDegree_monic, natDegree_mul hX.ne_zero hq0, natDegree_X_sub_C, add_comm] at this
    exact this.symm
  have horth : pairing μ (monic μ n) q = 0 := pairing_monic_eq_zero hint (by omega)
  have hint_prod : Integrable (fun x : ℝ => (x - y) * (q.eval x) ^ 2) μ := by
    have := integrable_eval_mul_eval hint (monic μ n) q
    simpa [hq, eval_mul, eval_sub, eval_X, eval_C, sq, mul_assoc] using this
  have hzero : ∫ x, (x - y) * (q.eval x) ^ 2 ∂μ = 0 := by
    simpa [pairing_def, hq, eval_mul, eval_sub, eval_X, eval_C, sq, mul_assoc] using horth
  have hae : (fun x : ℝ => (x - y) * (q.eval x) ^ 2) =ᵐ[μ] 0 :=
    ae_eq_zero_of_integral_eq_zero_of_ae_nonneg_or_nonpos hint_prod hzero <|
      hy.symm.imp
        (fun h => h.mono fun x hx => mul_nonneg (sub_nonneg.2 hx) (sq_nonneg _))
        (fun h => h.mono fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sq_nonneg _))
  have heqOn := (Measure.ae_eq_iff_eqOn_support μ
    (f := fun x : ℝ => (x - y) * (q.eval x) ^ 2) (by fun_prop) continuous_zero).1 hae
  refine (pairing_monic_self_pos hint hn).ne' <|
    pairing_eq_zero_of_forall_mem_support (fun x hx => ?_) _
  have h0 : (x - y) * (q.eval x) ^ 2 = 0 := heqOn hx
  rw [hq, eval_mul, eval_sub, eval_X, eval_C]
  rcases mul_eq_zero.1 h0 with hxy | hqx
  · rw [hxy, zero_mul]
  · rw [sq_eq_zero_iff.1 hqx, mul_zero]

/-- If an orthogonality measure is concentrated on one side of `y`, then no member of an orthogonal
system vanishes at `y`. -/
theorem IsOrthogonal.eval_ne_zero_of_ae_le {p : ℕ → ℝ[X]} (hp : IsOrthogonal μ p)
    (hμ : IsOrthogonalityMeasure μ) {y : ℝ} (hy : (∀ᵐ x ∂μ, x ≤ y) ∨ ∀ᵐ x ∂μ, y ≤ x) (n : ℕ) :
    (p n).eval y ≠ 0 := by
  obtain ⟨c, hc, hpc⟩ := (isOrthogonal_iff hμ p).1 hp n
  rw [hpc, eval_mul, eval_C]
  exact mul_ne_zero hc
    (eval_monic_ne_zero_of_ae_le hμ.integrable_pow (by simp [hμ.support_infinite.encard_eq]) hy)

/-- The roots of a member `p n` of an orthogonal system for an orthogonality measure, with
multiplicity, are the indexed zeros `zeros μ n i` of `monic μ n`. -/
theorem IsOrthogonal.roots_eq_map_zeros {p : ℕ → ℝ[X]} (hp : IsOrthogonal μ p)
    (hμ : IsOrthogonalityMeasure μ) (n : ℕ) : (p n).roots = Finset.univ.val.map (zeros μ n) := by
  obtain ⟨c, hc, hpc⟩ := (isOrthogonal_iff hμ p).1 hp n
  rw [hpc, hμ.monic_eq_prod_zeros, roots_C_mul_prod_X_sub_C _ _ hc]

end TauCeti.OrthogonalPolynomials
