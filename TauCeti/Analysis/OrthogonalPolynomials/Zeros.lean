/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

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

For a measure `μ` with finite moments whose support has at least `n` points, the monic orthogonal
polynomial `monic μ n` has `n` distinct real zeros; when the support has strictly more than `n`
points, every zero has points of the support of `μ` on both sides (in particular, if `μ` is
concentrated on `[a, b]`, all zeros lie in `(a, b)`), and when the support has exactly `n` points,
the zeros are the points of the support. For an orthogonality measure, whose support is infinite,
both properties hold in every degree `n`.

The proof below the support size is the classical sign argument: let `q` be the product of the
`X - x` over the zeros `x` of odd multiplicity with points of the support on both sides. Then
`monic μ n * q` does not change sign on the support, so its integral vanishes only if it vanishes
on the support; since every root of `q` is already a root of `monic μ n`, `monic μ n` itself must
vanish on the support, which has more than `n` points. Hence `q` cannot have degree less than `n`,
and `monic μ n` has at least `n` such zeros. At the support size itself, `monic μ n` is the nodal
polynomial of the support (`monic_eq_prod_X_sub_C_of_finite_support`).

## Main definitions

* `TauCeti.OrthogonalPolynomials.zeros μ n i`: the `i`-th smallest root of `monic μ n`, for
  `i : Fin n`.

## Main results

* `card_roots_monic_of_le_encard`, `nodup_roots_monic_of_le_encard`: for finite moments and
  `n ≤ |supp μ|`, `monic μ n` has `n` real roots, all simple;
  `IsOrthogonalityMeasure.card_roots_monic` and `IsOrthogonalityMeasure.nodup_roots_monic` are the
  case of an orthogonality measure.
* `exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard`: for finite moments, `n < |supp μ|`
  and `μ` concentrated on `S`, every root of `monic μ n` has points of `S` on both sides; with
  `S = μ.support`, the zeros lie in the interior of the convex hull of the support.
  `IsOrthogonalityMeasure.exists_lt_and_exists_gt_of_mem_roots_monic` is the case of an
  orthogonality measure.
* `roots_monic_eq_of_finite_support`, `mem_roots_monic_iff_mem_support`, `range_zeros_eq_support`:
  when `μ` has finite moments and finite support of size `n`, the roots of `monic μ n` are the
  points of `μ.support`, each simple.
* `zeros_strictMono_of_le_encard`, `eval_monic_zeros_of_le_encard`,
  `monic_eq_prod_zeros_of_le_encard`, `mem_roots_monic_iff_of_le_encard`: for `n ≤ |supp μ|`, the
  indexed zeros `zeros μ n` are strictly increasing, are the roots of `monic μ n`, and
  `monic μ n = ∏ i, (X - C (zeros μ n i))`; `IsOrthogonalityMeasure.zeros_spec` bundles these for
  an orthogonality measure (DLMF 18.2.19).
* `IsOrthogonalityMeasure.neg_one_pow_mul_eval_derivative_monic_zeros_pos`: the derivative of
  `monic μ n` alternates in sign at its zeros, `(-1)^{n-1-j} p_n'(x_j) > 0`.
* `zeros_mem_Ioo_of_lt_encard`, `lt_zeros_of_lt_encard` (and `IsOrthogonalityMeasure.zeros_mem_Ioo`,
  `IsOrthogonalityMeasure.lt_zeros`): if `μ` is concentrated on `[a, b]` (resp. `[a, ∞)`) and
  `n < |supp μ|`, every zero lies in `(a, b)` (resp. `(a, ∞)`).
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

section FiniteSupport

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- The sign argument: if `μ` has finite moments, its support has more than `n` points, and `μ`
is concentrated on `S`, then `monic μ n` has at least `n` roots of odd multiplicity with points
of `S` on both sides. -/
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
  -- hence `P * q` vanishes on the support; since every root of `q` is a root of `P`, so does `P`
  have hae : (fun t => (P * q).eval t) =ᵐ[μ] 0 :=
    ae_eq_zero_of_integral_eq_zero_of_ae_nonneg_or_nonpos
      (by simpa only [eval_mul] using integrable_eval_mul_eval hint P q)
      (by simpa [pairing_def] using horth)
      (hsign.imp (fun hs => hS.mono hs) (fun hs => hS.mono hs))
  have hsupp := (Measure.ae_eq_iff_eqOn_support μ (f := fun t => (P * q).eval t) (by fun_prop)
    continuous_zero).1 hae
  refine (pairing_monic_self_pos hint hn).ne'
    (pairing_eq_zero_of_forall_mem_support (fun t ht => ?_) _)
  have ht0 : P.eval t * q.eval t = 0 := by simpa [eval_mul] using hsupp ht
  rcases mul_eq_zero.1 ht0 with hPt | hqt
  · exact hPt
  · rw [eval_prod, Finset.prod_eq_zero_iff] at hqt
    obtain ⟨x, hxs, htx⟩ := hqt
    have htx' : t = x := sub_eq_zero.1 (by simpa using htx)
    exact htx' ▸ (mem_roots (monic_ne_zero μ n)).1
      (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hxs).1)

/-- The counts behind the sign argument: if `μ` has finite moments, its support has more than `n`
points, and `μ` is concentrated on `S`, then `monic μ n` has `n` roots, all simple, each with
points of `S` on both sides. -/
private theorem roots_monic_spec_of_lt_encard {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ}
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

/-- **The roots of the last polynomial of a finite system.** If `μ` has finite moments and finite
support, then the roots of `monic μ μ.support.ncard` are the points of the support, each with
multiplicity one. -/
theorem roots_monic_eq_of_finite_support (hfin : μ.support.Finite) :
    (monic μ μ.support.ncard).roots = hfin.toFinset.val := by
  rw [monic_eq_prod_X_sub_C_of_finite_support hint hfin, roots_prod_X_sub_C]

/-- If `μ` has finite moments and its support has exactly `n` points, then a real number is a
root of `monic μ n` if and only if it belongs to the support of `μ`. -/
theorem mem_roots_monic_iff_mem_support {n : ℕ} (hn : μ.support.encard = n) {x : ℝ} :
    x ∈ (monic μ n).roots ↔ x ∈ μ.support := by
  have hfin := Set.finite_of_encard_eq_coe hn
  have hncard : μ.support.ncard = n := by exact_mod_cast hfin.cast_ncard_eq.trans hn
  rw [← hncard, roots_monic_eq_of_finite_support hint hfin]
  exact hfin.mem_toFinset

/-- **The number of zeros.** For a measure with finite moments whose support has at least `n`
points, `monic μ n` has `n` real roots, counted with multiplicity. -/
theorem card_roots_monic_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic μ n).roots.card = n := by
  rcases hn.lt_or_eq with hlt | heq
  · exact (roots_monic_spec_of_lt_encard hint (S := Set.univ) (by simp) hlt).1
  · have hfin := Set.finite_of_encard_eq_coe heq.symm
    have hncard : μ.support.ncard = n := by exact_mod_cast hfin.cast_ncard_eq.trans heq.symm
    rw [← hncard, roots_monic_eq_of_finite_support hint hfin, Finset.card_val,
      ← Set.ncard_eq_toFinset_card _ hfin]

/-- **Simplicity of the zeros.** For a measure with finite moments whose support has at least `n`
points, the real roots of `monic μ n` are simple. -/
theorem nodup_roots_monic_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic μ n).roots.Nodup := by
  rcases hn.lt_or_eq with hlt | heq
  · exact (roots_monic_spec_of_lt_encard hint (S := Set.univ) (by simp) hlt).2.1
  · have hfin := Set.finite_of_encard_eq_coe heq.symm
    have hncard : μ.support.ncard = n := by exact_mod_cast hfin.cast_ncard_eq.trans heq.symm
    rw [← hncard, roots_monic_eq_of_finite_support hint hfin]
    exact hfin.toFinset.nodup

/-- **Location of the zeros.** If `μ` has finite moments, its support has strictly more than `n`
points, and `μ` is concentrated on a set `S`, then every root of `monic μ n` has points of `S` on
both sides of it. With `S = μ.support`, the zeros lie strictly between the smallest and largest
points of the support. -/
theorem exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard {S : Set ℝ}
    (hS : ∀ᵐ x ∂μ, x ∈ S) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {x : ℝ}
    (hx : x ∈ (monic μ n).roots) : (∃ t ∈ S, t < x) ∧ ∃ t ∈ S, x < t :=
  (roots_monic_spec_of_lt_encard hint hS hn).2.2 x hx

/-- The sorted zeros of `monic μ n` for a measure with finite moments whose support has at least
`n` points: strictly increasing, roots, and giving the linear factorization of `monic μ n`. -/
private theorem zeros_spec_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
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

/-- For finite moments and `n ≤ |supp μ|`, the indexed zeros of `monic μ n` are strictly
increasing. -/
theorem zeros_strictMono_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    StrictMono (zeros μ n) :=
  (zeros_spec_of_le_encard hint hn).1

/-- For finite moments and `n ≤ |supp μ|`, `monic μ n` vanishes at each of its indexed zeros. -/
theorem eval_monic_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    (monic μ n).eval (zeros μ n i) = 0 :=
  (zeros_spec_of_le_encard hint hn).2.1 i

/-- For finite moments and `n ≤ |supp μ|`, every indexed zero belongs to the roots of
`monic μ n`. -/
theorem zeros_mem_roots_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    zeros μ n i ∈ (monic μ n).roots :=
  (mem_roots (monic_ne_zero μ n)).2 (eval_monic_zeros_of_le_encard hint hn i)

/-- For finite moments and `n ≤ |supp μ|`, `monic μ n` is the product of the linear factors at
its indexed zeros. -/
theorem monic_eq_prod_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  (zeros_spec_of_le_encard hint hn).2.2

/-- For finite moments and `n ≤ |supp μ|`, the roots of `monic μ n` are exactly the indexed zeros
`zeros μ n i`. -/
theorem mem_roots_monic_iff_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) {x : ℝ} :
    x ∈ (monic μ n).roots ↔ ∃ i, zeros μ n i = x := by
  rw [mem_roots (monic_ne_zero μ n), IsRoot.def, monic_eq_prod_zeros_of_le_encard hint hn]
  simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- If `μ` has finite moments and its support has exactly `n` points, then the range of
`zeros μ n` is `μ.support`. -/
theorem range_zeros_eq_support {n : ℕ} (hn : μ.support.encard = n) :
    Set.range (zeros μ n) = μ.support := by
  ext x
  rw [Set.mem_range, ← mem_roots_monic_iff_of_le_encard hint hn.ge,
    mem_roots_monic_iff_mem_support hint hn]

/-- If `μ` has finite moments, its support has strictly more than `n` points, and `μ` is
concentrated on `[a, b]`, then every zero of `monic μ n` lies in `(a, b)`. -/
theorem zeros_mem_Ioo_of_lt_encard {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) (i : Fin n) : zeros μ n i ∈ Set.Ioo a b := by
  obtain ⟨⟨t, ht, hlt⟩, ⟨t', ht', hgt⟩⟩ :=
    exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint hab hn
      (zeros_mem_roots_of_le_encard hint hn.le i)
  exact ⟨ht.1.trans_lt hlt, hgt.trans_le ht'.2⟩

/-- If `μ` has finite moments, its support has strictly more than `n` points, and `μ` is
concentrated on `[a, ∞)`, then every zero of `monic μ n` is greater than `a`. -/
theorem lt_zeros_of_lt_encard {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) (i : Fin n) : a < zeros μ n i := by
  obtain ⟨⟨t, ht, hlt⟩, -⟩ :=
    exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint (S := Set.Ici a) ha hn
      (zeros_mem_roots_of_le_encard hint hn.le i)
  exact (Set.mem_Ici.1 ht).trans_lt hlt

/-- If `μ` has finite moments, its support has strictly more than `n` points, and `μ` is
concentrated on one side of `y`, then `monic μ n` does not vanish at `y`. -/
theorem eval_monic_ne_zero_of_ae_le {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {y : ℝ}
    (hy : (∀ᵐ x ∂μ, x ≤ y) ∨ ∀ᵐ x ∂μ, y ≤ x) : (monic μ n).eval y ≠ 0 := by
  intro hroot
  have hmem : y ∈ (monic μ n).roots := (mem_roots (monic_ne_zero μ n)).2 hroot
  rcases hy with h | h
  · obtain ⟨-, t, ht, hlt⟩ :=
      exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint (S := Set.Iic y) h hn hmem
    exact hlt.not_ge ht
  · obtain ⟨⟨t, ht, hlt⟩, -⟩ :=
      exists_lt_and_exists_gt_of_mem_roots_monic_of_lt_encard hint (S := Set.Ici y) h hn hmem
    exact hlt.not_ge ht

end FiniteSupport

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
  zeros_mem_roots_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- A monic orthogonal polynomial is the product of the linear factors at its indexed zeros. -/
theorem monic_eq_prod_zeros (n : ℕ) : monic μ n = ∏ i, (X - C (zeros μ n i)) :=
  (hμ.zeros_spec n).2.2

/-- **The derivative alternates in sign at the zeros.** For an orthogonality measure `μ`, the
derivative of `monic μ n` at its `j`-th zero has the sign `(-1)^{n-1-j}`. -/
theorem neg_one_pow_mul_eval_derivative_monic_zeros_pos (n : ℕ) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j : ℕ) * (derivative (monic μ n)).eval (zeros μ n j) := by
  rw [hμ.monic_eq_prod_zeros, ← Lagrange.nodal]
  exact Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono (hμ.zeros_strictMono n) j

/-- The roots of `monic μ n` are exactly the indexed zeros `zeros μ n i`. -/
theorem mem_roots_monic_iff {n : ℕ} {x : ℝ} :
    x ∈ (monic μ n).roots ↔ ∃ i, zeros μ n i = x :=
  mem_roots_monic_iff_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **The zeros lie inside the interval of orthogonality.** If an orthogonality measure `μ` is
concentrated on `[a, b]`, every zero of `monic μ n` lies in `(a, b)` (DLMF §18.2(vi)). -/
theorem zeros_mem_Ioo {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) (i : Fin n) :
    zeros μ n i ∈ Set.Ioo a b :=
  zeros_mem_Ioo_of_lt_encard hμ.integrable_pow hab (by simp [hμ.encard_support]) i

/-- If an orthogonality measure `μ` is concentrated on `[a, ∞)`, every zero of `monic μ n` is
greater than `a`. -/
theorem lt_zeros {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ) (i : Fin n) : a < zeros μ n i :=
  lt_zeros_of_lt_encard hμ.integrable_pow ha (by simp [hμ.encard_support]) i

end IsOrthogonalityMeasure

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
