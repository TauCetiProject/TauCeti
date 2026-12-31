/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Fin.Interlacing
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.Multiset.Count.LE
import TauCeti.Topology.Algebra.Polynomial.Root.Isolated

/-!
# Commonly interlaced real polynomials

The real roots of a real polynomial `p`, counted with multiplicity and listed in nonincreasing
order, form the list `p.sortedRoots`; its entry of index `j` is the `(j + 1)`-st largest root.

The sorted roots of `q` interlace those of `p` (`TauCeti.Interlaces`) exactly when, for every
level `a`, the number of roots of `p` at least `a` lies between the number of roots of `q` at
least `a` and that number plus the difference of the root counts
(`Polynomial.interlaces_sortedRoots_iff`). The roots of a product are those of the factors
together, so multiplying `p` and `q` by a common factor `r` with `p * r` and `q * r` nonzero
changes neither the interlacing nor its failure
(`Polynomial.interlaces_sortedRoots_mul_right_iff`); no hypothesis on the roots of `r` is needed.
This is how interlacing passes between two polynomials and their multiples by a common
polynomial, for instance when both divide characteristic polynomials whose roots interlace by
Cauchy's theorem.

A family `f : ι → ℝ[X]` is *commonly interlaced* (`TauCeti.CommonlyInterlaced`) when every member
splits over `ℝ` and, for all members `f i`, `f i'` and every `j` with `j + 1 < natDegree (f i)`,
the `(j + 2)`-nd largest root of `f i` is at most the `(j + 1)`-st largest root of `f i'`. For
real-rooted polynomials of one degree `n`, this says that the largest roots of all members lie in
one interval, the second largest roots in the next interval below it, and so on. The degrees are
not required to agree; a root that `f i'` does not have is read as `0`. Marcus, Spielman
and Srivastava define common interlacing as the existence of one polynomial of degree `n - 1`
interlacing every member, and remark that for real-rooted polynomials of degree `n` this is the
condition used here.

The main result is their lemma on a single level of an interlacing family: if the members of a
nonempty finite commonly interlaced family have positive leading coefficients, then some member
has all its roots at most some root of the sum of the family. The member whose largest root is
smallest works: at that root every member is nonpositive, at the largest of the largest roots
every member is nonnegative, and the sum has a root in between by the intermediate value theorem.
Only the comparison of second largest roots with largest roots enters the proof.

## Main definitions

* `Polynomial.sortedRoots`: the real roots of a real polynomial in nonincreasing order.
* `TauCeti.CommonlyInterlaced`: a family of real-rooted polynomials with a common interlacing.

## Main results

* `Polynomial.sortedRoots_list_prod_X_sub_C`: the sorted roots of a product of linear factors.
* `Polynomial.sortedRoots_X_sq_sub_C`: the sorted roots of `X² - a` for `a ≥ 0` are `√a, -√a`.
* `Polynomial.Splits.aeval_eq_prod_sortedRoots_getD`: evaluate via the sorted roots.
* `Polynomial.lt_countP_roots_iff_le_sortedRoots_getD`: the sorted roots through root counts.
* `Polynomial.exists_Icc_forall_mem_roots_eq`: a point has a closed interval around it, with
  endpoints that are not roots, containing no other root of a nonzero polynomial.
* `Polynomial.countP_lt_roots_eq_add_rootMultiplicity`: across such an interval, the number of
  roots greater than a point drops by the multiplicity of the isolated root.
* `Polynomial.interlaces_sortedRoots_iff`: interlacing of sorted roots through root counts.
* `Polynomial.interlaces_sortedRoots_mul_right_iff`: interlacing of sorted roots is unchanged by
  a common factor `r` when `p * r` and `q * r` are nonzero.
* `TauCeti.exists_isRoot_le_of_commonlyInterlaced`: in a nonempty finite commonly interlaced
  family with positive leading coefficients, some member has every root at most some root of the
  sum of the family.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132, Definition 4.1 and
  Lemma 4.2.
-/

public section

open Finset

namespace Polynomial

/-- The real roots of a real polynomial, counted with multiplicity, in nonincreasing order: the
entry of index `j` is the `(j + 1)`-st largest root. The zero polynomial has no roots in Mathlib's
convention, so its list is empty. -/
noncomputable def sortedRoots (p : ℝ[X]) : List ℝ :=
  p.roots.sort (· ≥ ·)

variable {p : ℝ[X]} {x : ℝ}

/-- The sorted roots of `p` are its roots, as a multiset. -/
@[simp]
theorem coe_sortedRoots (p : ℝ[X]) : (p.sortedRoots : Multiset ℝ) = p.roots :=
  Multiset.sort_eq _ _

/-- The sorted roots of `p` are its roots. -/
@[simp]
theorem mem_sortedRoots : x ∈ p.sortedRoots ↔ x ∈ p.roots :=
  Multiset.mem_sort _

/-- `p.sortedRoots` lists every root of `p` as often as its multiplicity. -/
@[simp]
theorem length_sortedRoots (p : ℝ[X]) : p.sortedRoots.length = p.roots.card :=
  Multiset.length_sort _

/-- Evaluate a split real polynomial in a commutative real algebra by multiplying the linear
factors in nonincreasing order of their roots, with multiplicity. -/
theorem Splits.aeval_eq_prod_sortedRoots_getD {A : Type*} [CommRing A] [Algebra ℝ A]
    {f : ℝ[X]} (hf : f.Splits) (z : A) :
    aeval z f = algebraMap ℝ A f.leadingCoeff *
      ∏ j ∈ range f.natDegree, (z - algebraMap ℝ A (f.sortedRoots.getD j 0)) := by
  have hlen : f.sortedRoots.length = f.natDegree := by
    rw [length_sortedRoots, hf.natDegree_eq_card_roots]
  rw [aeval_def, hf.eval₂_eq_prod_roots, ← coe_sortedRoots]
  simp only [Multiset.map_coe, Multiset.prod_coe]
  rw [← Fin.prod_univ_fun_getElem, ← hlen, prod_range]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]

/-- The sorted roots of `p` are in nonincreasing order. -/
theorem pairwise_sortedRoots (p : ℝ[X]) : p.sortedRoots.Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- The sorted roots of `p` are the only nonincreasing list with the roots of `p` as its
multiset. -/
theorem sortedRoots_eq_iff {l : List ℝ} :
    p.sortedRoots = l ↔ l.Pairwise (· ≥ ·) ∧ (l : Multiset ℝ) = p.roots := by
  refine ⟨fun h ↦ h ▸ ⟨pairwise_sortedRoots p, coe_sortedRoots p⟩, fun ⟨hl, hlp⟩ ↦ ?_⟩
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab)
    (pairwise_sortedRoots p) hl ?_
  rw [← Multiset.coe_eq_coe, hlp, coe_sortedRoots]

/-- The product of the linear factors `X - a` over a nonincreasing list `l` of reals has sorted
roots `l`. -/
theorem sortedRoots_list_prod_X_sub_C {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) :
    (l.map fun a ↦ X - C a).prod.sortedRoots = l := by
  rw [sortedRoots_eq_iff, ← Multiset.prod_coe, ← Multiset.map_coe, roots_multiset_prod_X_sub_C]
  exact ⟨hl, rfl⟩

/-- `X² - a = (X - √a)(X - (-√a))` for a real number `a ≥ 0`. -/
theorem X_sq_sub_C_eq_mul_sqrt {a : ℝ} (ha : 0 ≤ a) :
    X ^ 2 - C a = (X - C √a) * (X - C (-√a)) := by
  have h : C √a * C √a = C a := by rw [← C_mul, Real.mul_self_sqrt ha]
  rw [C_neg]
  linear_combination h

/-- The sorted roots of `X² - a`, for a real number `a ≥ 0`, are `√a, -√a`. -/
theorem sortedRoots_X_sq_sub_C {a : ℝ} (ha : 0 ≤ a) :
    (X ^ 2 - C a).sortedRoots = [√a, -√a] := by
  rw [← sortedRoots_list_prod_X_sub_C (l := [√a, -√a]) (by simp [Real.sqrt_nonneg]),
    X_sq_sub_C_eq_mul_sqrt ha]
  simp

/-- Within range, each entry of `p.sortedRoots` is at most the one before it. -/
theorem sortedRoots_getD_succ_le_getD {j : ℕ} (hj : j + 1 < p.sortedRoots.length) :
    p.sortedRoots.getD (j + 1) 0 ≤ p.sortedRoots.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj), Option.getD_some]
  exact List.pairwise_iff_getElem.1 (pairwise_sortedRoots p) _ _ _ _ (Nat.lt_succ_self j)

/-- Every root of `p` is at most the head of `p.sortedRoots`, its largest root. -/
theorem le_sortedRoots_getD_zero (hx : x ∈ p.roots) : x ≤ p.sortedRoots.getD 0 0 := by
  rw [← mem_sortedRoots] at hx
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hx)
  have hp := pairwise_sortedRoots p
  rw [hal] at hx hp ⊢
  rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact List.rel_of_pairwise_cons hp hx

/-- A polynomial with a root has its largest root `p.sortedRoots.getD 0 0` among its roots. -/
theorem sortedRoots_getD_zero_mem_roots (hp : p.roots ≠ 0) : p.sortedRoots.getD 0 0 ∈ p.roots := by
  have hl : p.sortedRoots ≠ [] := fun h ↦ hp (by rw [← coe_sortedRoots, h, Multiset.coe_nil])
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hl
  rw [← mem_sortedRoots, hal]
  simp

/-- Once the largest root is removed, every remaining root of `p` is at most the second largest
root `p.sortedRoots.getD 1 0`. -/
theorem le_sortedRoots_getD_one_of_mem_erase (hx : x ∈ p.roots.erase (p.sortedRoots.getD 0 0)) :
    x ≤ p.sortedRoots.getD 1 0 := by
  rw [← coe_sortedRoots] at hx
  have hp := pairwise_sortedRoots p
  generalize p.sortedRoots = l at hx hp ⊢
  match l, hx, hp with
  | [], hx, _ => simp at hx
  | [a], hx, _ => simp at hx
  | a :: b :: l, hx, hp =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, Multiset.coe_erase, List.erase_cons_head,
      Multiset.mem_coe, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_rfl
    · exact List.rel_of_pairwise_cons (List.Pairwise.of_cons hp) hx

open TauCeti

/-- The number of entries of `p.sortedRoots` at least `a` is the number of roots of `p` at least
`a`, counted with multiplicity. -/
private theorem card_filter_le_get_sortedRoots (p : ℝ[X]) (a : ℝ) :
    #{i | a ≤ p.sortedRoots.get i} = p.roots.countP (a ≤ ·) := by
  rw [← coe_sortedRoots, Multiset.coe_countP, ← List.ofFn_get p.sortedRoots, List.countP_ofFn,
    List.ofFn_get]
  simp

/-- **Sorted roots through counts.** For an index `j` below the number of roots of `p`, more than
`j` roots of `p` are at least `a`, counted with multiplicity, exactly when the `(j + 1)`-st largest
root `p.sortedRoots.getD j 0` is at least `a`. -/
theorem lt_countP_roots_iff_le_sortedRoots_getD {j : ℕ} (hj : j < p.roots.card) (a : ℝ) :
    j < p.roots.countP (a ≤ ·) ↔ a ≤ p.sortedRoots.getD j 0 := by
  have hj' : j < p.sortedRoots.length := by rwa [length_sortedRoots]
  have hp : p.sortedRoots.Pairwise fun x y => decide (a ≤ y) → decide (a ≤ x) :=
    (pairwise_sortedRoots p).imp fun hxy hy => by simpa using (of_decide_eq_true hy).trans hxy
  rw [← coe_sortedRoots, Multiset.coe_countP, List.getD_eq_getElem _ _ hj',
    List.lt_countP_iff_getElem hp hj', decide_eq_true_iff]

/-- **An isolating interval.** A point `x₀` has a closed interval `[c₁, c₂]` around it whose
endpoints are not roots of a nonzero polynomial `p` and which contains no root of `p` other than
(possibly) `x₀`. -/
theorem exists_Icc_forall_mem_roots_eq (hp : p ≠ 0) (x₀ : ℝ) :
    ∃ c₁ c₂, c₁ < x₀ ∧ x₀ < c₂ ∧ p.eval c₁ ≠ 0 ∧ p.eval c₂ ≠ 0 ∧
      ∀ r ∈ p.roots, r ∈ Set.Icc c₁ c₂ → r = x₀ := by
  obtain ⟨c₁, c₂, -, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (eventually_aeval_eq_zero_imp_eq hp x₀)
  obtain ⟨h₁, h₂⟩ := Icc_mem_nhds_iff.1 hnhds
  have hroot (r : ℝ) (hr : r ∈ p.roots) (hrI : r ∈ Set.Icc c₁ c₂) : r = x₀ :=
    hsub hrI (by simpa [coe_aeval_eq_eval] using (mem_roots hp).1 hr)
  exact ⟨c₁, c₂, h₁, h₂,
    fun h0 => h₁.ne (hroot _ ((mem_roots hp).2 h0) ⟨le_rfl, (h₁.trans h₂).le⟩),
    fun h0 => h₂.ne' (hroot _ ((mem_roots hp).2 h0) ⟨(h₁.trans h₂).le, le_rfl⟩), hroot⟩

/-- **Counting across an isolated root.** If `x₀` is the only root of `p` in `[c₁, c₂]`, with
`c₁ < x₀ ≤ c₂`, then `p` has as many roots greater than `c₁` as roots greater than `c₂` together
with the multiplicity of `x₀`, counted with multiplicity. -/
theorem countP_lt_roots_eq_add_rootMultiplicity {c₁ x₀ c₂ : ℝ} (h₁ : c₁ < x₀) (h₂ : x₀ ≤ c₂)
    (hp : ∀ r ∈ p.roots, r ∈ Set.Icc c₁ c₂ → r = x₀) :
    p.roots.countP (c₁ < ·) = p.roots.countP (c₂ < ·) + p.rootMultiplicity x₀ := by
  classical
  -- no root lies in `(c₁, x₀)` or in `(x₀, c₂]`
  have hlow : p.roots.countP (c₁ < ·) = p.roots.countP (x₀ ≤ ·) :=
    Multiset.countP_congr rfl fun r hr => propext <| by grind [hp r hr]
  have hhigh : p.roots.countP (x₀ < ·) = p.roots.countP (c₂ < ·) :=
    Multiset.countP_congr rfl fun r hr => propext <| by grind [hp r hr]
  rw [hlow, Multiset.countP_ge_eq_count_add_countP_gt, hhigh, count_roots, add_comm]

/-- **Interlacing of roots through counts.** The sorted roots of `q` interlace those of `p` exactly
when `q` has at most as many roots as `p` and, for every `a`, the number of roots of `p` at least
`a` is at least the number of roots of `q` at least `a`, and exceeds it by at most the difference
of the numbers of roots. Roots are counted with multiplicity. -/
theorem interlaces_sortedRoots_iff {p q : ℝ[X]} :
    Interlaces q.sortedRoots.get p.sortedRoots.get ↔ q.roots.card ≤ p.roots.card ∧
      ∀ a : ℝ, q.roots.countP (a ≤ ·) ≤ p.roots.countP (a ≤ ·) ∧
        p.roots.countP (a ≤ ·) ≤ q.roots.countP (a ≤ ·) + (p.roots.card - q.roots.card) := by
  rw [interlaces_iff_card_le (pairwise_sortedRoots q).sortedGE.antitone_get
    (pairwise_sortedRoots p).sortedGE.antitone_get]
  simp only [card_filter_le_get_sortedRoots, length_sortedRoots]

/-- **Interlacing is unchanged by a common factor.** If `p * r` and `q * r` are nonzero, the
sorted roots of `q * r` interlace those of `p * r` exactly when the sorted roots of `q` interlace
those of `p`. The roots of `r` need not be real. -/
theorem interlaces_sortedRoots_mul_right_iff {p q r : ℝ[X]} (hp : p * r ≠ 0) (hq : q * r ≠ 0) :
    Interlaces (q * r).sortedRoots.get (p * r).sortedRoots.get ↔
      Interlaces q.sortedRoots.get p.sortedRoots.get := by
  simp only [interlaces_sortedRoots_iff, roots_mul hp, roots_mul hq, Multiset.countP_add,
    Multiset.card_add]
  exact and_congr (by omega) (forall_congr' fun a ↦ and_congr (by omega) (by omega))

end Polynomial

namespace TauCeti

open Polynomial

/-- A family of real polynomials is *commonly interlaced* when every member splits over `ℝ` and,
for all members `f i`, `f i'` and every `j` with `j + 1 < natDegree (f i)`, the `(j + 2)`-nd
largest root of `f i` is at most the `(j + 1)`-st largest root of `f i'`. For real-rooted
polynomials of one degree, this says that the `(j + 1)`-st largest roots of all members lie in
an interval that lies above the `(j + 2)`-nd largest roots of all members.

The degrees are not required to agree. When `f i'` has at most `j` roots, its missing `(j + 1)`-st
largest root is read as `0`, the default value in `List.getD`. The property is then not invariant
under translating the variable: the family consisting of `(X - c) ^ 3` and `X - c` is commonly
interlaced exactly when `c ≤ 0`. When all members have the same degree, no root is missing. -/
def CommonlyInterlaced {ι : Type*} (f : ι → ℝ[X]) : Prop :=
  (∀ i, (f i).Splits) ∧
    ∀ i i' (j : ℕ), j + 1 < (f i).natDegree →
      (f i).sortedRoots.getD (j + 1) 0 ≤ (f i').sortedRoots.getD j 0

variable {ι κ : Type*} {f : ι → ℝ[X]}

/-- The defining property of a commonly interlaced family. -/
theorem commonlyInterlaced_iff : CommonlyInterlaced f ↔ (∀ i, (f i).Splits) ∧
    ∀ i i' (j : ℕ), j + 1 < (f i).natDegree →
      (f i).sortedRoots.getD (j + 1) 0 ≤ (f i').sortedRoots.getD j 0 :=
  Iff.rfl

/-- Every member of a commonly interlaced family splits over `ℝ`. -/
theorem CommonlyInterlaced.splits (hf : CommonlyInterlaced f) (i : ι) : (f i).Splits :=
  hf.1 i

/-- In a commonly interlaced family, the `(j + 2)`-nd largest root of one member is at most the
`(j + 1)`-st largest root of every member, read as `0` when that member has at most `j` roots. -/
theorem CommonlyInterlaced.sortedRoots_getD_succ_le (hf : CommonlyInterlaced f) {j : ℕ}
    (i i' : ι) (hj : j + 1 < (f i).natDegree) :
    (f i).sortedRoots.getD (j + 1) 0 ≤ (f i').sortedRoots.getD j 0 :=
  hf.2 i i' j hj

/-- Common interlacing is preserved by reindexing, in particular by passing to a subfamily. -/
theorem CommonlyInterlaced.comp (hf : CommonlyInterlaced f) (e : κ → ι) :
    CommonlyInterlaced (f ∘ e) :=
  ⟨fun i ↦ hf.splits (e i), fun i i' _ hj ↦ hf.sortedRoots_getD_succ_le (e i) (e i') hj⟩

/-- A family with at most one member is commonly interlaced as soon as its members split: the
roots of a single polynomial interlace themselves. -/
theorem commonlyInterlaced_of_subsingleton [Subsingleton ι] (hf : ∀ i, (f i).Splits) :
    CommonlyInterlaced f := by
  refine ⟨hf, fun i i' j hj ↦ ?_⟩
  obtain rfl := Subsingleton.elim i i'
  exact sortedRoots_getD_succ_le_getD <| by
    rwa [length_sortedRoots, splits_iff_card_roots.1 (hf i)]

/-- **One level of an interlacing family** (Marcus–Spielman–Srivastava, Lemma 4.2). If the
members of a nonempty finite commonly interlaced family of real polynomials have positive leading
coefficients, then some member has every root at most some root of the sum of the family. -/
theorem exists_isRoot_le_of_commonlyInterlaced [Fintype ι] [Nonempty ι]
    (hf : CommonlyInterlaced f) (hlc : ∀ i, 0 < (f i).leadingCoeff) :
    ∃ i, ∀ x, (f i).IsRoot x → ∃ y, (∑ i', f i').IsRoot y ∧ x ≤ y := by
  have hne (i : ι) : f i ≠ 0 := leadingCoeff_ne_zero.1 (hlc i).ne'
  -- A member without roots satisfies the conclusion vacuously.
  by_cases h0 : ∃ i, (f i).roots = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, fun x hx ↦ by simpa [hi] using (mem_roots (hne i)).2 hx⟩
  push Not at h0
  -- Compare the largest roots `r i` of the members.
  let r (i : ι) : ℝ := (f i).sortedRoots.getD 0 0
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨i₁, -, hi₁⟩ := exists_max_image univ r univ_nonempty
  -- At the smallest largest root every member is nonpositive.
  have hneg : (∑ i, f i).eval (r i₀) ≤ 0 := by
    rw [eval_finsetSum]
    refine sum_nonpos fun i _ ↦ (hf.splits i).eval_nonpos_of_forall_mem_erase_le (hlc i).le
      (sortedRoots_getD_zero_mem_roots (h0 i)) (hi₀ i (mem_univ _)) fun y hy ↦ ?_
    -- A root besides the largest one makes the degree at least two.
    have hcard : 0 + 1 < (f i).natDegree := by
      have := Multiset.card_pos_iff_exists_mem.2 ⟨y, hy⟩
      rw [Multiset.card_erase_of_mem (sortedRoots_getD_zero_mem_roots (h0 i)),
        splits_iff_card_roots.1 (hf.splits i), Nat.pred_eq_sub_one] at this
      omega
    exact (le_sortedRoots_getD_one_of_mem_erase hy).trans
      (hf.sortedRoots_getD_succ_le i i₀ hcard)
  -- At the largest largest root every member is nonnegative.
  have hpos : 0 ≤ (∑ i, f i).eval (r i₁) := by
    rw [eval_finsetSum]
    exact sum_nonneg fun i _ ↦ zero_le_eval_of_roots_le_of_leadingCoeff_nonneg
      (fun y hy ↦ (le_sortedRoots_getD_zero ((mem_roots (hne i)).2 hy)).trans (hi₁ i (mem_univ _)))
      (hlc i).le
  obtain ⟨y, ⟨hy₀, -⟩, hy⟩ := intermediate_value_Icc (hi₁ i₀ (mem_univ _))
    (∑ i, f i).continuous.continuousOn ⟨hneg, hpos⟩
  exact ⟨i₀, fun x hx ↦ ⟨y, hy, (le_sortedRoots_getD_zero ((mem_roots (hne i₀)).2 hx)).trans hy₀⟩⟩

end TauCeti
