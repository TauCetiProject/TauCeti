/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Interlacing.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Count
import TauCeti.Data.Multiset.CountLE
import TauCeti.RingTheory.Polynomial.HasseWronskian

/-!
# Real-rooted convex combinations are commonly interlaced

Let `f` and `g` be real polynomials of one degree `n` whose leading coefficients have the same
sign. If every convex combination `t • f + (1 - t) • g`, `t ∈ [0, 1]`, splits over `ℝ`, then `f`
and `g` are commonly interlaced (`TauCeti.commonlyInterlaced_pair_of_forall_splits`): the
`(j + 2)`-nd largest root of either polynomial is at most the `(j + 1)`-st largest root of the
other. This is one direction of the characterisation of common interlacing of two polynomials by
real-rootedness of their convex combinations (Marcus–Spielman–Srivastava, Lemma 4.5, attributed
there to Dedieu, to Fell and to Chudnovsky–Seymour). It is the direction used to show that the
characteristic polynomials of signed adjacency matrices form an interlacing family, where the
convex combinations are real-rooted by real stability.

## Proof

Write `N_p(x)` for the number of roots of `p` greater than `x`, with multiplicity, and
`h_t = t • f + (1 - t) • g`. Every `h_t` with `t ∈ [0, 1]` has degree `n`, so its roots depend
continuously on `t`; since they are all real, `N_{h_t}(x)` does not change as `t` runs through a
connected set on which `x` is a root of no `h_t`
(`Polynomial.countP_roots_eq_of_isPreconnected_of_splits`).

Suppose the `(j + 2)`-nd largest root of `f` exceeds the `(j + 1)`-st largest root of `g`. If `f`
and `g` are proportional they have the same roots and this is impossible. Otherwise their
Wronskian `W = f g' - f' g` is not zero (`Polynomial.linearIndependent_pair_iff_wronskian_ne_zero`),
and there is a point `x₀` between the two roots that is a root of none of `f`, `g`, `W`. Then
`N_f(x₀) ≥ j + 2` and `N_g(x₀) ≤ j`. The value `h_t(x₀)` is affine in `t` and nonzero at both
ends. If it never vanishes on `[0, 1]`, then `N_f(x₀) = N_g(x₀)`. Otherwise it vanishes at a
single `t₀ ∈ (0, 1)`, and `x₀` is a simple root of `h_{t₀}`: a double root would make `W(x₀)`
vanish. Choose `c₁ < x₀ < c₂` such that `x₀` is the only root of `h_{t₀}` in `[c₁, c₂]`. For `t`
near `t₀` neither `c₁` nor `c₂` is a root of `h_t`, so `N_{h_t}(c₁)` and `N_{h_t}(c₂)` are
constant there, and they differ by the multiplicity `1` of `x₀`. Since
`N_{h_t}(c₂) ≤ N_{h_t}(x₀) ≤ N_{h_t}(c₁)`, the counts `N_{h_t}(x₀)` just before and just after
`t₀`, which are `N_g(x₀)` and `N_f(x₀)`, differ by at most one. Either way this contradicts
`N_f(x₀) - N_g(x₀) ≥ 2`.

## Main results

* `TauCeti.commonlyInterlaced_pair_of_forall_splits`: two real polynomials of one degree, with
  leading coefficients of the same sign, all of whose convex combinations split over `ℝ`, are
  commonly interlaced.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132, Lemma 4.5.
-/

public section

open Filter Polynomial Set Topology

namespace TauCeti

variable {f g : ℝ[X]}

/-- A convex combination of two reals of the same sign is nonzero. -/
private theorem convexComb_ne_zero {a b : ℝ} (hab : 0 < a * b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * a + (1 - t) * b ≠ 0 := by
  have hb2 : 0 < b * b := mul_self_pos.2 (right_ne_zero_of_mul hab.ne')
  have key : 0 < (t * a + (1 - t) * b) * b := by
    rcases ht.2.lt_or_eq with ht1 | rfl
    · nlinarith [mul_nonneg ht.1 hab.le, mul_pos (sub_pos.2 ht1) hb2]
    · nlinarith
  intro h
  rw [h, zero_mul] at key
  exact lt_irrefl 0 key

/-- A combination `t • f + (1 - t) • g` of two polynomials of degree `n` whose leading coefficients
do not cancel has degree `n`. -/
private theorem degree_smul_add_smul (hdeg : f.natDegree = g.natDegree) {t : ℝ}
    (ht : t * f.leadingCoeff + (1 - t) * g.leadingCoeff ≠ 0) :
    (t • f + (1 - t) • g).degree = f.natDegree := by
  refine degree_eq_of_le_of_coeff_ne_zero ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · exact (degree_smul_le _ _).trans degree_le_natDegree
  · exact (degree_smul_le _ _).trans (hdeg ▸ degree_le_natDegree)
  · rwa [coeff_add, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, smul_eq_mul, coeff_natDegree, hdeg, coeff_natDegree]

/-- Along a connected set of parameters `t ∈ [0, 1]` at which `c` is a root of no
`t • f + (1 - t) • g`, the number of roots greater than `c` is constant. -/
private theorem countP_lt_roots_smul_add_smul_eq (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (t • f + (1 - t) • g).Splits) {S : Set ℝ} (hS : IsPreconnected S)
    (hS01 : S ⊆ Icc 0 1) {c : ℝ} (hc : ∀ t ∈ S, (t • f + (1 - t) • g).eval c ≠ 0) {t t' : ℝ}
    (ht : t ∈ S) (ht' : t' ∈ S) :
    (t • f + (1 - t) • g).roots.countP (c < ·) = (t' • f + (1 - t') • g).roots.countP (c < ·) := by
  have key := countP_roots_eq_of_isPreconnected_of_splits (F := fun t => t • f + (1 - t) • g)
    (n := f.natDegree) (U := Ioi c) (V := Iio c) hS
    (fun _ _ i _ => by
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      fun_prop)
    (fun t ht => ((show Continuous fun y : ℝ => y * f.leadingCoeff + (1 - y) * g.leadingCoeff by
        fun_prop).continuousAt.eventually_ne (convexComb_ne_zero hlc (hS01 ht))).mono
      fun y hy => degree_smul_add_smul hdeg hy)
    (fun t ht => h t (hS01 ht))
    ⟨Ioi c, Iio c, isOpen_Ioi, isOpen_Iio, subset_rfl, subset_rfl,
      disjoint_left.2 fun _ h₁ h₂ => lt_asymm h₁ h₂⟩
    (fun t ht z hz => (lt_or_gt_of_ne fun hzc => hc t ht <| by
      rw [← hzc]
      exact isRoot_of_mem_roots hz).symm)
    ht ht'
  simpa only [mem_Ioi] using key

/-- If `x₀` is the only root of `p` in `[c₁, c₂]`, then `p` has as many roots greater than `c₁` as
roots greater than `c₂` together with the multiplicity of `x₀`. -/
private theorem countP_lt_roots_eq_add_rootMultiplicity {p : ℝ[X]} {c₁ x₀ c₂ : ℝ} (h₁ : c₁ < x₀)
    (h₂ : x₀ < c₂) (hp : ∀ r ∈ p.roots, r ∈ Icc c₁ c₂ → r = x₀) :
    p.roots.countP (c₁ < ·) = p.roots.countP (c₂ < ·) + p.rootMultiplicity x₀ := by
  classical
  -- no root lies in `(c₁, x₀)` or in `(x₀, c₂]`
  have hlow : p.roots.countP (c₁ < ·) = p.roots.countP (x₀ ≤ ·) :=
    Multiset.countP_congr rfl fun r hr => propext <| by grind [hp r hr]
  have hhigh : p.roots.countP (x₀ < ·) = p.roots.countP (c₂ < ·) :=
    Multiset.countP_congr rfl fun r hr => propext <| by grind [hp r hr]
  rw [hlow, Multiset.countP_ge_eq_count_add_countP_gt, hhigh, count_roots, add_comm]

/-- The number of roots of `p` greater than `c` does not increase with `c`. -/
private theorem countP_lt_roots_anti (p : ℝ[X]) {c c' : ℝ} (hc : c ≤ c') :
    p.roots.countP (c' < ·) ≤ p.roots.countP (c < ·) := by
  simp only [Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h => hc.trans_lt h)

/-- A point `x₀` has a closed interval `[c₁, c₂]` around it containing no other root of a nonzero
polynomial `p`. -/
private theorem exists_Icc_roots_eq {p : ℝ[X]} (hp : p ≠ 0) (x₀ : ℝ) :
    ∃ c₁ c₂, c₁ < x₀ ∧ x₀ < c₂ ∧ p.eval c₁ ≠ 0 ∧ p.eval c₂ ≠ 0 ∧
      ∀ r ∈ p.roots, r ∈ Icc c₁ c₂ → r = x₀ := by
  classical
  have hopen : ((p.roots.toFinset.erase x₀ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x₀ :=
    (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨c₁, c₂, -, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hopen
  obtain ⟨h₁, h₂⟩ := Icc_mem_nhds_iff.1 hnhds
  have hroot (r : ℝ) (hr : r ∈ p.roots) (hrI : r ∈ Icc c₁ c₂) : r = x₀ := by
    by_contra hrx
    exact hsub hrI (by simp [hrx, hr])
  exact ⟨c₁, c₂, h₁, h₂,
    fun h0 => h₁.ne (hroot _ ((mem_roots hp).2 h0) ⟨le_rfl, (h₁.trans h₂).le⟩),
    fun h0 => h₂.ne' (hroot _ ((mem_roots hp).2 h0) ⟨(h₁.trans h₂).le, le_rfl⟩), hroot⟩

/-- **The count at a crossing.** Suppose `x₀` is a root of `t • f + (1 - t) • g` for `t = t₀` in
`(0, 1)` and for no other `t ∈ [0, 1]`. Then `f` has at most as many roots greater than `x₀` as
`g`, plus the multiplicity of `x₀` as a root at `t₀`. -/
private theorem countP_lt_roots_le_add_rootMultiplicity (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (t • f + (1 - t) • g).Splits) {x₀ t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 1)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → (t • f + (1 - t) • g).eval x₀ ≠ 0) :
    f.roots.countP (x₀ < ·) ≤
      g.roots.countP (x₀ < ·) + (t₀ • f + (1 - t₀) • g).rootMultiplicity x₀ := by
  set H : ℝ → ℝ[X] := fun t => t • f + (1 - t) • g
  have hcount {S : Set ℝ} (hS : IsPreconnected S) (hS01 : S ⊆ Icc 0 1) {c : ℝ}
      (hc : ∀ t ∈ S, (H t).eval c ≠ 0) {t t' : ℝ} (ht : t ∈ S) (ht' : t' ∈ S) :
      (H t).roots.countP (c < ·) = (H t').roots.countP (c < ·) :=
    countP_lt_roots_smul_add_smul_eq hdeg hlc h hS hS01 hc ht ht'
  have hH0 : H t₀ ≠ 0 := fun h0 => by
    simpa [H, h0] using degree_smul_add_smul hdeg (convexComb_ne_zero hlc (Ioo_subset_Icc_self ht₀))
  -- an interval `[c₁, c₂]` around `x₀` in which `x₀` is the only root of `H t₀`
  obtain ⟨c₁, c₂, h₁, h₂, hc₁, hc₂, hroots⟩ := exists_Icc_roots_eq hH0 x₀
  -- an interval `[a, b]` around `t₀` on which neither `c₁` nor `c₂` is a root of `H t`
  have hcont (c : ℝ) : Continuous fun t => (H t).eval c := by
    simp only [H, eval_add, eval_smul, smul_eq_mul]
    fun_prop
  obtain ⟨a, b, hmem, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((((hcont c₁).continuousAt.eventually_ne hc₁).and
      ((hcont c₂).continuousAt.eventually_ne hc₂)).and (Ioo_mem_nhds ht₀.1 ht₀.2))
  obtain ⟨ha, hb⟩ := Icc_mem_nhds_iff.1 hnhds
  have hab : Icc a b ⊆ Icc 0 1 := fun t ht => Ioo_subset_Icc_self (hsub ht).2
  have hc (t : ℝ) (ht : t ∈ Icc a b) : (H t).eval c₁ ≠ 0 ∧ (H t).eval c₂ ≠ 0 := (hsub ht).1
  -- `f` and `g` are the ends of the two halves `(t₀, 1]` and `[0, t₀)`
  have hf : f.roots.countP (x₀ < ·) = (H b).roots.countP (x₀ < ·) := by
    have hsub : Ioc t₀ 1 ⊆ Icc 0 1 := fun t ht => ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
    simpa [H] using hcount isPreconnected_Ioc hsub (fun t ht => hφ t (hsub ht) ht.1.ne')
      (right_mem_Ioc.2 ht₀.2) ⟨hb, (hab ⟨ha.le.trans hb.le, le_rfl⟩).2⟩
  have hg : g.roots.countP (x₀ < ·) = (H a).roots.countP (x₀ < ·) := by
    have hsub : Ico 0 t₀ ⊆ Icc 0 1 := fun t ht => ⟨ht.1, ht.2.le.trans ht₀.2.le⟩
    simpa [H] using hcount isPreconnected_Ico hsub (fun t ht => hφ t (hsub ht) ht.2.ne)
      (left_mem_Ico.2 ht₀.1) ⟨(hab ⟨le_rfl, ha.le.trans hb.le⟩).1, ha⟩
  -- compare the counts above `x₀` with those above `c₁` and `c₂`, which are constant on `[a, b]`
  calc f.roots.countP (x₀ < ·) ≤ (H b).roots.countP (c₁ < ·) :=
        hf ▸ countP_lt_roots_anti _ h₁.le
    _ = (H t₀).roots.countP (c₁ < ·) :=
        hcount isPreconnected_Icc hab (fun t ht => (hc t ht).1) (right_mem_Icc.2 (ha.trans hb).le)
          hmem
    _ = (H t₀).roots.countP (c₂ < ·) + (H t₀).rootMultiplicity x₀ :=
        countP_lt_roots_eq_add_rootMultiplicity h₁ h₂ hroots
    _ = (H a).roots.countP (c₂ < ·) + (H t₀).rootMultiplicity x₀ := by
        rw [hcount isPreconnected_Icc hab (fun t ht => (hc t ht).2) hmem
          (left_mem_Icc.2 (ha.trans hb).le)]
    _ ≤ g.roots.countP (x₀ < ·) + (H t₀).rootMultiplicity x₀ :=
        Nat.add_le_add_right (hg ▸ countP_lt_roots_anti _ h₂.le) _

/-- At a point `x₀` that is not a root of the Wronskian `W(f, g)`, the point `x₀` is at most a
simple root of each `t • f + (1 - t) • g` with `t ≠ 0`. -/
private theorem rootMultiplicity_smul_add_smul_le_one {x₀ t : ℝ} (ht : t ≠ 0)
    (hW : (wronskian f g).eval x₀ ≠ 0) (hne : t • f + (1 - t) • g ≠ 0) :
    (t • f + (1 - t) • g).rootMultiplicity x₀ ≤ 1 := by
  by_contra! h2
  obtain ⟨h₀, h₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 h2
  simp only [IsRoot, derivative_add, derivative_smul, eval_add, eval_smul, smul_eq_mul] at h₀ h₁
  refine hW ((mul_eq_zero.1 ?_).resolve_left ht)
  rw [wronskian, eval_sub, eval_mul, eval_mul]
  linear_combination (eval x₀ (derivative g)) * h₀ - (eval x₀ g) * h₁

/-- **Counts on the two sides.** At a point `x₀` that is a root of none of `f`, `g` and `W(f, g)`,
the polynomial `f` has at most one more root greater than `x₀` than `g`. -/
private theorem countP_lt_roots_le_add_one (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (t • f + (1 - t) • g).Splits) {x₀ : ℝ} (hfx : f.eval x₀ ≠ 0)
    (hgx : g.eval x₀ ≠ 0) (hWx : (wronskian f g).eval x₀ ≠ 0) :
    f.roots.countP (x₀ < ·) ≤ g.roots.countP (x₀ < ·) + 1 := by
  by_cases hcross : ∃ t₀ ∈ Icc (0 : ℝ) 1, (t₀ • f + (1 - t₀) • g).eval x₀ = 0
  · -- `x₀` is a root of exactly one combination, and a simple one
    obtain ⟨t₀, ht₀, hφ⟩ := hcross
    simp only [eval_add, eval_smul, smul_eq_mul] at hφ
    have ht₀0 : t₀ ≠ 0 := by rintro rfl; simp [hgx] at hφ
    have ht₀1 : t₀ ≠ 1 := by rintro rfl; simp [hfx] at hφ
    have hfg : f.eval x₀ ≠ g.eval x₀ := fun he => hgx (by rw [he] at hφ; linarith)
    have hφ' (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (ht : t ≠ t₀) :
        (t • f + (1 - t) • g).eval x₀ ≠ 0 := by
      simp only [eval_add, eval_smul, smul_eq_mul]
      intro h0
      exact mul_ne_zero (sub_ne_zero.2 ht) (sub_ne_zero.2 hfg) (by linear_combination h0 - hφ)
    have hne : t₀ • f + (1 - t₀) • g ≠ 0 := fun h0 => by
      simpa [h0] using degree_smul_add_smul hdeg (convexComb_ne_zero hlc ht₀)
    have := countP_lt_roots_le_add_rootMultiplicity hdeg hlc h
      ⟨ht₀.1.lt_of_ne' ht₀0, ht₀.2.lt_of_ne ht₀1⟩ hφ'
    have := rootMultiplicity_smul_add_smul_le_one ht₀0 hWx hne
    omega
  · -- `x₀` is a root of no combination, so `f` and `g` have as many roots above it
    push Not at hcross
    have := countP_lt_roots_smul_add_smul_eq hdeg hlc h isPreconnected_Icc subset_rfl hcross
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [zero_smul, sub_zero, one_smul, zero_add, sub_self, add_zero] at this
    omega

/-- The core inequality: if every convex combination of `f` and `g` splits, the `(j + 2)`-nd
largest root of `f` is at most the `(j + 1)`-st largest root of `g`. -/
private theorem sortedRoots_getD_succ_le_of_forall_splits (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (t • f + (1 - t) • g).Splits) {j : ℕ} (hj : j + 1 < f.natDegree) :
    f.sortedRoots.getD (j + 1) 0 ≤ g.sortedRoots.getD j 0 := by
  by_contra! hlt
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.1 (left_ne_zero_of_mul hlc.ne')
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.1 (right_ne_zero_of_mul hlc.ne')
  have hjf : j + 1 < f.roots.card := by
    rwa [splits_iff_card_roots.1 (by simpa using h 1 (right_mem_Icc.2 zero_le_one))]
  have hjg : j < g.roots.card := by
    rw [splits_iff_card_roots.1 (by simpa using h 0 (left_mem_Icc.2 zero_le_one)), ← hdeg]
    omega
  -- proportional polynomials have the same roots
  by_cases hW : wronskian f g = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c • f = g := by
      by_contra! hne
      exact linearIndependent_pair_iff_wronskian_ne_zero.1
        ((LinearIndependent.pair_iff' hf0).2 hne) hW
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hg0 (by rw [← hc, zero_smul])
    have hfg : f.sortedRoots = g.sortedRoots := sortedRoots_eq_iff.2
      ⟨pairwise_sortedRoots g, by rw [coe_sortedRoots, ← hc, roots_smul_of_ne_zero _ hc0]⟩
    exact hlt.not_ge (hfg ▸ sortedRoots_getD_succ_le_getD (by rwa [length_sortedRoots]))
  -- a point `x₀` between the two roots that is a root of none of `f`, `g`, `W(f, g)`
  have hP : f * g * wronskian f g ≠ 0 := mul_ne_zero (mul_ne_zero hf0 hg0) hW
  obtain ⟨x₀, hx₀, hx₀P⟩ :=
    (Ioo_infinite hlt).exists_notMem_finset (f * g * wronskian f g).roots.toFinset
  have hx₀' : (f * g * wronskian f g).eval x₀ ≠ 0 := fun h0 =>
    hx₀P (Multiset.mem_toFinset.2 ((mem_roots hP).2 h0))
  simp only [eval_mul, ne_eq, mul_eq_zero, not_or] at hx₀'
  obtain ⟨⟨hfx, hgx⟩, hWx⟩ := hx₀'
  -- `f` has at least `j + 2` roots above `x₀`, and `g` at most `j`
  have hNf := (lt_countP_roots_iff_le_sortedRoots_getD hjf x₀).2 hx₀.2.le
  have hNg := (lt_countP_roots_iff_le_sortedRoots_getD hjg x₀).not.2 hx₀.1.not_ge
  rw [Multiset.countP_ge_eq_count_add_countP_gt, count_roots, rootMultiplicity_eq_zero hfx,
    zero_add] at hNf
  rw [Multiset.countP_ge_eq_count_add_countP_gt, count_roots, rootMultiplicity_eq_zero hgx,
    zero_add] at hNg
  have := countP_lt_roots_le_add_one hdeg hlc h hfx hgx hWx
  omega

/-- **Real-rooted convex combinations are commonly interlaced** (one direction of
Marcus–Spielman–Srivastava, Lemma 4.5). Let `f` and `g` be real polynomials of the same degree
whose leading coefficients have the same sign. If `t • f + (1 - t) • g` splits over `ℝ` for every
`t ∈ [0, 1]`, then `f` and `g` are commonly interlaced. -/
theorem commonlyInterlaced_pair_of_forall_splits (hdeg : f.natDegree = g.natDegree)
    (hlc : 0 < f.leadingCoeff * g.leadingCoeff)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (t • f + (1 - t) • g).Splits) : CommonlyInterlaced ![f, g] := by
  have h' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t • g + (1 - t) • f).Splits := by
    have := h (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    rwa [sub_sub_cancel, add_comm] at this
  have hfs : f.Splits := by simpa using h 1 (right_mem_Icc.2 zero_le_one)
  have hgs : g.Splits := by simpa using h 0 (left_mem_Icc.2 zero_le_one)
  refine commonlyInterlaced_iff.2 ⟨fun i => by fin_cases i <;> assumption, fun i i' j hj => ?_⟩
  fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hj ⊢
  · exact sortedRoots_getD_succ_le_getD (by rwa [length_sortedRoots, splits_iff_card_roots.1 hfs])
  · exact sortedRoots_getD_succ_le_of_forall_splits hdeg hlc h hj
  · exact sortedRoots_getD_succ_le_of_forall_splits hdeg.symm (by rwa [mul_comm]) h' hj
  · exact sortedRoots_getD_succ_le_getD (by rwa [length_sortedRoots, splits_iff_card_roots.1 hgs])

end TauCeti
