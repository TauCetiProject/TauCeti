/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Sym
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import TauCeti.Algebra.BigOperators.Perm

/-!
# Almost all labelled graphs are asymmetric

A graph is *asymmetric* when its only automorphism is the identity. This file shows that the
proportion of graphs on `Fin n` with a nontrivial automorphism tends to `0` (Erdős and Rényi).

For a permutation `σ` of a finite vertex type `V` with `n` elements, moving `m` points, the graphs
for which `σ` is an automorphism make up at most a fraction `2 ^ (-m (n - 3) / 6)` of all graphs.
Indeed, at least `m (n - 3) / 2` unordered pairs of distinct vertices are moved by `σ`, so there is
a set `Q` of at least `m (n - 3) / 6` such pairs disjoint from its image `σ Q`; a `σ`-invariant
graph is determined by its edges outside `σ Q`, and changing it arbitrarily on `σ Q` gives
`2 ^ #Q` distinct graphs. Summing over the permutations `σ ≠ 1` with
`∑ σ, x ^ #σ.supportFinset ≤ (1 + n x) ^ n` bounds the proportion of graphs with a nontrivial
automorphism by `(1 + n x) ^ n - 1` with `x = 2 ^ (-(n - 3) / 6)`, which tends to `0`.

## Main results

* `SimpleGraph.card_filter_forall_adj_perm_iff_le`: the number of graphs invariant under a
  permutation `σ` is at most `|SimpleGraph V| 2 ^ (-#σ.supportFinset (n - 3) / 6)`.
* `SimpleGraph.card_filter_exists_iso_ne_one_le`: the number of graphs on `V` with a nontrivial
  automorphism is at most `|SimpleGraph V| ((1 + n x) ^ n - 1)`, `x = 2 ^ (-(n - 3) / 6)`.
* `SimpleGraph.tendsto_card_nontrivialAut_div_card`: **almost all labelled graphs are
  asymmetric**: the proportion of graphs on `Fin n` with a nontrivial automorphism tends to `0`.

## References

* P. J. Cameron, *Automorphisms of graphs*, in L. W. Beineke and R. J. Wilson (eds.), *Topics in
  Algebraic Graph Theory*, Encyclopedia of Mathematics and its Applications 102, Cambridge
  University Press, 2004, Theorem 3.1, p. 140.
* P. Erdős and A. Rényi, *Asymmetric graphs*, Acta Math. Acad. Sci. Hungar. 14 (1963), 295–315.
-/

public section

open Finset Filter Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Equiv

open scoped Classical in
/-- If `Q` is a set of pairs of distinct vertices disjoint from its image under a permutation
`σ`, then the `σ`-invariant graphs, each modified arbitrarily on the image `σ Q`, give
`2 ^ #Q` times as many distinct graphs. -/
private theorem card_invariant_mul_two_pow_le (σ : Perm V) {Q : Finset (Sym2 V)}
    (hQ : ∀ e ∈ Q, ¬e.IsDiag) (hdisj : Disjoint Q (Q.image (Sym2.map σ))) :
    #{G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} * 2 ^ #Q ≤
      Fintype.card (SimpleGraph V) := by
  set τ := Sym2.map σ
  have hτ : Function.Injective τ := Sym2.map.injective σ.injective
  have hinv {G : SimpleGraph V} (hG : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) (e : Sym2 V) :
      τ e ∈ G.edgeSet ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ x y => simpa [τ] using hG x y
  let f : SimpleGraph V × Finset (Sym2 V) → SimpleGraph V := fun p ↦
    (p.1 \ fromEdgeSet ↑(Q.image τ)) ⊔ fromEdgeSet ↑(p.2.image τ)
  have hmem (p : SimpleGraph V × Finset (Sym2 V)) (hp : p.2 ⊆ Q) (e : Sym2 V) :
      e ∈ (f p).edgeSet ↔ if e ∈ Q.image τ then e ∈ p.2.image τ else e ∈ p.1.edgeSet := by
    have hnd : ¬e.IsDiag ∨ e ∉ Q.image τ := by
      by_cases he : e ∈ Q.image τ
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
        exact .inl ((Sym2.isDiag_map σ.injective).not.2 (hQ q hq))
      · exact .inr he
    have hsub : e ∈ p.2.image τ → e ∈ Q.image τ := fun h ↦ image_subset_image hp h
    simp only [f, edgeSet_sup, edgeSet_sdiff, edgeSet_fromEdgeSet, Set.mem_union, Set.mem_sdiff,
      mem_coe, Sym2.mem_diagSet]
    split_ifs with he <;> tauto
  rw [← card_univ, ← card_powerset, ← card_product]
  refine card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨G, S⟩ hGS ⟨G', S'⟩ hGS' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and,
    mem_powerset] at hGS hGS'
  have hE (e : Sym2 V) := (hmem _ hGS.2 e).symm.trans ((congrArg (e ∈ ·.edgeSet) h).to_iff.trans
    (hmem _ hGS'.2 e))
  have hG : G = G' := by
    refine edgeSet_inj.1 (Set.ext fun e ↦ ?_)
    by_cases he : e ∈ Q.image τ
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
      have hq' : q ∉ Q.image τ := Finset.disjoint_left.1 hdisj hq
      have := hE q
      rw [ite_eq_right hq', ite_eq_right hq'] at this
      rw [hinv hGS.1, hinv hGS'.1, this]
    · simpa [he] using hE e
  refine Prod.ext hG ?_
  ext q
  by_cases hq : q ∈ Q
  · have := hE (τ q)
    rw [ite_eq_left (mem_image_of_mem τ hq), ite_eq_left (mem_image_of_mem τ hq),
      hτ.mem_finset_image, hτ.mem_finset_image] at this
    exact this
  · exact iff_of_false (fun h ↦ hq (hGS.2 h)) fun h ↦ hq (hGS'.2 h)

/-- A permutation moving `m` points moves at least `m (n - 3) / 2` pairs of distinct vertices:
the pairs `s(x, y)` with `σ x ≠ x` and `y ∉ {x, σ x, σ⁻¹ x}`. -/
private theorem card_supportFinset_mul_le_card_moved (σ : Perm V) :
    #σ.supportFinset * (Fintype.card V - 3) ≤
      2 * #{e : Sym2 V | ¬e.IsDiag ∧ Sym2.map σ e ≠ e} := by
  set O := σ.supportFinset.sigma fun x ↦ ({y | y ≠ x ∧ y ≠ σ x ∧ σ y ≠ x} : Finset V)
  have hO : #σ.supportFinset * (Fintype.card V - 3) ≤ #O := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ ?_
    have h3 : #({x, σ x, σ.symm x} : Finset V) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have hsub : univ \ {x, σ x, σ.symm x} ⊆ ({y | y ≠ x ∧ y ≠ σ x ∧ σ y ≠ x} : Finset V) := by
      intro y hy
      simp only [Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hy
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hy.1, hy.2.1, fun h ↦ hy.2.2 (by rw [← h, symm_apply_apply])⟩
    have := card_le_card_sdiff_add_card (s := univ) (t := {x, σ x, σ.symm x})
    rw [card_univ] at this
    have := card_le_card hsub
    omega
  refine hO.trans ((card_le_mul_card_image (f := fun p : (_ : V) × V ↦ s(p.1, p.2)) O 2 ?_).trans
    (Nat.mul_le_mul_left 2 (card_le_card ?_)))
  · intro a _
    induction a using Sym2.ind with
    | _ u v =>
      refine (card_le_card (t := {⟨u, v⟩, ⟨v, u⟩}) ?_).trans (card_insert_le _ _)
      rintro ⟨x, y⟩ h
      simp only [mem_filter, Sym2.eq_iff] at h
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 he
    simp only [O, mem_sigma, Perm.mem_supportFinset_iff, mem_filter, mem_univ, true_and] at hxy
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.map_mk, ne_eq,
      Sym2.eq_iff, not_or, not_and]
    exact ⟨Ne.symm hxy.2.1, fun h ↦ absurd h hxy.1, fun h ↦ absurd h (Ne.symm hxy.2.2.1)⟩

/-- A permutation moving `m` points has a set `Q` of at least `m (n - 3) / 6` pairs of distinct
vertices disjoint from its image: a maximal such set covers, together with its images under `σ`
and `σ⁻¹`, all moved pairs of distinct vertices. -/
private theorem exists_disjoint_image_map (σ : Perm V) :
    ∃ Q : Finset (Sym2 V), (∀ e ∈ Q, ¬e.IsDiag) ∧ Disjoint Q (Q.image (Sym2.map σ)) ∧
      #σ.supportFinset * (Fintype.card V - 3) ≤ 6 * #Q := by
  set τ := Sym2.map σ
  set C := (univ : Finset (Finset (Sym2 V))).filter
    fun Q ↦ (∀ e ∈ Q, ¬e.IsDiag) ∧ Disjoint Q (Q.image τ)
  obtain ⟨Q, hQC, hmax⟩ := C.exists_max_image card ⟨∅, by simp [C]⟩
  simp only [C, mem_filter, mem_univ, true_and] at hQC hmax
  refine ⟨Q, hQC.1, hQC.2, (card_supportFinset_mul_le_card_moved σ).trans ?_⟩
  have hcov : ({e : Sym2 V | ¬e.IsDiag ∧ Sym2.map σ e ≠ e} : Finset _) ⊆
      Q ∪ Q.image τ ∪ Q.image (Sym2.map σ.symm) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨⟨heQ, heτ⟩, heτ'⟩ := h
    have hτe : τ e ∉ Q := fun h' ↦ heτ' (mem_image.2 ⟨τ e, h', by simp [τ, Sym2.map_map]⟩)
    have := hmax (insert e Q) ⟨fun e' he' ↦ ?_, ?_⟩
    · rw [card_insert_of_notMem heQ] at this
      omega
    · rcases mem_insert.1 he' with rfl | he'
      exacts [he.1, hQC.1 e' he']
    · simp only [image_insert, disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨he.2, hτe⟩, heτ, hQC.2⟩
  have := (card_le_card hcov).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) card_image_le))
  have := (card_image_le (s := Q) (f := τ))
  omega

open scoped Classical in
/-- The graphs for which a permutation `σ` moving `m` of the `n` vertices is an automorphism make
up at most a fraction `2 ^ (-m (n - 3) / 6)` of all graphs on `V`. For `n ≤ 3` the bound is the
trivial one. -/
theorem card_filter_forall_adj_perm_iff_le (σ : Perm V) :
    (#{G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} : ℝ) ≤
      Fintype.card (SimpleGraph V) *
        ((2 : ℝ) ^ (-(6 : ℝ)⁻¹)) ^ (#σ.supportFinset * (Fintype.card V - 3)) := by
  obtain ⟨Q, hQ, hdisj, hM⟩ := exists_disjoint_image_map σ
  have h : ((#{G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} * 2 ^ #Q : ℕ) : ℝ) ≤
      Fintype.card (SimpleGraph V) := by exact_mod_cast card_invariant_mul_two_pow_le σ hQ hdisj
  set r : ℝ := (2 : ℝ) ^ (-(6 : ℝ)⁻¹)
  have hr6 : r ^ 6 = 2⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg_one]
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  calc (#{G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} : ℝ)
      ≤ Fintype.card (SimpleGraph V) * (r ^ 6) ^ #Q := by
        rw [hr6, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast h
    _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hM) (by positivity)

variable (V) in
open scoped Classical in
/-- The graphs on a vertex type `V` with `n` elements that have a nontrivial automorphism make up
at most a fraction `(1 + n x) ^ n - 1` of all graphs on `V`, where `x = 2 ^ (-(n - 3) / 6)`. -/
theorem card_filter_exists_iso_ne_one_le :
    (#{G : SimpleGraph V | ∃ φ : G ≃g G, φ ≠ 1} : ℝ) ≤
      Fintype.card (SimpleGraph V) * ((1 + Fintype.card V *
        ((2 : ℝ) ^ (-(6 : ℝ)⁻¹)) ^ (Fintype.card V - 3)) ^ Fintype.card V - 1) := by
  set x : ℝ := ((2 : ℝ) ^ (-(6 : ℝ)⁻¹)) ^ (Fintype.card V - 3)
  have hx : 0 ≤ x := pow_nonneg (Real.rpow_nonneg zero_le_two _) _
  have hsub : ({G : SimpleGraph V | ∃ φ : G ≃g G, φ ≠ 1} : Finset _) ⊆
      (univ.erase (1 : Perm V)).biUnion
        fun σ ↦ {G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} := by
    intro G hG
    obtain ⟨φ, hφ⟩ := (mem_filter.1 hG).2
    refine mem_biUnion.2 ⟨φ.toEquiv, mem_erase.2 ⟨fun h ↦ hφ ?_, mem_univ _⟩,
      mem_filter.2 ⟨mem_univ _, fun x y ↦ φ.map_rel_iff⟩⟩
    exact RelIso.ext fun v ↦ by simpa using congrArg (· v) h
  calc (#{G : SimpleGraph V | ∃ φ : G ≃g G, φ ≠ 1} : ℝ)
      ≤ ∑ σ ∈ univ.erase (1 : Perm V),
          (#{G : SimpleGraph V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ σ ∈ univ.erase (1 : Perm V), Fintype.card (SimpleGraph V) * x ^ #σ.supportFinset := by
        refine sum_le_sum fun σ _ ↦ (card_filter_forall_adj_perm_iff_le σ).trans_eq ?_
        rw [mul_comm (#σ.supportFinset), pow_mul]
    _ ≤ _ := by
        rw [← mul_sum, sum_erase_eq_sub (mem_univ _), Perm.supportFinset_one, card_empty,
          pow_zero]
        gcongr
        exact Perm.sum_pow_card_supportFinset_le hx

open scoped Classical in
/-- **Almost all labelled graphs are asymmetric** (Erdős–Rényi): the proportion of graphs on
`Fin n` with a nontrivial automorphism tends to `0`. -/
theorem tendsto_card_nontrivialAut_div_card :
    Tendsto (fun n : ℕ ↦
      ((Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ ∃ φ : G ≃g G, φ ≠ 1).card : ℝ) /
        Fintype.card (SimpleGraph (Fin n))) atTop (𝓝 0) := by
  set r : ℝ := (2 : ℝ) ^ (-(6 : ℝ)⁻¹)
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (n * r ^ (n - 3))) - 1) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n * (r ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (by rwa [abs_of_pos hr0])).mul_const (r ^ 3)⁻¹
    have h' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (n * r ^ (n - 3))) atTop (𝓝 0) := by
      refine h.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only
      rw [Nat.add_sub_cancel_left, pow_add]
      field_simp
    simpa using ((Real.continuous_exp.tendsto 0).comp h').sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ by positivity) fun n ↦ ?_
  have hcard : (0 : ℝ) < Fintype.card (SimpleGraph (Fin n)) := by exact_mod_cast Fintype.card_pos
  have h := card_filter_exists_iso_ne_one_le (Fin n)
  rw [Fintype.card_fin] at h
  refine (div_le_iff₀' hcard).2 (h.trans (mul_le_mul_of_nonneg_left ?_ hcard.le))
  gcongr
  calc (1 + n * r ^ (n - 3)) ^ n ≤ Real.exp (n * r ^ (n - 3)) ^ n := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp (n * (n * r ^ (n - 3))) := by rw [← Real.exp_natCast_mul]

end SimpleGraph
