/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Small sets dominating almost all vertices of a dense graph

Let `H` be a graph on at most `N` vertices in which every vertex is adjacent to at least `N / 6`
others. A set of about `3.1 * √(log N)` random vertices has, with high probability, a neighbour of
all but a proportion `exp (-√(log N) / 3)` of the vertices, is contained in none of a moderate
number of given small sets, and induces at most six connected components. This is a lemma of Alon,
Krivelevich and Sudakov, who use such sets as the branch sets of large complete minors: the given
small sets are the sets of vertices without a neighbour in an earlier branch set.

The vertices are chosen independently and uniformly, with repetition. The probabilities are
written as sums over all families of `k` vertices, which factor as `k`-th powers. Each vertex of the
family is equal or adjacent to more than a seventh of the family, counted with repetition, and
this is why there are at most six components.

## Main results

* `SimpleGraph.sum_card_forall_not_adj`: the expected number of vertices without a neighbour in a
  random family.
* `SimpleGraph.sum_pow_card_adj`: the moment generating function of the number of neighbours of one
  member of a random family in that family.
* `SimpleGraph.eventually_exists_finset_card_forall_not_adj_le`: the lemma of Alon, Krivelevich and
  Sudakov.

## References

* N. Alon, M. Krivelevich and B. Sudakov, *Complete minors and average degree: a short proof*,
  J. Graph Theory 103 (2023), 599-602, <https://arxiv.org/abs/2202.08530>, Lemma 2.
-/

public section

open Finset Filter Real
open scoped Topology

namespace SimpleGraph

/-- The numerical estimate behind the lemma, with `r = √(log N)`: for about `3.1 * r` independent
uniform vertices, the bounds for the probabilities of the three ways to fail add up to less than
one. -/
private theorem eventually_exists_sum_lt_one :
    ∀ᶠ r : ℝ in atTop, ∃ n : ℕ, (n + 1 : ℝ) ≤ 3.1 * r ∧
      (5 / 6 : ℝ) ^ (n + 1) * exp (r / 3) + exp (r ^ 2) * (6 * exp (-r / 3)) ^ (n + 1) +
        (n + 1) * (2 * 0.998 ^ n) < 1 := by
  have h₁ : Tendsto (fun r : ℝ ↦ exp (1 / 6 - 11 / 60 * r)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp <| tendsto_atBot_add_const_left _ _ <|
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h₂ : Tendsto (fun r : ℝ ↦ exp (-r)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h₃ : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (2 * 0.998 ^ n)) atTop (𝓝 0) := by
    have h := ((tendsto_self_mul_const_pow_of_lt_one (r := 0.998) (by norm_num)
      (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (0.998 : ℝ)) (by norm_num)
      (by norm_num))).const_mul 2
    simp only [add_zero, mul_zero] at h
    exact h.congr fun n ↦ by ring
  have hn : Tendsto (fun r : ℝ ↦ ⌊3.1 * r⌋₊ - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp <| tendsto_nat_floor_atTop.comp <|
      tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 600,
    h₁.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num),
    h₂.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num),
    (h₃.comp hn).eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num)] with r hr h₁ h₂ h₃
  have hk : 1 ≤ ⌊3.1 * r⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hle := Nat.floor_le (show 0 ≤ 3.1 * r by linarith)
  have hlt := Nat.lt_floor_add_one (3.1 * r)
  obtain ⟨n, hn⟩ : ∃ n, ⌊3.1 * r⌋₊ = n + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  simp only [Function.comp_apply, hn, Nat.add_sub_cancel] at h₃
  rw [hn] at hle hlt
  push_cast at hle hlt
  refine ⟨n, hle, ?_⟩
  have h₄ : (5 / 6 : ℝ) ^ (n + 1) * exp (r / 3) ≤ exp (1 / 6 - 11 / 60 * r) := by
    have h56 : (5 / 6 : ℝ) ≤ exp (-(1 / 6)) := by
      linarith [one_sub_le_exp_neg (1 / 6 : ℝ)]
    calc _ ≤ exp (-(1 / 6)) ^ (n + 1) * exp (r / 3) := by gcongr
      _ = exp ((n + 1) * -(1 / 6) + r / 3) := by rw [← exp_natCast_mul, ← exp_add]; push_cast; rfl
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h₅ : exp (r ^ 2) * (6 * exp (-r / 3)) ^ (n + 1) ≤ exp (-r) := by
    have h6 : (6 : ℝ) ≤ exp 5 := by linarith [add_one_le_exp (5 : ℝ)]
    calc _ ≤ exp (r ^ 2) * (exp 5 * exp (-r / 3)) ^ (n + 1) := by gcongr
      _ = exp (r ^ 2 + (n + 1) * (5 - r / 3)) := by
        rw [← exp_add, ← exp_natCast_mul, ← exp_add]; push_cast; ring_nf
      _ ≤ _ := exp_le_exp.mpr (by nlinarith)
  linarith

variable {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

variable (H) in
/-- The total, over all families `u` of `k` vertices, of the number of vertices without a neighbour
in `u`. Dividing by the number of families gives the expected number of such vertices for a family
of independent uniform vertices. -/
theorem sum_card_forall_not_adj (k : ℕ) :
    ∑ u : Fin k → V, #{x | ∀ i, ¬H.Adj x (u i)} = ∑ x, (Fintype.card V - H.degree x) ^ k := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, ← card_compl, ← Fintype.card_piFinset_const,
    ← card_filter]
  congr 1
  ext u
  simp

variable (H) in
/-- The sum, over all families `u` of `n + 1` vertices, of `q` to the number of indices `j` for
which `u j` is a neighbour of `u i`. This is the moment generating function of that number for a
family of independent uniform vertices, up to normalization. -/
theorem sum_pow_card_adj {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n + 1)) :
    ∑ u : Fin (n + 1) → V, q ^ #{j | H.Adj (u i) (u j)} =
      ∑ x, (Fintype.card V - (1 - q) * H.degree x) ^ n := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ ↦ V) i).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx : (Fintype.card V : R) - (1 - q) * H.degree x = ∑ y, if H.Adj x y then q else 1 := by
    rw [← card_neighborFinset_eq_degree, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← neighborFinset_eq_filter, filter_not, ← neighborFinset_eq_filter, ← compl_eq_univ_sdiff,
      card_compl, Nat.cast_sub (card_le_univ _)]
    ring
  rw [hx, Fintype.sum_pow]
  refine sum_congr rfl fun w _ ↦ ?_
  have hq (p : Fin (n + 1) → Prop) [DecidablePred p] :
      q ^ #{j | p j} = ∏ j, if p j then q else 1 := by simp [prod_ite]
  rw [hq, Fin.prod_univ_succAbove _ i]
  simp

/-- If every vertex is adjacent to at least a sixth of all vertices, then the expected number of
vertices without a neighbour in a random family of `k` vertices is at most `(5 / 6) ^ k` times the
number of vertices. -/
private theorem sum_card_forall_not_adj_le (hdeg : ∀ x, Fintype.card V ≤ 6 * H.degree x) (k : ℕ) :
    ∑ u : Fin k → V, (#{x | ∀ i, ¬H.Adj x (u i)} : ℝ) ≤
      Fintype.card V * (5 / 6 : ℝ) ^ k * (Fintype.card V : ℝ) ^ k := by
  rw [← Nat.cast_sum, sum_card_forall_not_adj, Nat.cast_sum, mul_assoc, ← mul_pow,
    ← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ ↦ ?_
  rw [card_univ, Nat.cast_pow, Nat.cast_sub (H.degree_lt_card_verts x).le]
  have hx : (Fintype.card V : ℝ) ≤ 6 * H.degree x := by exact_mod_cast hdeg x
  have hx' : (H.degree x : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (H.degree_lt_card_verts x).le
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- If every vertex is adjacent to at least a sixth of all vertices, then few families `u` of
`n + 1` vertices have at most a seventh of their indices at `i` and at the neighbours of `u i`. This
is Markov's inequality for the moment generating function at `q = 0.977 ^ 7`, where
`1 - (1 - q) / 6 ≤ 0.998 * 0.977`. -/
private theorem card_filter_le_two_mul (hdeg : ∀ x, Fintype.card V ≤ 6 * H.degree x) {n : ℕ}
    (i : Fin (n + 1)) :
    (#{u : Fin (n + 1) → V | 7 * (#{j | H.Adj (u i) (u j)} + 1) ≤ n + 1} : ℝ) ≤
      2 * (0.998 : ℝ) ^ n * (Fintype.card V : ℝ) ^ (n + 1) := by
  set v : ℝ := (Fintype.card V : ℝ) with hvdef
  have hq : (0 : ℝ) < 0.977 := by norm_num
  have h1 : (#{u : Fin (n + 1) → V | 7 * (#{j | H.Adj (u i) (u j)} + 1) ≤ n + 1} : ℝ) *
      0.977 ^ (n + 1) ≤ v * (0.998 * 0.977 * v) ^ n := calc
    _ ≤ ∑ u : Fin (n + 1) → V, ((0.977 : ℝ) ^ 7) ^ #{j | H.Adj (u i) (u j)} := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun u _ ↦ ?_
      split_ifs with hu
      · rw [← pow_mul]
        exact pow_le_pow_of_le_one hq.le (by norm_num) (by lia)
      · positivity
    _ = ∑ x, (v - (1 - 0.977 ^ 7) * H.degree x) ^ n := sum_pow_card_adj H _ i
    _ ≤ ∑ _x : V, (0.998 * 0.977 * v) ^ n := by
      refine sum_le_sum fun x _ ↦ ?_
      have hx : v ≤ 6 * H.degree x := by rw [hvdef]; exact_mod_cast hdeg x
      have hx' : (H.degree x : ℝ) ≤ v := by
        rw [hvdef]; exact_mod_cast (H.degree_lt_card_verts x).le
      refine pow_le_pow_left₀ ?_ ?_ n <;> norm_num <;> linarith [(H.degree x).cast_nonneg (α := ℝ)]
    _ = v * (0.998 * 0.977 * v) ^ n := by simp [v]
  have h2 : v * (0.998 * 0.977 * v) ^ n = 0.998 ^ n * v ^ (n + 1) * 0.977 ^ n := by
    rw [mul_pow, mul_pow]; ring
  rw [h2, pow_succ (0.977 : ℝ), ← mul_assoc, mul_right_comm] at h1
  have h3 := le_of_mul_le_mul_right h1 (pow_pos hq n)
  linarith [show 0 ≤ (0.998 : ℝ) ^ n * v ^ (n + 1) by positivity]

/-- The union bound: if the three failure probabilities add up to less than one, then some family of
`n + 1` vertices has a neighbour of all but at most `D` vertices, lies in no member of `𝒜`, and has
more than a seventh of its indices at `i` and at the neighbours of `u i`, for every index `i`. -/
private theorem exists_family [Nonempty V] (hdeg : ∀ x, Fintype.card V ≤ 6 * H.degree x)
    (𝒜 : Finset (Finset V)) {D : ℝ} (hD : 0 < D) {n : ℕ}
    (h : Fintype.card V * (5 / 6 : ℝ) ^ (n + 1) / D +
      ∑ A ∈ 𝒜, (#A / Fintype.card V : ℝ) ^ (n + 1) + (n + 1) * (2 * 0.998 ^ n) < 1) :
    ∃ u : Fin (n + 1) → V, (#{x | ∀ i, ¬H.Adj x (u i)} : ℝ) ≤ D ∧ (∀ A ∈ 𝒜, ∃ i, u i ∉ A) ∧
      ∀ i, n + 1 < 7 * (#{j | H.Adj (u i) (u j)} + 1) := by
  classical
  set v : ℝ := (Fintype.card V : ℝ)
  have hv : 0 < v := Nat.cast_pos.mpr Fintype.card_pos
  let F₁ (u : Fin (n + 1) → V) : ℝ := #{x | ∀ i, ¬H.Adj x (u i)} / D
  let F₂ (u : Fin (n + 1) → V) : ℝ := ∑ A ∈ 𝒜, if ∀ i, u i ∈ A then 1 else 0
  let F₃ (u : Fin (n + 1) → V) : ℝ :=
    ∑ i, if 7 * (#{j | H.Adj (u i) (u j)} + 1) ≤ n + 1 then 1 else 0
  have h₁ : ∑ u, F₁ u ≤ v * (5 / 6 : ℝ) ^ (n + 1) / D * v ^ (n + 1) := by
    rw [← Finset.sum_div, div_mul_eq_mul_div]
    gcongr
    exact sum_card_forall_not_adj_le hdeg _
  have h₂ : ∑ u, F₂ u = (∑ A ∈ 𝒜, (#A / v) ^ (n + 1)) * v ^ (n + 1) := by
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← mul_pow, div_mul_cancel₀ _ hv.ne', sum_boole, ← Nat.cast_pow,
      ← Fintype.card_piFinset_const]
    congr 2
    ext u
    simp
  have h₃ : ∑ u, F₃ u ≤ (n + 1) * (2 * 0.998 ^ n) * v ^ (n + 1) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (2 * (0.998 : ℝ) ^ n * v ^ (n + 1)) fun i _ ↦ ?_).trans_eq ?_
    · rw [sum_boole]
      exact card_filter_le_two_mul hdeg i
    · simp [mul_assoc]
  obtain ⟨u, -, hu⟩ : ∃ u ∈ (univ : Finset (Fin (n + 1) → V)), F₁ u + F₂ u + F₃ u < 1 := by
    refine exists_lt_of_sum_lt ?_
    have hcard : ∑ _u : Fin (n + 1) → V, (1 : ℝ) = v ^ (n + 1) := by simp [v]
    rw [sum_add_distrib, sum_add_distrib, hcard]
    nlinarith [pow_pos hv (n + 1)]
  have hF₁ : 0 ≤ F₁ u := by positivity
  have hF₂ : 0 ≤ F₂ u := sum_nonneg fun _ _ ↦ by positivity
  have hF₃ : 0 ≤ F₃ u := sum_nonneg fun _ _ ↦ by positivity
  refine ⟨u, ?_, fun A hA ↦ ?_, fun i ↦ ?_⟩
  · exact ((div_lt_one hD).mp (by linarith)).le
  · by_contra! hAu
    have := single_le_sum (f := fun A ↦ if ∀ i, u i ∈ A then (1 : ℝ) else 0)
      (fun _ _ ↦ by positivity) hA
    rw [ite_eq_left hAu] at this
    exact (this.trans_lt (by linarith : F₂ u < 1)).false
  · by_contra! hi
    have := single_le_sum (f := fun i ↦
      if 7 * (#{j | H.Adj (u i) (u j)} + 1) ≤ n + 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ by positivity) (mem_univ i)
    rw [ite_eq_left hi] at this
    exact (this.trans_lt (by linarith : F₃ u < 1)).false

/-- **Small sets dominating almost all vertices** (Alon, Krivelevich and Sudakov, Lemma 2). For all
large `N`, let `H` be a graph with at least one and at most `N` vertices whose degrees are at least
`N / 6`, and let `𝒜` be a family of at most `N / √(log N)` sets of at most
`N * exp (-√(log N) / 3)` vertices. Then some nonempty set `B` of at most `3.1 * √(log N)` vertices
has a neighbour of all but at most `N * exp (-√(log N) / 3)` vertices, lies in no member of `𝒜`, and
induces at most six connected components. The threshold for `N` does not depend on `H` or `𝒜`. -/
theorem eventually_exists_finset_card_forall_not_adj_le :
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
      [DecidableRel H.Adj], Fintype.card V ≤ N → (∀ v, N / 6 ≤ H.degree v) →
      ∀ 𝒜 : Finset (Finset V), #𝒜 ≤ N / √(log N) →
      (∀ A ∈ 𝒜, #A ≤ N * exp (-√(log N) / 3)) →
      ∃ B : Finset V, B.Nonempty ∧ #B ≤ 3.1 * √(log N) ∧
        #{v | ∀ b ∈ B, ¬H.Adj v b} ≤ N * exp (-√(log N) / 3) ∧
        (∀ A ∈ 𝒜, ¬B ⊆ A) ∧
        Nat.card (H.induce (B : Set V)).ConnectedComponent ≤ 6 := by
  have hr : Tendsto (fun N ↦ √(log N)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [hr.eventually eventually_exists_sum_lt_one, hr.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with N hN hr hN1 V _ _ H _ hV hdeg 𝒜 h𝒜 hA
  classical
  have hlog : √(log N) ^ 2 = log N := sq_sqrt (log_nonneg hN1.le)
  set r := √(log N)
  obtain ⟨n, hn, hsum⟩ := hN
  have hv : N / 6 ≤ Fintype.card V := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact (hdeg x).trans (by exact_mod_cast (H.degree_lt_card_verts x).le)
  have hv0 : (0 : ℝ) < Fintype.card V := by linarith
  have hD : 0 < N * exp (-r / 3) := by positivity
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_family (H := H) (n := n)
    (fun x ↦ by exact_mod_cast (show (Fintype.card V : ℝ) ≤ 6 * H.degree x by linarith [hdeg x]))
    𝒜 hD <| by
    refine lt_of_le_of_lt ?_ hsum
    gcongr ?_ + ?_ + _
    · rw [div_le_iff₀ hD, show (5 / 6 : ℝ) ^ (n + 1) * exp (r / 3) * (N * exp (-r / 3)) =
        N * (5 / 6) ^ (n + 1) * exp (r / 3 + -r / 3) by rw [exp_add]; ring]
      simp only [neg_div, add_neg_cancel, exp_zero, mul_one]
      gcongr
    · rw [hlog, exp_log (by linarith)]
      calc _ ≤ ∑ _A ∈ 𝒜, (6 * exp (-r / 3)) ^ (n + 1) := by
            refine sum_le_sum fun A h ↦ pow_le_pow_left₀ (by positivity) ?_ _
            rw [div_le_iff₀ hv0]
            nlinarith [hA A h, exp_pos (-r / 3)]
        _ = #𝒜 * (6 * exp (-r / 3)) ^ (n + 1) := by simp
        _ ≤ _ := by
            gcongr
            exact h𝒜.trans (div_le_self (by linarith) hr)
  refine ⟨univ.image u, univ_nonempty.image u, ?_, ?_, fun A h hu ↦ ?_, ?_⟩
  · refine le_trans ?_ hn
    exact_mod_cast card_image_le.trans (by simp)
  · simpa using hu₁
  · obtain ⟨i, hi⟩ := hu₂ A h
    exact hi (hu (mem_image_of_mem u (mem_univ i)))
  · refine natCard_connectedComponent_le_of_forall_card_lt
      (u := fun i ↦ (⟨u i, by simp⟩ : ((univ.image u : Finset V) : Set V))) ?_ ?_
    · rintro ⟨x, hx⟩
      simpa using hx
    · simpa using hu₃

end SimpleGraph
