/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Diameter

/-!
# The abelian obstruction to expansion

Cayley graphs of commutative groups with connection sets of bounded size are not expanders.
In a commutative group the order of the steps of a walk does not matter, so the ball of radius
`D` in the Cayley graph of a symmetric set `S` of `d` elements consists of the products
`∏ s ^ c s` over `s ∈ S` with exponents `c s ≤ D`. A connected such graph of diameter `D`
therefore has at most `(D + 1) ^ d` vertices: its diameter is at least `|G| ^ (1 / d) - 1`, a
power of the number of vertices. A graph of bounded degree with isoperimetric constant at
least `ε > 0` has diameter logarithmic in the number of vertices, so it cannot be a large
abelian Cayley graph.

The statements are given for `SimpleGraph.mulCayley` on commutative groups and, through
`to_additive`, for `SimpleGraph.addCayley` on additive commutative groups.

## Main results

* `TauCeti.exists_list_prod_of_walk_mulCayley`: a walk in the Cayley graph of a symmetric
  set `S` multiplies by one element of `S` at every step, in any group.
* `TauCeti.degree_mulCayley_le`: the degrees of the Cayley graph of `S` are at most
  `|S ∪ S⁻¹|`, in any group.
* `TauCeti.card_le_diam_mulCayley_add_one_pow`: a connected Cayley graph of a finite commutative
  group with a symmetric connection set of `d` elements and diameter `D` has at most
  `(D + 1) ^ d` vertices.
* `TauCeti.diam_mulCayley_ge`, `TauCeti.diam_addCayley_ge`: its diameter is at least
  `|G| ^ (1 / d) - 1`.
* `TauCeti.card_le_of_le_isoperimetricConstant_mulCayley`: if the Cayley graph of a finite
  commutative group `G` with a connection set of at most `k` elements has isoperimetric constant
  at least `ε > 0`, then `|G| ≤ (2 log |G| / log (1 + ε / (2 k)) + 1) ^ (2 k)`.
* `TauCeti.exists_forall_isoperimetricConstant_mulCayley_lt`,
  `TauCeti.exists_forall_isoperimetricConstant_addCayley_lt`: for every `k` and `ε > 0`, every
  Cayley graph of a large enough finite commutative group with a connection set of at most `k`
  elements has isoperimetric constant below `ε`.

## References

* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs: A Beginner's Guide*, Oxford
  University Press (2011), Proposition 4.25 and Corollary 4.26, p. 104.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 3.3.7, p. 33.
-/

public section

open SimpleGraph Finset Filter
open scoped Pointwise

namespace TauCeti

section Group

variable {G : Type*} [Group G]

/-- A walk in the Cayley graph of a symmetric set `S` multiplies its starting point by one
element of `S` at every step. -/
@[to_additive /-- A walk in the additive Cayley graph of a symmetric set `S` adds one element of
`S` to its starting point at every step. -/]
theorem exists_list_prod_of_walk_mulCayley {S : Set G} (hS : S⁻¹ = S) {u v : G}
    (p : (mulCayley S).Walk u v) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = p.length ∧ v = u * l.prod := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons u w v h p ih =>
    obtain ⟨m, hm, hc, rfl⟩ := ih
    have hs : u⁻¹ * w ∈ S := ((mulCayley_adj S u w).1 h).2.elim id fun h' ↦ by
      rw [← hS, Set.mem_inv]
      simpa using h'
    exact ⟨(u⁻¹ * w) :: m, by simpa [hs] using hm, by simp [hc], by simp [mul_assoc]⟩

/-- Every vertex of the Cayley graph of a finite set `S` has at most `|S ∪ S⁻¹|` neighbours. -/
@[to_additive /-- Every vertex of the additive Cayley graph of a finite set `S` has at most
`|S ∪ -S|` neighbours. -/]
theorem degree_mulCayley_le [DecidableEq G] (S : Finset G) (v : G)
    [Fintype ((mulCayley (S : Set G)).neighborSet v)] :
    (mulCayley (S : Set G)).degree v ≤ #(S ∪ S⁻¹) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w ↦ v⁻¹ * w) (fun w hw ↦ ?_)
    fun _ _ _ _ h ↦ mul_left_cancel h
  rw [Finset.mem_coe, mem_neighborFinset, mulCayley_adj] at hw
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_inv']
  exact hw.2.imp id (by simp)

end Group

/-- Eventually `(a log n + 1) ^ m < n`: powers of the logarithm grow more slowly than the
identity. -/
private theorem exists_forall_mul_log_add_one_pow_lt (a : ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (a * Real.log n + 1) ^ m < n := by
  have hc : (0 : ℝ) < 1 / (2 * (|a| + 1) ^ m) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := m)).def hc
  have h' := tendsto_natCast_atTop_atTop.eventually
    (h.and ((eventually_ge_atTop (Real.exp 1)).and (eventually_gt_atTop 0)))
  refine (eventually_atTop.1 h').imp fun N hN n hn ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le h3).2 h2
  rw [id, Real.norm_of_nonneg h3.le, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h1
  have habs : |a * Real.log n + 1| ≤ (|a| + 1) * Real.log n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_one, abs_of_nonneg (zero_le_one.trans hlog)]
    linarith
  calc (a * Real.log n + 1) ^ m ≤ |a * Real.log n + 1| ^ m := by
        rw [← abs_pow]
        exact le_abs_self _
    _ ≤ ((|a| + 1) * Real.log n) ^ m := pow_le_pow_left₀ (abs_nonneg _) habs m
    _ = Real.log n ^ m * (|a| + 1) ^ m := by rw [mul_pow, mul_comm]
    _ < n := by nlinarith [pow_pos (by positivity : 0 < |a| + 1) m]

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Balls in abelian Cayley graphs grow polynomially.** A connected Cayley graph of a finite
commutative group with a symmetric connection set of `d` elements and diameter `D` has at most
`(D + 1) ^ d` vertices: every element is a product `∏ s ^ c s` over `S` with exponents at most
`D`. -/
@[to_additive card_le_diam_addCayley_add_one_pow /-- **Balls in abelian Cayley graphs grow
polynomially.** A connected additive Cayley graph of a finite commutative group with a symmetric
connection set of `d` elements and diameter `D` has at most `(D + 1) ^ d` vertices: every element
is a sum `∑ c s • s` over `S` with coefficients at most `D`. -/]
theorem card_le_diam_mulCayley_add_one_pow {S : Finset G} (hS : S⁻¹ = S)
    (hc : (mulCayley (S : Set G)).Connected) :
    Fintype.card G ≤ ((mulCayley (S : Set G)).diam + 1) ^ #S := by
  have hne : Nonempty G := hc.nonempty
  have hsurj : Function.Surjective fun c : S → Fin ((mulCayley (S : Set G)).diam + 1) ↦
      ∏ s : S, (s : G) ^ (c s : ℕ) := by
    intro x
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist 1 x
    obtain ⟨m, hm, hmc, rfl⟩ : ∃ m : Multiset G, (∀ s ∈ m, s ∈ S) ∧ m.card = p.length ∧
        x = 1 * m.prod := by
      obtain ⟨l, hl, hlc, h⟩ := exists_list_prod_of_walk_mulCayley
        (S := (S : Set G)) (by rw [← Finset.coe_inv, hS]) p
      exact ⟨l, by simpa using hl, by simpa using hlc, by simpa using h⟩
    have hle (s : G) : m.count s < (mulCayley (S : Set G)).diam + 1 :=
      Nat.lt_succ_of_le <| (Multiset.count_le_card s m).trans <| by
        rw [hmc, hp]
        exact dist_le_diam (connected_iff_ediam_ne_top.1 hc)
    refine ⟨fun s ↦ ⟨m.count (s : G), hle s⟩, ?_⟩
    rw [one_mul, Finset.prod_multiset_count,
      Finset.prod_subset (fun s hs ↦ hm s (Multiset.mem_toFinset.1 hs)) fun s _ hs ↦ by
        rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 hs), pow_zero]]
    exact (Finset.prod_coe_sort S fun s : G ↦ s ^ m.count s)
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- **Diameter of abelian Cayley graphs.** A connected Cayley graph of a finite commutative
group `G` with a symmetric connection set of `d` elements has diameter at least
`|G| ^ (1 / d) - 1`. -/
@[to_additive /-- **Diameter of abelian Cayley graphs.** A connected additive Cayley graph of a
finite commutative group `A` with a symmetric connection set of `d` elements has diameter at
least `|A| ^ (1 / d) - 1`. -/]
theorem diam_mulCayley_ge {S : Finset G} (hS : S⁻¹ = S)
    (hc : (mulCayley (S : Set G)).Connected) :
    (Fintype.card G : ℝ) ^ (1 / (#S : ℝ)) - 1 ≤ (mulCayley (S : Set G)).diam := by
  rcases Nat.eq_zero_or_pos #S with h0 | h0
  · simp [h0]
  have h := card_le_diam_mulCayley_add_one_pow hS hc
  have h' : (Fintype.card G : ℝ) ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #S := by
    exact_mod_cast h
  rw [sub_le_iff_le_add, one_div]
  calc (Fintype.card G : ℝ) ^ ((#S : ℝ)⁻¹)
      ≤ ((((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #S) ^ ((#S : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h' (by positivity)
    _ = (mulCayley (S : Set G)).diam + 1 := Real.pow_rpow_inv_natCast (by positivity) h0.ne'

/-- **Expanding abelian Cayley graphs are small.** If the Cayley graph of a finite commutative
group `G` with a connection set of at most `k` elements has isoperimetric constant at least
`ε > 0`, then `|G| ≤ (2 log |G| / log (1 + ε / (2 k)) + 1) ^ (2 k)`. -/
@[to_additive /-- **Expanding abelian Cayley graphs are small.** If the additive Cayley graph of
a finite commutative group `A` with a connection set of at most `k` elements has isoperimetric
constant at least `ε > 0`, then `|A| ≤ (2 log |A| / log (1 + ε / (2 k)) + 1) ^ (2 k)`. -/]
theorem card_le_of_le_isoperimetricConstant_mulCayley (S : Finset G)
    [DecidableRel (mulCayley (S : Set G)).Adj] {k : ℕ} (hk : #S ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hh : ε ≤ (mulCayley (S : Set G)).isoperimetricConstant) :
    (Fintype.card G : ℝ) ≤
      (2 * Real.log (Fintype.card G) / Real.log (1 + ε / (2 * k)) + 1) ^ (2 * k) := by
  have hV : 2 ≤ Fintype.card G := by
    by_contra! hV
    rw [isoperimetricConstant_of_card_lt_two _ hV] at hh
    linarith
  have hconn : (mulCayley (S : Set G)).Connected :=
    (isoperimetricConstant_pos_iff_connected _ hV).1 (hε.trans_le hh)
  have hgraph : mulCayley ((S ∪ S⁻¹ : Finset G) : Set G) = mulCayley (S : Set G) := by
    rw [Finset.coe_union, Finset.coe_inv, mulCayley_union, mulCayley_inv, sup_idem]
  have hT : #(S ∪ S⁻¹) ≤ 2 * k := (Finset.card_union_le _ _).trans (by rw [card_inv]; omega)
  have hcard := card_le_diam_mulCayley_add_one_pow (S := S ∪ S⁻¹)
    (by ext x; simp [or_comm]) (by rw [hgraph]; exact hconn)
  rw [hgraph] at hcard
  have hΔ : (mulCayley (S : Set G)).maxDegree ≤ 2 * k :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans (by convert degree_mulCayley_le S v) hT
  have hΔ0 : (0 : ℝ) < (mulCayley (S : Set G)).maxDegree := hε.trans_le <| hh.trans <|
    (isoperimetricConstant_le_degree _ 1).trans (by exact_mod_cast degree_le_maxDegree _ 1)
  have hΔ' : ((mulCayley (S : Set G)).maxDegree : ℝ) ≤ 2 * k := by exact_mod_cast hΔ
  have hk0 : (0 : ℝ) < 2 * k := hΔ0.trans_le hΔ'
  have hlog : Real.log (1 + ε / (2 * k)) ≤
      Real.log (1 + ε / (mulCayley (S : Set G)).maxDegree) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hdiam : ((mulCayley (S : Set G)).diam : ℝ) ≤
      2 * Real.log (Fintype.card G) / Real.log (1 + ε / (2 * k)) :=
    (diam_le_of_le_isoperimetricConstant _ hε hh).trans <|
      div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos (by linarith [div_pos hε hk0])) hlog
  calc (Fintype.card G : ℝ) ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #(S ∪ S⁻¹) := by
        exact_mod_cast hcard
    _ ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ (2 * k) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (mulCayley (S : Set G)).diam]) hT
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

/-- **No abelian expanders.** For every `k` and `ε > 0`, every Cayley graph of a large enough
finite commutative group with a connection set of at most `k` elements has isoperimetric
constant below `ε`. No symmetry or connectedness is assumed: a disconnected graph has
isoperimetric constant `0`. -/
@[to_additive /-- **No abelian expanders.** For every `k` and `ε > 0`, every additive Cayley
graph of a large enough finite commutative group with a connection set of at most `k` elements
has isoperimetric constant below `ε`. No symmetry or connectedness is assumed: a disconnected
graph has isoperimetric constant `0`. -/]
theorem exists_forall_isoperimetricConstant_mulCayley_lt (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
      [DecidableRel (mulCayley (S : Set G)).Adj], #S ≤ k → N ≤ Fintype.card G →
        (mulCayley (S : Set G)).isoperimetricConstant < ε := by
  obtain ⟨N, hN⟩ := exists_forall_mul_log_add_one_pow_lt (2 / Real.log (1 + ε / (2 * k))) (2 * k)
  refine ⟨N, fun G _ _ _ S _ hk hcard ↦ ?_⟩
  by_contra! hh
  have h := card_le_of_le_isoperimetricConstant_mulCayley S hk hε hh
  rw [mul_div_right_comm] at h
  exact (hN _ hcard).not_ge h

end TauCeti
