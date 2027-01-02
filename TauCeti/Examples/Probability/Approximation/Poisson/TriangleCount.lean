/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.TriangleCount
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Data.Nat.Bit.Indices.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb

/-!
# Checks for the Poisson approximation of the triangle count

The bound of `TauCeti.Probability.tvDist_triangleCount_le` is evaluated in three cases, and
compared with the total variation distance itself.

* On three vertices the triangle count of `G(V, p)` is a single Bernoulli variable with mean
  `q = p³`. The bound is then `2 (1 - e^(-q)) q`, which is the exact distance from the Poisson law
  with mean `q`. So the factor `2` in the bound cannot be lowered.
* For `p = 1` the graph is complete, and the count is the constant `N = C(n, 3)`. The distance is
  `2 (1 - e^(-N) N^N / N!)`; for `n = 4` it is `1.6093`, and the bound is `1.9634`.
* For `n = 6` and `p = 1/10` the mean is `1/50`, and the bound is less than `0.00325`. The distance
  is within `0.000005` of `0.00274`: the probabilities of `0`, `1` and `2` triangles are computed
  exactly, and they fix the distance up to twice the mass that `Po(1/50)` gives to `{3, 4, …}`.

At the edge probability `1 / (n + 1)`, where `n p → 1`, the number of triangles of `G(n, p)` is
asymptotically Poisson with mean `1 / 6`: the probabilities of no triangle and of exactly one
triangle tend to `e^(-1/6)` and `e^(-1/6) / 6`.

For `c ≥ 0`, at the edge probability `TauCeti.RandomGraph.edgeProb c n`, which is `c / n` clipped to
`[0, 1]`, `n` times the bound tends to `6 c² (1 - e^(-c³ / 6))`.

The law of the triangle count of `G(6, 1/10)` is a sum over the `2 ^ 15` graphs on six vertices. The
sum is evaluated by a recursion that decides the `15` pairs of vertices one after the other. It
drops a branch as soon as there are too many triangles, which makes it short enough for the kernel.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.PoissonTriangleCount

variable {V : Type*} [Fintype V] (p : I)

/-- On three vertices the triangle count of `G(V, p)` is a Bernoulli variable with success
probability `p³`. -/
theorem map_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    G(V, p).map triangleCount = bernoulliMeasure (1 : ℕ) 0 (p ^ 3) := by
  have hcount : (triangleCount : SimpleGraph V → ℕ) =
      {G | G.IsClique ((univ : Finset V) : Set V)}.indicator 1 := by
    funext G
    have h := G.triangleCount_eq_sum_indicator (R := ℕ)
    rwa [Nat.cast_id, ← hV, ← card_univ, powersetCard_self, sum_singleton] at h
  rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := G(V, p))
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext ((binomialRandom_real_setOf_isClique p univ).trans (by simp [hV]))

/-- On three vertices the bound of `TauCeti.Probability.tvDist_triangleCount_le`, with
`λ = C(3, 3) p³ = p³`, is an equality. -/
theorem tvDist_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure (unitInterval.toNNReal (p ^ 3))) =
      2 * (1 - Real.exp (-(unitInterval.toNNReal (p ^ 3) : ℝ))) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  rw [map_triangleCount_of_card_eq_three p hV, tvDist_bernoulliMeasure_poissonMeasure, hV]
  simp only [unitInterval.coe_toNNReal, Set.Icc.coe_pow, Nat.cast_ofNat, sub_self]
  ring

/-- **Complete graphs.** For `p = 1` the triangle count is the constant `N = C(n, 3)`, and its law
is at distance exactly `2 (1 - e^(-N) N^N / N!)` from the Poisson law with mean `N`. -/
theorem tvDist_triangleCount_one :
    tvDist (G(V, 1).map triangleCount) (poissonMeasure ((Fintype.card V).choose 3 : ℕ)) =
      2 * (1 - Real.exp (-(Fintype.card V).choose 3) *
        ((Fintype.card V).choose 3 : ℝ) ^ (Fintype.card V).choose 3 /
          ((Fintype.card V).choose 3).factorial) := by
  simp [Measure.map_dirac, poissonMeasure_real_singleton]

/-- The complete graph on four vertices has four triangles: the distance is `1.6093`, to within
`10⁻⁴`, and the bound of `TauCeti.Probability.tvDist_triangleCount_le`, with `λ = 4`, is `1.9634`,
to within `10⁻⁴`. -/
example (hV : Fintype.card V = 4) :
    |tvDist (G(V, 1).map triangleCount) (poissonMeasure 4) - 1.6093| < 1e-4 ∧
      |2 * (1 - Real.exp (-4)) * ((1 : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * 1 ^ 2 * (1 - 1)) -
        1.9634| < 1e-4 := by
  have h := tvDist_triangleCount_one (V := V)
  have hc : (4 : ℕ).choose 3 = 4 := rfl
  have he : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 : Real.exp (-4) < 0.018316 := he ▸
    (pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num)
  have h2 : 0.018315 < Real.exp (-4) := he ▸
    lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) four_ne_zero)
  rw [hV, hc, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [h, hV, abs_sub_lt_iff, abs_sub_lt_iff]
  norm_num [Nat.factorial]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- `e^(-1/50)` to eight decimal places. -/
private theorem abs_exp_neg_one_div_fifty_sub_lt :
    |Real.exp (-(1 / 50)) - 0.98019867| < 0.00000001 := by
  have h := Real.exp_bound (x := -(1 / 50)) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- On six vertices with `p = 1/10`, the triangle count has mean `1/50`, and its law is within
`0.00325` of the Poisson law with this mean. -/
example (hV : Fintype.card V = 6) (hp : (p : ℝ) = 1 / 10) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure (1 / 50)) < 0.00325 := by
  have h := tvDist_triangleCount_le p (V := V) (lam := 1 / 50) (by
    rw [hV, hp, show (6 : ℕ).choose 3 = 20 from rfl]
    norm_num)
  have he := (abs_lt.1 abs_exp_neg_one_div_fifty_sub_lt).1
  rw [hV, hp] at h
  norm_num at h he
  linarith

/-! ### Triangles in a random graph on six vertices

The `15` pairs of vertices are numbered so that the pairs within `{0, …, j - 1}` come first, for
every `j`. A set of pairs is a set `A ⊆ {0, …, 14}`, coded by the number `∑ i ∈ A, 2 ^ i`. -/

section TriangleCount

/-- The code `∑ i ∈ A, 2 ^ i` of a finite set of natural numbers. -/
local notation "bitCode" => Finset.equivBitIndices.symm

/-- The number `s` increased by the number of codes in `ms` that are contained in the code `c`. The
functions of `Nat` are used without their notation to keep the evaluation in the kernel short. -/
private def closedCount (c : ℕ) (ms : List ℕ) (s : ℕ) : ℕ :=
  Nat.add s (ms.countP fun m ↦ Nat.beq (Nat.land c m) m)

/-- The weighted number of ways to complete a set of pairs to one with exactly `t` triangles. The
list `l` has one entry for each pair still to be decided, with the codes of the two lower pairs of
the triangles that this pair closes. Further, `k` is the code of the next pair, `c` is the code of
the pairs chosen so far and `s` is their number of triangles. A pair that is left out has weight
`9`, and a branch with more than `t` triangles is dropped. -/
private def weightedCount (t : ℕ) (l : List (List ℕ)) : (k c s : ℕ) → ℕ :=
  l.foldr (fun ms ih k c s ↦ Nat.add (Nat.mul 9 (ih (Nat.mul 2 k) c s))
    (cond (Nat.ble (closedCount c ms s) t)
      (ih (Nat.mul 2 k) (Nat.add c k) (closedCount c ms s)) 0))
    fun _ _ s ↦ cond (Nat.beq s t) 1 0

/-- The code of a set of two pairs. -/
private def pairCode (q : ℕ × ℕ) : ℕ := 2 ^ q.1 + 2 ^ q.2

/-- `closedCount` counts the entries of `ps` whose two pairs lie in the set `C`. -/
private theorem closedCount_eq (C : Finset ℕ) (ps : List (ℕ × ℕ)) (hp : ∀ q ∈ ps, q.1 ≠ q.2)
    (s : ℕ) :
    closedCount (bitCode C) (ps.map pairCode) s = s + ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C := by
  rw [closedCount, Nat.add_eq, List.countP_map]
  congr 1
  refine List.countP_congr fun q hq ↦ ?_
  have hcode : pairCode q = bitCode {q.1, q.2} := by
    rw [pairCode, Finset.equivBitIndices_symm_apply, Finset.sum_pair (hp q hq)]
  have h := Finset.equivBitIndices_subset_iff (bitCode {q.1, q.2}) (bitCode C)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Finset.insert_subset_iff,
    Finset.singleton_subset_iff] at h
  rw [Function.comp_apply, hcode, decide_eq_true_iff, h, Nat.land_comm]
  -- `&&&` and `==` on `ℕ` are `Nat.land` and `Nat.beq`, which the kernel evaluates directly
  exact iff_of_eq (Nat.beq_eq_true_eq _ _)

/-- The number of triangles in a set `A` of pairs numbered from `j` on, for the list `P` of the
couples of lower pairs of the triangles that each pair closes. -/
private def closedSum : List (List (ℕ × ℕ)) → ℕ → Finset ℕ → ℕ
  | [], _, _ => 0
  | ps :: P, j, A => (if j ∈ A then 1 else 0) * (ps.countP fun q ↦ q.1 ∈ A ∧ q.2 ∈ A) +
      closedSum P (j + 1) A

/-- A pair that is left out closes no triangle. -/
private theorem closedSum_cons_of_notMem {j : ℕ} {A : Finset ℕ} (hj : j ∉ A) (ps : List (ℕ × ℕ))
    (P : List (List (ℕ × ℕ))) : closedSum (ps :: P) j A = closedSum P (j + 1) A := by
  simp [closedSum, hj]

/-- A pair that is chosen after the pairs in `C` and before those in `A` closes the triangles whose
lower pairs lie in `C`. -/
private theorem closedSum_cons_union_insert {j : ℕ} {C A : Finset ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j) (hA : ∀ i ∈ A, j < i) (P : List (List (ℕ × ℕ))) :
    closedSum (ps :: P) j (C ∪ insert j A) =
      (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) + closedSum P (j + 1) (insert j C ∪ A) := by
  have hmem (i : ℕ) (hi : i < j) : i ∈ C ∪ insert j A ↔ i ∈ C := by
    simp only [Finset.mem_union, Finset.mem_insert, or_iff_left_iff_imp]
    rintro (rfl | h)
    · exact absurd hi (lt_irrefl i)
    · exact absurd hi (hA i h).not_gt
  have hcount : (ps.countP fun q ↦ q.1 ∈ C ∪ insert j A ∧ q.2 ∈ C ∪ insert j A) =
      ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C :=
    List.countP_congr fun q hq ↦ by
      simp only [decide_eq_true_eq, hmem q.1 ((hps q hq).1.trans (hps q hq).2),
        hmem q.2 (hps q hq).2]
  rw [closedSum, ite_eq_left (Finset.mem_union_right _ (Finset.mem_insert_self j A)), one_mul,
    hcount, Finset.union_insert, Finset.insert_union]

/-- The recursion of `weightedCount`: the pair `j` is left out or chosen. -/
private theorem weightedCount_cons (t : ℕ) (ms : List ℕ) (l : List (List ℕ)) {j : ℕ}
    {C : Finset ℕ} (hj : j ∉ C) (s : ℕ) :
    weightedCount t (ms :: l) (2 ^ j) (bitCode C) s =
      9 * weightedCount t l (2 ^ (j + 1)) (bitCode C) s +
        if closedCount (bitCode C) ms s ≤ t then
          weightedCount t l (2 ^ (j + 1)) (bitCode (insert j C)) (closedCount (bitCode C) ms s)
        else 0 := by
  have hins : bitCode (insert j C) = Nat.add (bitCode C) (2 ^ j) := by
    rw [Finset.equivBitIndices_symm_apply, Finset.sum_insert hj, add_comm, Nat.add_eq,
      Finset.equivBitIndices_symm_apply]
  simp only [hins, pow_succ', weightedCount, List.foldr_cons, Bool.cond_eq_ite, Nat.ble_eq,
    Nat.add_eq, Nat.mul_eq]

/-- `weightedCount` is the sum of the weights `9 ^ (number of pairs left out)` over the sets of
pairs with exactly `t` triangles that extend `C`. -/
private theorem weightedCount_eq (t : ℕ) (P : List (List (ℕ × ℕ))) (j : ℕ) (C : Finset ℕ) (s : ℕ)
    (hC : ∀ i ∈ C, i < j)
    (hP : ∀ i ps, P[i]? = some ps → ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j + i) :
    weightedCount t (P.map (·.map pairCode)) (2 ^ j) (bitCode C) s =
      ∑ A ∈ (Finset.Ico j (j + P.length)).powerset,
        if s + closedSum P j (C ∪ A) = t then 9 ^ (P.length - #A) else 0 := by
  induction P generalizing j C s with
  | nil => simp [weightedCount, closedSum, Bool.cond_eq_ite]
  | cons ps P ih =>
    have hj : j ∉ C := fun h ↦ (hC j h).false
    have hps : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j := hP 0 ps rfl
    have hP' (i : ℕ) (qs : List (ℕ × ℕ)) (h : P[i]? = some qs) (q : ℕ × ℕ) (hq : q ∈ qs) :
        q.1 < q.2 ∧ q.2 < j + 1 + i := by
      have := hP (i + 1) qs (by simpa using h) q hq
      omega
    have hIco : Finset.Ico j (j + (ps :: P).length) =
        insert j (Finset.Ico (j + 1) (j + 1 + P.length)) := by
      rw [List.length_cons, Finset.insert_Ico_add_one_left_eq_Ico (by omega)]
      congr 1
      omega
    have hA {A : Finset ℕ} (h : A ∈ (Finset.Ico (j + 1) (j + 1 + P.length)).powerset) :
        #A ≤ P.length ∧ ∀ i ∈ A, j < i := by
      rw [Finset.mem_powerset] at h
      exact ⟨by simpa using Finset.card_le_card h, fun i hi ↦ (Finset.mem_Ico.1 (h hi)).1⟩
    rw [List.map_cons, weightedCount_cons t _ _ hj, closedCount_eq C ps fun q hq ↦ (hps q hq).1.ne,
      ih (j + 1) C s (fun i hi ↦ (hC i hi).trans j.lt_succ_self) hP',
      ih (j + 1) (insert j C) _ (by simpa using fun i hi ↦ (hC i hi).le) hP',
      hIco, Finset.sum_powerset_insert (by simp), Finset.mul_sum]
    congr 1
    · -- the pair `j` is left out
      refine Finset.sum_congr rfl fun A h ↦ ?_
      have hjA : j ∉ C ∪ A := by simpa [hj] using fun h' ↦ ((hA h).2 j h').false
      rw [closedSum_cons_of_notMem hjA, List.length_cons, Nat.succ_sub (hA h).1, pow_succ']
      simp
    · -- the pair `j` is chosen; if there are now more than `t` triangles, every term vanishes
      trans ∑ A ∈ (Finset.Ico (j + 1) (j + 1 + P.length)).powerset,
        if s + (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) ≤ t then
          if s + (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) + closedSum P (j + 1) (insert j C ∪ A) = t
            then 9 ^ (P.length - #A) else 0
        else 0
      · split_ifs <;> simp
      refine Finset.sum_congr rfl fun A h ↦ ?_
      have hjA : j ∉ A := fun h' ↦ ((hA h).2 j h').false
      rw [closedSum_cons_union_insert hps (hA h).2, Finset.card_insert_of_notMem hjA,
        List.length_cons, Nat.add_sub_add_right, ← add_assoc]
      split_ifs <;> first | rfl | omega

/-- For each of the `15` pairs of vertices, the couples of lower pairs with which it forms a
triangle. -/
private def closedPairs : List (List (ℕ × ℕ)) :=
  [[], [], [(0, 1)], [], [(0, 3)], [(1, 3), (2, 4)], [], [(0, 6)], [(1, 6), (2, 7)],
    [(3, 6), (4, 7), (5, 8)], [], [(0, 10)], [(1, 10), (2, 11)], [(3, 10), (4, 11), (5, 12)],
    [(6, 10), (7, 11), (8, 12), (9, 13)]]

/-- The numbering of the pairs of six vertices. -/
private def vertexPair (k : ℕ) : Sym2 (Fin 6) :=
  [s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(2, 3), s(0, 4), s(1, 4), s(2, 4), s(3, 4),
    s(0, 5), s(1, 5), s(2, 5), s(3, 5), s(4, 5)].getD k s(0, 0)

private theorem vertexPair_injOn : Set.InjOn vertexPair (Finset.range 15) := by
  have h : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
      vertexPair i = vertexPair j → i = j := by decide +kernel
  exact fun i hi j hj ↦ h i hi j hj

private theorem image_vertexPair :
    (Finset.range 15).image vertexPair = (⊤ : SimpleGraph (Fin 6)).edgeFinset := by
  decide +kernel

/-- A set of vertices is a clique exactly when all pairs within it are chosen. -/
private theorem isClique_fromEdgeSet_iff {A : Finset ℕ} (hA : A ⊆ Finset.range 15)
    (s : Finset (Fin 6)) :
    (fromEdgeSet (SetLike.coe (A.image vertexPair))).IsClique (SetLike.coe s) ↔
      {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2} ⊆ A := by
  have hpairs : {e ∈ s.sym2 | ¬ e.IsDiag} =
      {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2}.image vertexPair := by
    rw [← Finset.filter_image (p := (· ∈ s.sym2)), image_vertexPair]
    ext e
    simp [and_comm]
  have hsub : SetLike.coe (A.image vertexPair) ⊆ (⊤ : SimpleGraph (Fin 6)).edgeSet := by
    rw [← coe_edgeFinset, Finset.coe_subset, ← image_vertexPair]
    exact Finset.image_subset_image hA
  rw [isClique_iff_filter_sym2_subset_edgeSet, edgeSet_fromEdgeSet_of_subset hsub, hpairs,
    Finset.coe_subset,
    Finset.image_subset_image_iff_of_injOn vertexPair_injOn (Finset.filter_subset _ _) hA]

/-- The number of triangles of the graph with the pairs `A` as edges. -/
private theorem triangleCount_fromEdgeSet {A : Finset ℕ} (hA : A ⊆ Finset.range 15) :
    (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount = closedSum closedPairs 0 A := by
  classical
  have h1 := (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount_eq_sum_indicator
    (R := ℕ)
  have h2 : ((Finset.univ : Finset (Fin 6)).powersetCard 3).val.map
      (fun s ↦ {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2}) =
      ↑(closedPairs.zipIdx.flatMap fun q ↦ q.1.map fun r ↦ ({r.1, r.2, q.2} : Finset ℕ)) := by
    decide +kernel
  have h3 : (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount =
      ((((Finset.univ : Finset (Fin 6)).powersetCard 3).val.map
        (fun s ↦ {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2})).map
          fun B ↦ if B ⊆ A then 1 else 0).sum := by
    rw [Nat.cast_id] at h1
    rw [Multiset.map_map, Finset.sum_map_val, h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Function.comp_apply, Set.indicator_apply, Pi.one_apply]
    exact if_congr (isClique_fromEdgeSet_iff hA s) rfl rfl
  rw [h3, h2]
  simp only [closedPairs, closedSum, List.countP_cons, List.countP_nil, List.zipIdx_cons,
    List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.append_nil, Multiset.map_coe, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    decide_eq_true_eq, Nat.reduceAdd]
  have hand (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then 1 else 0 : ℕ) = (if p then 1 else 0) * if q then 1 else 0 := by
    rw [ite_zero_mul_ite_zero, one_mul]
  simp only [hand]
  ring

/-- For `G(6, 1/10)`, the probability of exactly `t` triangles is the weighted count divided by
`10 ^ 15`. -/
private theorem measureReal_map_triangleCount {p : I} (hp : (p : ℝ) = 1 / 10) (t : ℕ) :
    (G(Fin 6, p).map triangleCount).real {t} =
      (weightedCount t (closedPairs.map (·.map pairCode)) 1 0 0 : ℕ) / 10 ^ 15 := by
  classical
  have h := weightedCount_eq t closedPairs 0 ∅ 0 (by simp) (by
    intro i ps h
    have : ∀ x ∈ closedPairs.zipIdx, ∀ q ∈ x.1, q.1 < q.2 ∧ q.2 < 0 + x.2 := by decide
    exact this (ps, i) (List.mk_mem_zipIdx_iff_getElem?.2 h))
  have hlen : closedPairs.length = 15 := rfl
  rw [hlen, zero_add, ← Finset.range_eq_Ico] at h
  simp only [pow_zero, zero_add, Finset.empty_union, Finset.equivBitIndices_symm_apply,
    Finset.sum_empty] at h
  have hinj : Set.InjOn (Finset.image vertexPair) ((Finset.range 15).powerset : Set (Finset ℕ)) :=
    Finset.image_injOn_powerset_of_injOn vertexPair_injOn
  rw [h, map_measureReal_apply .of_discrete .of_discrete, binomialRandom_real_eq_sum_powerset,
    Finset.sum_filter, ← image_vertexPair, Finset.powerset_image, Finset.sum_image hinj,
    Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mem_powerset] at hA
  have hcard : #A ≤ 15 := by simpa using Finset.card_le_card hA
  rw [Set.mem_preimage, Set.mem_singleton_iff, triangleCount_fromEdgeSet hA,
    Finset.card_image_of_injOn (vertexPair_injOn.mono (Finset.coe_subset.2 hA)), hp]
  split_ifs with ht
  · have hsplit : (10 : ℝ) ^ 15 = 10 ^ #A * 10 ^ (15 - #A) := by
      rw [← pow_add, Nat.add_sub_cancel' hcard]
    have hchoose : (Fintype.card (Fin 6)).choose 2 = 15 := by decide
    rw [hchoose, hsplit, Nat.cast_pow, Nat.cast_ofNat, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num,
      div_pow, div_pow, one_pow, div_mul_div_comm, one_mul]
  · simp

/-- The probability that `G(6, 1/10)` has no triangle. -/
theorem measureReal_map_triangleCount_zero {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {0} = 980914834390797 / 10 ^ 15 := by
  have h : weightedCount 0 (closedPairs.map (·.map pairCode)) 1 0 0 = 980914834390797 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The probability that `G(6, 1/10)` has exactly one triangle. -/
theorem measureReal_map_triangleCount_one {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {1} = 18235451950020 / 10 ^ 15 := by
  have h : weightedCount 1 (closedPairs.map (·.map pairCode)) 1 0 0 = 18235451950020 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The probability that `G(6, 1/10)` has exactly two triangles. -/
theorem measureReal_map_triangleCount_two {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {2} = 802661914350 / 10 ^ 15 := by
  have h : weightedCount 2 (closedPairs.map (·.map pairCode)) 1 0 0 = 802661914350 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The total variation distance of the law of the number of triangles of `G(6, 1/10)` from the
Poisson law with the same mean `C(6, 3) / 10 ^ 3 = 1/50` is `0.00274`, to five decimal places. -/
theorem abs_tvDist_triangleCount_sub_lt {p : I} (hp : (p : ℝ) = 1 / 10) :
    |tvDist (G(Fin 6, p).map triangleCount) (poissonMeasure (1 / 50)) - 0.00274| < 0.000005 := by
  have hP (k : ℕ) : (poissonMeasure (1 / 50)).real {k} =
      Real.exp (-(1 / 50)) * (1 / 50) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  have h0 := measureReal_map_triangleCount_zero hp
  have h1 := measureReal_map_triangleCount_one hp
  have h2 := measureReal_map_triangleCount_two hp
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_one_div_fifty_sub_lt
  -- the difference of the masses at `1` is a lower bound for half the distance
  have hlower := (abs_le.1 (abs_measureReal_sub_le_tvDist_div_two
    (μ := G(Fin 6, p).map triangleCount) (ν := poissonMeasure (1 / 50)) (by simp) {1})).1
  -- the smaller masses at `0`, `1` and `2` are a lower bound for the overlap
  have hupper := tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min
    (μ := G(Fin 6, p).map triangleCount) (ν := poissonMeasure (1 / 50))
  have hsum : Summable fun k ↦ min ((G(Fin 6, p).map triangleCount).real {k})
      ((poissonMeasure (1 / 50)).real {k}) :=
    (hasSum_measureReal_singleton (poissonMeasure (1 / 50))).summable.of_nonneg_of_le
      (fun _ ↦ le_min measureReal_nonneg measureReal_nonneg) fun _ ↦ min_le_right _ _
  have hle := hsum.sum_le_tsum (Finset.range 3)
    fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg
  -- the Poisson law has the smaller mass at `0` and `2`, and the triangle count at `1`
  have hmin0 : min ((G(Fin 6, p).map triangleCount).real {0})
      ((poissonMeasure (1 / 50)).real {0}) =
        Real.exp (-(1 / 50)) * (1 / 50) ^ 0 / Nat.factorial 0 := by
    rw [h0, hP]
    refine min_eq_right ?_
    norm_num at hhi ⊢
    linarith
  have hmin1 : min ((G(Fin 6, p).map triangleCount).real {1})
      ((poissonMeasure (1 / 50)).real {1}) = 18235451950020 / 10 ^ 15 := by
    rw [h1, hP]
    refine min_eq_left ?_
    norm_num at hlo ⊢
    linarith
  have hmin2 : min ((G(Fin 6, p).map triangleCount).real {2})
      ((poissonMeasure (1 / 50)).real {2}) =
        Real.exp (-(1 / 50)) * (1 / 50) ^ 2 / Nat.factorial 2 := by
    rw [h2, hP]
    refine min_eq_right ?_
    norm_num at hhi ⊢
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hmin0, hmin1, hmin2] at hle
  rw [h1, hP] at hlower
  simp only [probReal_univ] at hupper
  norm_num at hlo hhi hlower hle hupper ⊢
  rw [abs_lt]
  constructor <;> linarith

end TriangleCount

/-! ### The edge probability at the threshold -/

/-- The edge probability `1 / (n + 1)`. -/
noncomputable def edgeProbability (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), unitInterval.div_mem zero_le_one (by positivity) (by simp)⟩

/-- The value of `edgeProbability n` is `1 / (n + 1)`. -/
@[simp]
theorem coe_edgeProbability (n : ℕ) : (edgeProbability n : ℝ) = 1 / ((n : ℝ) + 1) := (rfl)

/-- The edge probability `1 / (n + 1)` is at the threshold: `n / (n + 1)` tends to `1`. -/
private theorem tendsto_card_mul_edgeProbability :
    Tendsto (fun n : ℕ ↦ (Fintype.card (Fin n) : ℝ) * edgeProbability n) atTop (𝓝 1) := by
  simpa [div_eq_mul_inv] using tendsto_natCast_div_add_atTop (1 : ℝ)

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has no triangle tends to
`e^(-1/6)`. -/
theorem tendsto_cliqueFree_three_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.CliqueFree 3}) atTop
      (𝓝 (Real.exp (-(1 / 6)))) := by
  simpa using tendsto_binomialRandom_real_setOf_cliqueFree_three
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has exactly one triangle
tends to `e^(-1/6) / 6`. -/
theorem tendsto_triangleCount_eq_one_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.triangleCount = 1}) atTop
      (𝓝 (Real.exp (-(1 / 6)) / 6)) := by
  simpa [div_eq_mul_inv] using tendsto_binomialRandom_real_setOf_triangleCount_eq
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability 1

/-- For `c ≥ 0`, the Poisson approximation bound for the number of triangles of `G(n, p)`, where `p`
is `c / n` clipped to `[0, 1]`, multiplied by `n`, tends to `6 c² (1 - e^(-c³ / 6))`. -/
example {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (2 * (1 - Real.exp (-(n.choose 3 * (RandomGraph.edgeProb c n : ℝ) ^ 3))) *
        ((RandomGraph.edgeProb c n : ℝ) ^ 3 +
          3 * ((n : ℝ) - 3) * (RandomGraph.edgeProb c n : ℝ) ^ 2 *
            (1 - RandomGraph.edgeProb c n)))) atTop
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) :=
  tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add tendsto_id
    (RandomGraph.tendsto_natCast_mul_edgeProb hc)

end TauCeti.Examples.PoissonTriangleCount
