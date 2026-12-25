/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistAdjMatrix

/-!
# Distance-regular graphs are the graphs whose distance classes form a scheme

The distance classes of a finite graph `G` are recorded by the class function
`SimpleGraph.distRel G : V → V → Fin (G.diam + 1)`, the graph distance capped at the diameter.
On a connected finite graph the cap changes nothing, and the adjacency matrix of class `i` is the
distance matrix `A_i` (`SimpleGraph.adjMat_distRel`).

This file proves that a finite graph is distance-regular exactly when it is connected and its
distance classes form a symmetric association scheme with `G.diam` classes. Brouwer and Haemers
take the second property as the definition of distance-regularity; the definition used in Tau Ceti
(`SimpleGraph.IsDistanceRegular`) asks only that the graph be connected and that the
intersection numbers `b_h` and `c_h` of the intersection array be well defined. The equivalence
lets results about association schemes, such as those on the Bose–Mesner algebra, apply to
distance-regular graphs, and conversely.

## Main definitions

* `SimpleGraph.distRel`: the distance classes of a graph, with `G.diam` classes.

## Main results

* `SimpleGraph.IsDistanceRegular.isAssocScheme`: the distance classes of a distance-regular graph
  form a scheme.
* `SimpleGraph.IsDistanceRegular.aeval_adjMatrix_apply_eq_of_dist_eq`: on a distance-regular graph
  the entries of a polynomial in the adjacency matrix depend only on the distance.
* `SimpleGraph.isDistanceRegular_of_isAssocScheme`: a finite graph whose distance classes form a
  scheme is distance-regular (connectedness follows).
* `SimpleGraph.isDistanceRegular_iff`: a finite graph is distance-regular exactly when it is
  connected and its distance classes form a scheme.
* `SimpleGraph.sum_smul_distAdjMatrix_apply`: on a graph of finite diameter, the entry of a
  combination `∑_j u_j A_j` of the distance matrices at `(x, y)` is `u` at the class of `(x, y)`.
* `SimpleGraph.IsDistanceRegular.intersectionNumber_distRel_one`: the intersection number
  `p^k_(i,1)` of the scheme is the number of neighbours of `y` at distance `i` from `x`, for
  `x`, `y` at distance `k`; so `c_k = p^k_(k-1,1)` for `1 ≤ k`, `a_k = p^k_(k,1)`, and
  `b_k = p^k_(k+1,1)` for `k < diam`.
* `SimpleGraph.IsDistanceRegular.exists_dist_eq_and_dist_eq_of_dist_eq`: whether some vertex is
  at distance `a` from `x` and `b` from `y` depends only on the distance of `x` and `y`.

## Implementation notes

For the forward direction, the distance recurrence
`A A_(i+1) = b_i A_i + a_(i+1) A_(i+1) + c_(i+2) A_(i+2)` with `c_(i+2) > 0` for `i + 2 ≤ diam`
shows by induction that left multiplication by each `A_i` preserves the real span of the distance
matrices; so `A_i A_j` lies in that span, which says that the number of `z` at distance `i` from
`x` and `j` from `y` depends only on the distance of `x` and `y`. For the converse, the neighbours
of `y` at distance `k` from `x` are the `z` in class `k` with `x` and class `1` with `y`, so their
number is an intersection number of the scheme.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, Chapter 12
  and §12.1, p. 173.
* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §4.1.
-/

public section

open Finset Matrix Polynomial TauCeti

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **distance classes** of a graph, as a class function with `G.diam` classes: the class of
`(x, y)` is the distance `G.dist x y`, capped at the diameter. On a graph of finite extended
diameter, for instance a connected finite graph, the cap changes nothing
(`SimpleGraph.val_distRel_of_ediam_ne_top`). -/
noncomputable def distRel (x y : V) : Fin (G.diam + 1) :=
  ⟨min (G.dist x y) G.diam, Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {G}

@[simp]
theorem val_distRel (x y : V) : (G.distRel x y : ℕ) = min (G.dist x y) G.diam := (rfl)

/-- Every pair `(x, x)` is in class `0`. -/
@[simp]
theorem distRel_self (x : V) : G.distRel x x = 0 :=
  Fin.ext (by simp)

/-- The distance classes are symmetric. -/
theorem distRel_comm (x y : V) : G.distRel x y = G.distRel y x :=
  Fin.ext (by rw [val_distRel, val_distRel, dist_comm])

/-- On a graph of finite extended diameter the class of `(x, y)` is their distance. -/
theorem val_distRel_of_ediam_ne_top (hG : G.ediam ≠ ⊤) (x y : V) :
    (G.distRel x y : ℕ) = G.dist x y := by
  rw [val_distRel, min_eq_left (dist_le_diam hG)]

/-- On a graph of finite extended diameter, the extended distance from `c` to `x` is at most `e`
exactly when the distance class `G.distRel c x` is at most `e`. -/
theorem edist_le_iff_val_distRel_le (hG : G.ediam ≠ ⊤) (c x : V) (e : ℕ) :
    G.edist c x ≤ e ↔ (G.distRel c x : ℕ) ≤ e := by
  rw [val_distRel_of_ediam_ne_top hG, ← (preconnected_of_ediam_ne_top hG c x).coe_dist_eq_edist,
    Nat.cast_le]

/-- On a graph of finite extended diameter, `(x, y)` is in class `i` exactly when
`dist x y = i`. -/
theorem distRel_eq_iff (hG : G.ediam ≠ ⊤) {x y : V} {i : Fin (G.diam + 1)} :
    G.distRel x y = i ↔ G.dist x y = i := by
  rw [Fin.ext_iff, val_distRel_of_ediam_ne_top hG]

/-- On a graph of finite extended diameter, two pairs are in the same class exactly when they are
at the same distance. -/
theorem distRel_eq_distRel_iff (hG : G.ediam ≠ ⊤) {x y x' y' : V} :
    G.distRel x y = G.distRel x' y' ↔ G.dist x y = G.dist x' y' := by
  rw [Fin.ext_iff, val_distRel_of_ediam_ne_top hG, val_distRel_of_ediam_ne_top hG]

/-- On a graph of finite extended diameter the adjacency matrix of class `i` of the distance
classes is the distance matrix `A_i`. -/
theorem adjMat_distRel (hG : G.ediam ≠ ⊤) (i : Fin (G.diam + 1)) :
    adjMat G.distRel i = G.distAdjMatrix ℝ i := by
  ext x y
  simp [distRel_eq_iff hG]

/-- On a graph of finite extended diameter, a matrix lies in the Bose–Mesner algebra of the
distance classes exactly when its entry at `(x, y)` depends only on `dist x y`. -/
theorem mem_bmAlgebra_distRel_iff (hG : G.ediam ≠ ⊤) {M : Matrix V V ℝ} :
    M ∈ bmAlgebra G.distRel ↔ ∀ x y x' y', G.dist x y = G.dist x' y' → M x y = M x' y' := by
  simp_rw [mem_bmAlgebra_iff, distRel_eq_distRel_iff hG]

/-- On a graph of finite extended diameter every distance matrix lies in the Bose–Mesner algebra
of the distance classes (those beyond the diameter are `0`). -/
theorem distAdjMatrix_mem_bmAlgebra (hG : G.ediam ≠ ⊤) (i : ℕ) :
    G.distAdjMatrix ℝ i ∈ bmAlgebra G.distRel :=
  (mem_bmAlgebra_distRel_iff hG).2 fun x y x' y' h ↦ by simp [h]

/-- On a graph of finite extended diameter `d`, the entry at `(x, y)` of a combination
`∑_j u_j A_j` of the distance matrices `A_0, …, A_d` is `u` at the distance class of `(x, y)`. -/
theorem sum_smul_distAdjMatrix_apply {R : Type*} [NonAssocSemiring R] (hG : G.ediam ≠ ⊤)
    (u : Fin (G.diam + 1) → R) (x y : V) :
    (∑ j, u j • G.distAdjMatrix R j) x y = u (G.distRel x y) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (G.distRel x y)]
  · have h : G.dist x y = G.distRel x y := ((distRel_eq_iff hG).1 rfl)
    simp only [Matrix.smul_apply, distAdjMatrix_apply, h, ↓reduceIte, smul_eq_mul, mul_one]
  · intro j _ hj
    have : G.dist x y ≠ j := fun h ↦ hj ((distRel_eq_iff hG).2 h).symm
    simp [this]
  · simp

variable [Fintype V]

/-- When the diameter is at least `1`, the neighbours of `y` at distance `i` from `x` are the `z`
in class `i` with `x` and in class `1` with `y`. -/
private theorem card_adj_dist_eq_card_distRel (hG : G.ediam ≠ ⊤) (h1 : 1 ≤ G.diam)
    [DecidableRel G.Adj] (x y : V) (i : Fin (G.diam + 1)) :
    #{z | G.Adj y z ∧ G.dist x z = i} = #{z | G.distRel x z = i ∧ G.distRel z y = 1} := by
  have hone : ((1 : Fin (G.diam + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine congrArg card (filter_congr fun z _ ↦ ?_)
  rw [distRel_eq_iff hG, distRel_eq_iff hG, hone, dist_eq_one_iff_adj, adj_comm, and_comm]

namespace IsDistanceRegular

variable [DecidableRel G.Adj] (hG : G.IsDistanceRegular)
include hG

/-- On a distance-regular graph, left multiplication by the adjacency matrix preserves the
Bose–Mesner algebra of the distance classes: the entry of `A A_k` at `(x, y)` is the intersection
number `intersectionCount (dist x y) k`. -/
private theorem adjMatrix_mul_mem_bmAlgebra {M : Matrix V V ℝ} (hM : M ∈ bmAlgebra G.distRel) :
    G.adjMatrix ℝ * M ∈ bmAlgebra G.distRel := by
  obtain ⟨c, rfl⟩ := (mem_bmAlgebra_iff_exists_sum _).1 hM
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Matrix.mul_smul, adjMat_distRel hG.ediam_ne_top]
  refine Submodule.smul_mem _ _
    ((mem_bmAlgebra_distRel_iff hG.ediam_ne_top).2 fun x y x' y' h ↦ ?_)
  rw [hG.adjMatrix_mul_distAdjMatrix_apply, hG.adjMatrix_mul_distAdjMatrix_apply, h]

/-- On a distance-regular graph, left multiplication by every distance matrix preserves the
Bose–Mesner algebra of the distance classes. By the distance recurrence, `A_(i+2)` is
`c_(i+2)⁻¹ (A A_(i+1) - b_i A_i - a_(i+1) A_(i+1))` when `i + 2 ≤ diam`, and `0` otherwise. -/
private theorem distAdjMatrix_mul_mem_bmAlgebra (i : ℕ) {M : Matrix V V ℝ}
    (hM : M ∈ bmAlgebra G.distRel) : G.distAdjMatrix ℝ i * M ∈ bmAlgebra G.distRel := by
  classical
  induction i using Nat.twoStepInduction with
  | zero => rwa [hG.connected.preconnected.distAdjMatrix_zero, Matrix.one_mul]
  | one => simpa using hG.adjMatrix_mul_mem_bmAlgebra hM
  | more i ih0 ih1 =>
    by_cases hi : i + 2 ≤ G.diam
    · have hc : (G.intersectionC (i + 2) : ℝ) ≠ 0 := by
        exact_mod_cast (intersectionC_pos (by omega) hi).ne'
      have hrec : G.distAdjMatrix ℝ (i + 2) = (G.intersectionC (i + 2) : ℝ)⁻¹ •
          (G.adjMatrix ℝ * G.distAdjMatrix ℝ (i + 1) -
            (G.intersectionB i : ℝ) • G.distAdjMatrix ℝ i -
            (G.intersectionA (i + 1) : ℝ) • G.distAdjMatrix ℝ (i + 1)) := by
        rw [hG.adjMatrix_mul_distAdjMatrix, sub_sub, add_sub_cancel_left, inv_smul_smul₀ hc]
      rw [hrec, Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc]
      exact Submodule.smul_mem _ _ <| Submodule.sub_mem _
        (Submodule.sub_mem _ (hG.adjMatrix_mul_mem_bmAlgebra ih1) (Submodule.smul_mem _ _ ih0))
        (Submodule.smul_mem _ _ ih1)
    · rw [distAdjMatrix_eq_zero hG.ediam_ne_top (by omega), Matrix.zero_mul]
      exact Submodule.zero_mem _

/-- **The distance scheme.** The distance classes of a distance-regular graph form a symmetric
association scheme with `G.diam` classes. -/
theorem isAssocScheme : IsAssocScheme G.distRel where
  rel_eq_zero_iff x y := by
    rw [distRel_eq_iff hG.ediam_ne_top, Fin.val_zero,
      (hG.connected.preconnected x y).dist_eq_zero_iff]
  rel_comm := distRel_comm
  exists_rel_eq i := by
    have := hG.connected.nonempty
    obtain ⟨x, y, h⟩ := exists_dist_eq_of_le_diam (Nat.lt_succ_iff.1 i.isLt)
    exact ⟨x, y, (distRel_eq_iff hG.ediam_ne_top).2 h⟩
  card_eq i j x y x' y' h := by
    -- `A_i A_j` lies in the Bose–Mesner algebra, so its entries are constant on each class.
    have hmem :=
      hG.distAdjMatrix_mul_mem_bmAlgebra i (distAdjMatrix_mem_bmAlgebra hG.ediam_ne_top j)
    rw [← adjMat_distRel hG.ediam_ne_top, ← adjMat_distRel hG.ediam_ne_top,
      mem_bmAlgebra_iff] at hmem
    have := hmem x y x' y' h
    rwa [adjMat_mul_adjMat_apply_eq_card, adjMat_mul_adjMat_apply_eq_card, Nat.cast_inj] at this

/-- On a distance-regular graph the entries of a polynomial in `A` depend only on the distance. -/
theorem aeval_adjMatrix_apply_eq_of_dist_eq [DecidableEq V] {R : Type*} [CommSemiring R] (p : R[X])
    {x y x' y' : V} (h : G.dist x y = G.dist x' y') :
    aeval (G.adjMatrix R) p x y = aeval (G.adjMatrix R) p x' y' := by
  have hA : G.adjMatrix ℝ ∈ hG.isAssocScheme.bmSubalgebra := by
    simpa using distAdjMatrix_mem_bmAlgebra hG.ediam_ne_top 1
  simp only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_congr rfl fun n _ ↦ congrArg _ ?_
  -- The entries of `A ^ n` count walks, and over `ℝ` they depend only on the distance.
  have hn := (mem_bmAlgebra_distRel_iff hG.ediam_ne_top).1
    (hG.isAssocScheme.mem_bmSubalgebra.1 (pow_mem hA n)) x y x' y' h
  rw [adjMatrix_pow_apply_eq_card_walk, adjMatrix_pow_apply_eq_card_walk, Nat.cast_inj] at hn
  rw [adjMatrix_pow_apply_eq_card_walk, adjMatrix_pow_apply_eq_card_walk, hn]

/-- On a distance-regular graph of diameter at least `1`, the intersection number `p^k_(i,1)` of
the distance scheme is `intersectionCount k i`, the number of neighbours of `y` at distance `i`
from `x` for `x`, `y` at distance `k`. In particular `c_k = p^k_(k-1,1)` for `1 ≤ k`,
`a_k = p^k_(k,1)`, and `b_k = p^k_(k+1,1)` for `k < diam`. -/
theorem intersectionNumber_distRel_one (h1 : 1 ≤ G.diam) (i k : Fin (G.diam + 1)) :
    intersectionNumber G.distRel i 1 k = G.intersectionCount k i := by
  obtain ⟨x, y, rfl⟩ := hG.isAssocScheme.exists_rel_eq k
  rw [hG.isAssocScheme.intersectionNumber_eq_card rfl,
    ← card_adj_dist_eq_card_distRel hG.ediam_ne_top h1, hG.card_adj_dist_eq_intersectionCount,
    val_distRel_of_ediam_ne_top hG.ediam_ne_top]

/-- In a distance-regular graph, whether some vertex is at distance `a` from `x` and at distance
`b` from `y` depends only on the distance of `x` and `y`. -/
theorem exists_dist_eq_and_dist_eq_of_dist_eq {x y x' y' : V} (hxy : G.dist x y = G.dist x' y')
    {a b : ℕ} (h : ∃ z, G.dist x z = a ∧ G.dist z y = b) :
    ∃ z, G.dist x' z = a ∧ G.dist z y' = b := by
  obtain ⟨z, hza, hzb⟩ := h
  have hG' := hG.ediam_ne_top
  have ha : a < G.diam + 1 := hza ▸ Nat.lt_succ_of_le (dist_le_diam hG')
  have hb : b < G.diam + 1 := hzb ▸ Nat.lt_succ_of_le (dist_le_diam hG')
  have hpos : 0 < #{z | G.distRel x z = ⟨a, ha⟩ ∧ G.distRel z y = ⟨b, hb⟩} :=
    card_pos.2 ⟨z, by simp [distRel_eq_iff hG', hza, hzb]⟩
  rw [hG.isAssocScheme.card_eq _ _ x y x' y' ((distRel_eq_distRel_iff hG').2 hxy)] at hpos
  obtain ⟨z', hz'⟩ := card_pos.1 hpos
  simp only [mem_filter, mem_univ, true_and, distRel_eq_iff hG'] at hz'
  exact ⟨z', hz'⟩

end IsDistanceRegular

variable [DecidableRel G.Adj]

/-- A finite graph whose distance classes form a symmetric association scheme is distance-regular.
Connectedness need not be assumed: if the graph were disconnected its diameter would be `0`, so
every pair would be in class `0`, which the scheme axioms reserve for the diagonal. -/
theorem isDistanceRegular_of_isAssocScheme (h : IsAssocScheme G.distRel) : G.IsDistanceRegular := by
  have := h.nonempty
  obtain h0 | h0 := eq_or_ne G.diam 0
  · -- Every pair is in class `0`, so there is a single vertex.
    have hV : ∀ u v : V, u = v := fun u v ↦
      (h.rel_eq_zero_iff u v).1 (Fin.ext (by simp [h0]))
    have : Subsingleton V := ⟨hV⟩
    refine (isDistanceRegular_def G).2 ⟨Connected.of_subsingleton, fun x y x' y' _ ↦ ?_⟩
    rw [hV x' x, hV y' y]
    exact ⟨rfl, rfl⟩
  have hG := ediam_ne_top_of_diam_ne_zero h0
  have hconn := connected_of_ediam_ne_top hG
  -- The number of neighbours of `y` at distance `k` from `x` depends only on `dist x y`.
  have key : ∀ x y x' y' : V, G.dist x y = G.dist x' y' → ∀ k,
      #{z | G.Adj y z ∧ G.dist x z = k} = #{z | G.Adj y' z ∧ G.dist x' z = k} := by
    intro x y x' y' hxy k
    by_cases hk : k ≤ G.diam
    · have e := card_adj_dist_eq_card_distRel hG (by omega) x y ⟨k, by omega⟩
      have e' := card_adj_dist_eq_card_distRel hG (by omega) x' y' ⟨k, by omega⟩
      rw [e, e', h.card_eq _ _ x y x' y' ((distRel_eq_distRel_iff hG).2 hxy)]
    · have hz : ∀ x y : V, #{z | G.Adj y z ∧ G.dist x z = k} = 0 := fun x y ↦
        card_eq_zero.2 <| filter_eq_empty_iff.2 fun z _ hz ↦ by
          have := dist_le_diam hG (u := x) (v := z)
          omega
      rw [hz, hz]
  refine (isDistanceRegular_def G).2 ⟨hconn, fun x y x' y' hxy ↦ ⟨?_, ?_⟩⟩
  · rw [card_adj_dist_add_one_eq_card_sub_one (hconn.preconnected x y),
      card_adj_dist_add_one_eq_card_sub_one (hconn.preconnected x' y'), ← hxy]
    exact key x y x' y' hxy _
  · rw [← hxy]
    exact key x y x' y' hxy _

/-- **Distance-regular graphs and schemes.** A finite graph is distance-regular exactly when it is
connected and its distance classes form a symmetric association scheme with `G.diam` classes. -/
theorem isDistanceRegular_iff : G.IsDistanceRegular ↔ G.Connected ∧ IsAssocScheme G.distRel :=
  ⟨fun hG ↦ ⟨hG.connected, hG.isAssocScheme⟩,
    fun h ↦ isDistanceRegular_of_isAssocScheme h.2⟩

end SimpleGraph
