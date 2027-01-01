/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ElementaryWeights
public import TauCeti.Analysis.ODE.RungeKutta.SimplifyingAssumptions
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The tree conditions of a Runge–Kutta method

A Butcher tableau `(A, b, c)` satisfies the *tree conditions* through `p` when
`Φ(t) = 1 / γ(t)` for every rooted tree `t` with at most `p` vertices, where `Φ` is the
elementary weight and `γ` the density. By Butcher's theorem these are the conditions for order
`p` on autonomous systems. The elementary weights are built from `A` and `b` alone, so the tree
conditions do not see the nodes `c`; they are compared with conditions on `c` under the row-sum
condition `c = A 𝟙`.

This file defines the tree conditions and evaluates them on the bushy and the tall trees: the
bushy trees give the quadrature conditions `B(p)`, and the tall trees give
`bᵀ A^k 𝟙 = 1 / (k + 1)!` for `k < p`.

## Main declarations

* `TauCeti.ButcherTableau.TreeConditions T p`: `Φ(t) = 1 / γ(t)` for every rooted tree with at
  most `p` vertices.

## Main results

* `TauCeti.ButcherTableau.TreeConditions.mono`, `TauCeti.ButcherTableau.treeConditions_zero`,
  `TauCeti.ButcherTableau.treeConditions_congr`: the tree conditions are antitone in `p`, hold
  for `p = 0`, and depend on `A` and `b` only.
* `TauCeti.ButcherTableau.treeConditions_one_iff`,
  `TauCeti.ButcherTableau.treeConditions_two_iff`: through order one they are `∑ b_i = 1`, and
  through order two also `∑ b_i (A 𝟙)_i = 1 / 2`.
* `TauCeti.ButcherTableau.TreeConditions.sum_b_mul_sum_pow`,
  `TauCeti.ButcherTableau.TreeConditions.dotProduct_pow_mulVec_one`: the conditions of the bushy
  and of the tall trees.
* `TauCeti.ButcherTableau.TreeConditions.dotProduct_pow_mulVec_stageWeight`: the conditions of the
  trees with `k` unary roots, as values of `bᵀ A ^ k` on the vectors of stage weights.
* `TauCeti.ButcherTableau.treeConditions_of_graft`: a criterion for the tree conditions by a
  predicate on vectors that is preserved by grafting branches onto the root.
* `TauCeti.ButcherTableau.TreeConditions.simplifyingB`,
  `TauCeti.ButcherTableau.quadrature_of_treeConditions`: under `c = A 𝟙`, the tree conditions
  through `p` give `B(p)` and `bᵀ A^(k - 1) 𝟙 = 1 / k!` for `1 ≤ k ≤ p`.
* `TauCeti.ButcherTableau.TreeConditions.sum_b_mul_sum_pow_mul_sum`: the condition of the tree
  whose root has `k` leaves and one child with `q` leaves.
* `TauCeti.ButcherTableau.TreeConditions.simplifyingC`: for nodes `c = A 𝟙` and `η ≥ s - 1`, the
  tree conditions through `s + η` give `C(η)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Theorem II.2.13, p. 153, and Section II.7, p. 208.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Theorem 315A, p. 175, and the proof of Theorem 324A, p. 200.
-/

public section

open Finset Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The tree conditions through `p`: the elementary weight of every rooted tree with at most `p`
vertices is the reciprocal of its density, `Φ(t) = 1 / γ(t)`. -/
def TreeConditions (p : ℕ) : Prop := ∀ t : ButcherTree, t.order ≤ p → t.weight T = 1 / t.density

variable {T} {p : ℕ}

/-- Unfolds `TauCeti.ButcherTableau.TreeConditions`. -/
theorem treeConditions_iff :
    T.TreeConditions p ↔ ∀ t : ButcherTree, t.order ≤ p → t.weight T = 1 / t.density :=
  Iff.rfl

/-- The tree conditions are antitone in `p`. -/
theorem TreeConditions.mono {p' : ℕ} (hT : T.TreeConditions p) (hp : p' ≤ p) :
    T.TreeConditions p' :=
  fun t ht ↦ hT t (ht.trans hp)

variable (T) in
/-- The tree conditions through `0` hold for every tableau: there is no tree without vertices. -/
@[simp]
theorem treeConditions_zero : T.TreeConditions 0 :=
  fun t ht ↦ absurd t.one_le_order (by omega)

/-- The tree conditions depend on the matrix `A` and the weights `b` only, not on the nodes
`c`. -/
theorem treeConditions_congr {T' : ButcherTableau s} (hA : T.A = T'.A) (hb : T.b = T'.b) :
    T.TreeConditions p ↔ T'.TreeConditions p := by
  simp only [treeConditions_iff, ButcherTree.weight_congr hA hb]

/-- The tree conditions through order one are the consistency condition `∑ i, b i = 1`. -/
theorem treeConditions_one_iff : T.TreeConditions 1 ↔ ∑ i, T.b i = 1 := by
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa using h (ButcherTree.node 0) (by simp)
  · obtain rfl := ButcherTree.order_eq_one_iff.1 (le_antisymm ht t.one_le_order)
    simp [h]

/-- The tree conditions through order two are `∑ i, b i = 1` and
`∑ i, b i * ∑ j, A i j = 1 / 2`. -/
theorem treeConditions_two_iff :
    T.TreeConditions 2 ↔ ∑ i, T.b i = 1 ∧ ∑ i, T.b i * ∑ j, T.A i j = 1 / 2 := by
  have h2 : (ButcherTree.tall 1).weight T = ∑ i, T.b i * ∑ j, T.A i j := by
    simpa [ButcherTree.bushy_one] using ButcherTree.weight_bushy T 1
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h t ht ↦ ?_⟩
  · simpa using h (ButcherTree.node 0) (by simp)
  · simpa [h2] using h (ButcherTree.tall 1) (by simp)
  · rcases Nat.lt_or_ge t.order 2 with h' | h'
    · obtain rfl := ButcherTree.order_eq_one_iff.1 (le_antisymm (by omega) t.one_le_order)
      simp [h.1]
    · obtain rfl := ButcherTree.order_eq_two_iff.1 (le_antisymm ht h')
      simp [h2, h.2]

/-- The conditions of the bushy trees: the tree conditions through `p` give
`∑ j, b j * (∑ l, A j l) ^ q = 1 / (q + 1)` for `q < p`. -/
theorem TreeConditions.sum_b_mul_sum_pow (hT : T.TreeConditions p) {q : ℕ} (hq : q < p) :
    ∑ j, T.b j * (∑ l, T.A j l) ^ q = 1 / (q + 1) := by
  rw [← ButcherTree.weight_bushy, hT _ (by rw [ButcherTree.order_bushy]; omega),
    ButcherTree.density_bushy, Nat.cast_succ]

/-- The conditions of the tall trees: the tree conditions through `p` give
`bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`. -/
theorem TreeConditions.dotProduct_pow_mulVec_one (hT : T.TreeConditions p) {k : ℕ} (hk : k < p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) = 1 / (k + 1).factorial := by
  rw [← ButcherTree.weight_tall, hT _ (by rw [ButcherTree.order_tall]; omega),
    ButcherTree.density_tall]

/-- The conditions of the trees with `k` unary roots: the tree conditions through `p` give
`bᵀ A ^ k Φ(t) = |t|! / ((|t| + k)! γ(t))` for the vector `Φ(t)` of the stage weights of a tree
with `|t| + k ≤ p`. -/
theorem TreeConditions.dotProduct_pow_mulVec_stageWeight (hT : T.TreeConditions p) {k : ℕ}
    {t : ButcherTree} (hk : t.order + k ≤ p) :
    T.b ⬝ᵥ (T.A ^ k *ᵥ t.out.stageWeight T) =
      t.order.factorial / ((t.order + k).factorial * t.density) := by
  rw [← ButcherTree.weight_iterate_unary, hT _ (by rwa [ButcherTree.order_iterate_unary]),
    ButcherTree.density_iterate_unary, ← Nat.factorial_mul_descFactorial (Nat.le_add_left k _),
    Nat.add_sub_cancel]
  have := Nat.factorial_ne_zero t.order
  push_cast
  field_simp

/-- If a predicate on vectors holds for `1` and is preserved by grafting branches, and the
normalised stage weights of the trees `ts` satisfy it, then so does the product of their
contributions to a common root. -/
private theorem exists_eq_prod_of_graft {P : ℕ → (Fin s → ℝ) → Prop} (h₀ : P 0 1)
    (h : ∀ m n v w, m + n + 1 < p → P m v → P n w →
      P (m + n + 1) ((m + 1 : ℝ) • T.A *ᵥ v * w))
    (ts : Multiset ButcherTree) (hp : (ts.map ButcherTree.order).sum < p)
    (hts : ∀ t ∈ ts, ∃ v, P (t.order - 1) v ∧
      ∀ i, t.density * t.out.stageWeight T i = t.order * v i) :
    ∃ v, P (ts.map ButcherTree.order).sum v ∧
      ∀ i, v i = (ts.map fun t ↦ t.density * ∑ j, T.A i j * t.out.stageWeight T j).prod := by
  induction ts using Multiset.induction_on with
  | empty => exact ⟨1, by simpa using h₀, by simp⟩
  | cons t ts ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at hp
    obtain ⟨w, hw, hwi⟩ := ih (by omega) fun u hu ↦ hts u (Multiset.mem_cons_of_mem hu)
    obtain ⟨v, hv, hvi⟩ := hts t (Multiset.mem_cons_self t ts)
    have ht := Nat.sub_add_cancel t.one_le_order
    refine ⟨((t.order - 1 : ℕ) + 1 : ℝ) • T.A *ᵥ v * w, ?_, fun i ↦ ?_⟩
    · convert h _ _ v w (by omega) hv hw using 1
      rw [Multiset.map_cons, Multiset.sum_cons]
      omega
    · rw [Multiset.map_cons, Multiset.prod_cons, ← hwi, ← Nat.cast_add_one, ht]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mulVec_apply_eq_sum, Finset.mul_sum,
        mul_left_comm _ (T.A i _), hvi]

/-- **A criterion for the tree conditions.** Normalise the vector of stage weights of a tree `t`
to `γ(t) Φ(t) / |t|`. The tree with one vertex gives the constant vector `1`, and grafting a tree
with `m + 1` vertices and vector `v` onto the root of a tree with vector `w` gives the vector
`(m + 1) (A v) w`. So if a predicate `P n` on vectors holds for `1` at `n = 0`, is preserved by
grafting, and implies `bᵀ v = 1 / (n + 1)` for `n < p`, then the tree conditions through `p`
hold. -/
theorem treeConditions_of_graft {P : ℕ → (Fin s → ℝ) → Prop} (h₀ : P 0 1)
    (h : ∀ m n v w, m + n + 1 < p → P m v → P n w →
      P (m + n + 1) ((m + 1 : ℝ) • T.A *ᵥ v * w))
    (hb : ∀ n < p, ∀ v, P n v → T.b ⬝ᵥ v = 1 / (n + 1)) : T.TreeConditions p := by
  have key (t : ButcherTree) : t.order ≤ p → ∃ v, P (t.order - 1) v ∧
      ∀ i, t.density * t.out.stageWeight T i = t.order * v i := by
    induction t using ButcherTree.induction_on with
    | h ts ih =>
      intro hp
      rw [ButcherTree.order_node] at hp
      obtain ⟨v, hv, hvi⟩ := exists_eq_prod_of_graft h₀ h ts (by omega) fun t ht ↦ ih t ht
        (by have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ButcherTree.order ht); omega)
      refine ⟨v, by simpa using hv, fun i ↦ ?_⟩
      rw [hvi, Multiset.prod_map_mul, ButcherTree.stageWeight_out_node]
      simp [mul_assoc, Nat.cast_multiset_prod, Multiset.map_map]
  refine treeConditions_iff.2 fun t ht ↦ ?_
  obtain ⟨v, hv, hvi⟩ := key t ht
  have h1 := t.one_le_order
  have hsum := hb _ (by omega) v hv
  rw [← Nat.cast_add_one, Nat.sub_add_cancel h1, eq_div_iff (Nat.cast_ne_zero.2 (by omega))] at hsum
  rw [eq_div_iff (Nat.cast_ne_zero.2 t.density_pos.ne'), ButcherTree.weight_def,
    OrderedTree.weight_def, ← hsum, dotProduct, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by linear_combination T.b i * hvi i

/-- Under the row-sum condition `c = A 𝟙`, the tree conditions through `p` give the quadrature
conditions `B(p)`. -/
theorem TreeConditions.simplifyingB (hc : ∀ i, T.c i = ∑ j, T.A i j) (hT : T.TreeConditions p) :
    T.SimplifyingB p :=
  simplifyingB_iff.2 fun q hq ↦ by simp only [hc, hT.sum_b_mul_sum_pow hq]

/-- Under the row-sum condition `c = A 𝟙`, the tree conditions through `p` give the quadrature
conditions `∑ i, b i * c i ^ q = 1 / (q + 1)` for `q < p`, from the bushy trees, and
`bᵀ A ^ (k - 1) 𝟙 = 1 / k!` for `1 ≤ k ≤ p`, from the tall trees. -/
theorem quadrature_of_treeConditions (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hp : T.TreeConditions p) :
    (∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1)) ∧
      ∀ k, 1 ≤ k → k ≤ p → T.b ⬝ᵥ (T.A ^ (k - 1) *ᵥ fun _ ↦ 1) = 1 / k.factorial := by
  refine ⟨simplifyingB_iff.1 (hp.simplifyingB hc), fun k hk hkp ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hp.dotProduct_pow_mulVec_one (Nat.lt_of_succ_le hkp)

/-- The condition of the tree whose root has `k` leaves and one child with `q` leaves: the tree
conditions through `p` give
`∑ i, b i * (∑ l, A i l) ^ k * ∑ j, A i j * (∑ l, A j l) ^ q = 1 / ((q + 1) * (k + q + 2))` for
`k + q + 2 ≤ p`. -/
theorem TreeConditions.sum_b_mul_sum_pow_mul_sum (hT : T.TreeConditions p) {k q : ℕ}
    (hkq : k + q + 2 ≤ p) :
    ∑ i, T.b i * (∑ l, T.A i l) ^ k * ∑ j, T.A i j * (∑ l, T.A j l) ^ q =
      1 / (((q : ℝ) + 1) * (k + q + 2)) := by
  let t : ButcherTree :=
    ButcherTree.node (ButcherTree.bushy q ::ₘ Multiset.replicate k (ButcherTree.node 0))
  have horder : t.order = k + q + 2 := by
    simp [t]
    ring
  have hdensity : (t.density : ℝ) = (q + 1) * (k + q + 2) := by
    simp [t]
    ring
  have hweight : t.weight T =
      ∑ i, T.b i * (∑ l, T.A i l) ^ k * ∑ j, T.A i j * (∑ l, T.A j l) ^ q := by
    rw [ButcherTree.weight_node]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Multiset.map_cons, Multiset.prod_cons, ButcherTree.stageWeight_out_bushy,
      Multiset.map_replicate, Multiset.prod_replicate, ButcherTree.stageWeight_out_node,
      Multiset.map_zero, Multiset.prod_zero, mul_one]
    ring
  rw [← hweight, treeConditions_iff.1 hT t (horder.trans_le hkq), hdensity]

/-- **The tree conditions give the simplifying assumption `C(η)`.** If an `s`-stage tableau with
nodes `c = A 𝟙` satisfies the tree conditions through `s + η` with `η ≥ s - 1`, then it satisfies
`C(η)`: order `2 s` gives `C(s)`, and order `2 s - 1` gives `C(s - 1)`. -/
theorem TreeConditions.simplifyingC {η : ℕ} (hT : T.TreeConditions (s + η)) (hη : s ≤ η + 1)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) : T.SimplifyingC η := by
  -- The quadrature conditions make the nodes distinct and the weights positive.
  have hB : T.SimplifyingB (2 * s - 1) := (hT.simplifyingB hc).mono (by omega)
  refine simplifyingC_iff.2 fun q hq i ↦ ?_
  have hzero : (fun i ↦ T.b i * (∑ j, T.A i j * T.c j ^ q - T.c i ^ (q + 1) / (q + 1))) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hB.injective_c fun k ↦ ?_
    have h₁ := hT.sum_b_mul_sum_pow_mul_sum (k := k) (q := q) (by omega)
    have h₂ := simplifyingB_iff.1 (hT.simplifyingB hc) (k + (q + 1)) (by omega)
    simp only [← hc] at h₁
    calc ∑ i, T.b i * (∑ j, T.A i j * T.c j ^ q - T.c i ^ (q + 1) / (q + 1)) * T.c i ^ (k : ℕ)
        = ∑ i, T.b i * T.c i ^ (k : ℕ) * ∑ j, T.A i j * T.c j ^ q -
            (∑ i, T.b i * T.c i ^ ((k : ℕ) + (q + 1))) / (q + 1) := by
          rw [sum_div, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
          rw [h₁, h₂]
          push_cast
          field_simp
          ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 (congrFun hzero i)).resolve_left (hB.b_pos i).ne')

end ButcherTableau

end TauCeti
