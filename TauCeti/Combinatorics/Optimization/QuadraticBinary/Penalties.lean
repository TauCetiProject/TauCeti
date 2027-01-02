/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Optimization.QuadraticBinary.ExactCover
import TauCeti.Order.Filter.Extr

/-!
# Number partitioning and graph coloring as quadratic binary optimization

This file develops the Ising and QUBO penalty formulations of two combinatorial optimization
problems (Lucas 2014, Sections 2.1 and 6.1):

* **Number partitioning** (`TauCeti.ising_vecMulVec`, `TauCeti.ising_vecMulVec_self`,
  `TauCeti.ising_vecMulVec_self_eq_zero_iff`, `TauCeti.isMinOn_ising_vecMulVec_self_iff`): for
  weights `a : ι → ℝ`, the field-free Ising energy with rank-one coupling matrix `a aᵀ` satisfies
  `ising (Matrix.vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2`. It is nonnegative, vanishes
  precisely at perfect partitions (where the two part sums agree), and is minimized precisely by
  the partitions of least imbalance `|∑ i, a i * spin x i|`.
* **Graph coloring** (`SimpleGraph.coloringEnergy`, `SimpleGraph.coloringQuboMatrix`,
  `SimpleGraph.coloringEnergy_eq_qubo_add_const`, `SimpleGraph.coloringEnergy_eq_zero_iff`,
  `SimpleGraph.isMinOn_coloringEnergy_iff`): for a simple graph `G` on `ι` and a finite color
  type `α`, the one-hot penalty
  `∑ v, (1 - ∑ c, bit x (v, c)) ^ 2 + (1 / 2) * ∑ u, ∑ v, if G.Adj u v then ... else 0`
  equals `qubo (G.coloringQuboMatrix α) x + Fintype.card ι`, is nonnegative, and vanishes
  precisely at the one-hot encodings of proper `α`-colorings `col : G.Coloring α`.

## Main definitions

* `SimpleGraph.coloringEnergy`: the one-hot QUBO penalty for coloring a simple graph `G`.
* `SimpleGraph.coloringQuboMatrix`: the explicit symmetric QUBO matrix realizing
  `G.coloringEnergy` up to the constant `Fintype.card ι`.

## Main results

* `TauCeti.ising_vecMulVec`, `TauCeti.ising_vecMulVec_self`: rank-one Ising energy factorization
  and `ising (vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2`.
* `TauCeti.ising_vecMulVec_self_eq_zero_iff`: zero Ising energy iff the two part sums are equal.
* `TauCeti.isMinOn_ising_vecMulVec_self_iff`: minimizers are the partitions of least imbalance.
* `SimpleGraph.coloringEnergy_eq_qubo_add_const`: `G.coloringEnergy x = qubo Q x + card ι`.
* `SimpleGraph.coloringEnergy_eq_zero_iff`: `G.coloringEnergy x = 0` iff `x` encodes a proper
  coloring of `G`.
* `SimpleGraph.isMinOn_coloringEnergy_iff`: when `G` admits a proper `α`-coloring, minimizers
  are precisely the encodings of proper `α`-colorings.

## References

* A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014), 5,
  arXiv:1302.5843, Section 2.1 (equation (6)) and Section 6.1 (equation (51)).
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

/-! ### Number partitioning -/

/-- The weighted spin sum over `s` is the difference between the false-part sum and the true-part
sum. -/
theorem sum_mul_spin_eq_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ι → Bool) :
    ∑ i ∈ s, a i * spin x i =
      (∑ i ∈ s with x i = false, a i) - ∑ i ∈ s with x i = true, a i := by
  simp only [spin_def, mul_ite, mul_neg_one, mul_one, sum_ite, sum_neg_distrib, Bool.not_eq_true]
  ring

section NumberPartitioning

variable {ι : Type*} [Fintype ι]

/-- The Ising energy with rank-one coupling matrix `a bᵀ` factors into the product of the two
weighted spin sums plus the external field contribution. -/
theorem ising_vecMulVec (a b h : ι → ℝ) (x : ι → Bool) :
    ising (vecMulVec a b) h x =
      (∑ i, a i * spin x i) * (∑ j, b j * spin x j) + ∑ i, h i * spin x i := by
  rw [ising_def, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by simp only [vecMulVec_apply]; ring

/-- The field-free Ising energy with rank-one coupling `a aᵀ` is the squared imbalance
`(∑ i, a i * spin x i) ^ 2` of the partition `x`. -/
theorem ising_vecMulVec_self (a : ι → ℝ) (x : ι → Bool) :
    ising (vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2 := by
  simp [ising_vecMulVec, sq]

/-- The number-partitioning Ising energy is always nonnegative. -/
theorem ising_vecMulVec_self_nonneg (a : ι → ℝ) (x : ι → Bool) :
    0 ≤ ising (vecMulVec a a) 0 x := by
  rw [ising_vecMulVec_self]
  exact sq_nonneg _

/-- The number-partitioning Ising energy vanishes if and only if the two part sums are equal. -/
theorem ising_vecMulVec_self_eq_zero_iff (a : ι → ℝ) (x : ι → Bool) :
    ising (vecMulVec a a) 0 x = 0 ↔
      ∑ i with x i = false, a i = ∑ i with x i = true, a i := by
  rw [ising_vecMulVec_self, sq_eq_zero_iff, sum_mul_spin_eq_sub, sub_eq_zero]

/-- A configuration minimizes the number-partitioning Ising energy if and only if it minimizes the
absolute imbalance `|∑ i, a i * spin x i|`. -/
theorem isMinOn_ising_vecMulVec_self_iff (a : ι → ℝ) (x : ι → Bool) :
    IsMinOn (ising (vecMulVec a a) 0) Set.univ x ↔
      ∀ z : ι → Bool, |∑ i, a i * spin x i| ≤ |∑ i, a i * spin z i| := by
  simp only [isMinOn_univ_iff, ising_vecMulVec_self, sq_le_sq]

/-- When a perfect partition exists, the minimizers of the number-partitioning Ising energy are
precisely the perfect partitions. -/
theorem isMinOn_ising_vecMulVec_self_iff_eq_of_exists {a : ι → ℝ}
    (hex : ∃ z : ι → Bool, ∑ i with z i = false, a i = ∑ i with z i = true, a i)
    (x : ι → Bool) :
    IsMinOn (ising (vecMulVec a a) 0) Set.univ x ↔
      ∑ i with x i = false, a i = ∑ i with x i = true, a i := by
  rw [← isMaxOn_dual_iff,
    isMaxOn_univ_iff_eq (f := OrderDual.toDual ∘ ising (vecMulVec a a) 0) (M := OrderDual.toDual 0)
      (fun z ↦ OrderDual.toDual_le_toDual.mpr (ising_vecMulVec_self_nonneg a z))
      (hex.imp fun z hz ↦
        congrArg OrderDual.toDual ((ising_vecMulVec_self_eq_zero_iff a z).mpr hz)),
    Function.comp_apply, OrderDual.toDual.injective.eq_iff, ising_vecMulVec_self_eq_zero_iff]

end NumberPartitioning

end TauCeti

namespace SimpleGraph

/-! ### Graph coloring -/

section Coloring

open TauCeti

variable {ι : Type*} (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The QUBO coefficient matrix whose quadratic form realizes `G.coloringEnergy` up to the
additive constant `Fintype.card ι`. -/
def coloringQuboMatrix [DecidableEq ι] (α : Type*) [DecidableEq α] :
    Matrix (ι × α) (ι × α) ℝ :=
  Matrix.of (fun p q ↦ if p.fst = q.fst then (if p.snd = q.snd then -1 else 1) else 0) +
    Matrix.of (fun p q ↦ if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0)

/-- The entry formula of `coloringQuboMatrix`. -/
theorem coloringQuboMatrix_apply [DecidableEq ι] (α : Type*) [DecidableEq α] (p q : ι × α) :
    G.coloringQuboMatrix α p q =
      (if p.fst = q.fst then (if p.snd = q.snd then -1 else 1) else 0) +
        if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0 :=
  (rfl)

/-- Every diagonal entry of `coloringQuboMatrix` is `-1`. -/
@[simp]
theorem coloringQuboMatrix_apply_self [DecidableEq ι] (α : Type*) [DecidableEq α] (p : ι × α) :
    G.coloringQuboMatrix α p p = -1 := by
  simp [coloringQuboMatrix_apply]

/-- The graph-coloring QUBO matrix is symmetric. -/
theorem isSymm_coloringQuboMatrix [DecidableEq ι] (α : Type*) [DecidableEq α] :
    (G.coloringQuboMatrix α).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, coloringQuboMatrix_apply, eq_comm (a := q.fst),
    eq_comm (a := q.snd), G.adj_comm]

private theorem coloringEdgeTerm_nonneg {α : Type*} [Fintype α] (x : ι × α → Bool) (u v : ι) :
    0 ≤ if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0 := by
  split_ifs
  · exact sum_nonneg fun c _ ↦ mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (v, c))
  · exact le_rfl

variable [Fintype ι]

/-- The one-hot penalty function for coloring a simple graph `G` with colors from `α`: penalizes
vertices whose assigned color count differs from `1`, plus adjacent vertices sharing a color
(counted once per unordered edge). -/
def coloringEnergy {α : Type*} [Fintype α] (x : ι × α → Bool) : ℝ :=
  ∑ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 +
    (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
      if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0

/-- The defining formula of `coloringEnergy`. -/
theorem coloringEnergy_def {α : Type*} [Fintype α] (x : ι × α → Bool) :
    G.coloringEnergy x =
      ∑ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 +
        (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
          if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0 :=
  (rfl)

omit G [DecidableRel G.Adj] in
private theorem sum_one_sub_sq_eq_qubo [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] (x : ι × α → Bool) :
    ∑ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 =
      qubo (Matrix.of fun p q : ι × α ↦
        if p.fst = q.fst then (if p.snd = q.snd then (-1 : ℝ) else 1) else 0) x +
        Fintype.card ι := by
  have hcnt (v : ι) :
      (#{p : ι × α | x p ∧ v ∈ ({p.fst} : Finset ι)} : ℝ) = ∑ c : α, bit x (v, c) := by
    have hfilt : (univ.filter fun p : ι × α ↦ x p ∧ v ∈ ({p.fst} : Finset ι)) =
        (univ.filter fun p : ι × α ↦ v ∈ ({p.fst} : Finset ι)).filter fun p ↦ x p := by
      rw [filter_filter]
      exact filter_congr fun _ _ ↦ and_comm
    rw [hfilt, ← sum_bit_eq_card_filter, sum_filter, Fintype.sum_prod_type]
    simp only [mem_singleton, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hid : ∑ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 =
      exactCoverEnergy (fun p : ι × α ↦ ({p.fst} : Finset ι)) 1 0 x := by
    simp only [exactCoverEnergy_def, hcnt, one_mul, zero_mul, add_zero]
  have hmat :
      (1 : ℝ) • Matrix.of (fun p q : ι × α ↦ (#(({p.fst} : Finset ι) ∩ {q.fst}) : ℝ)) -
          Matrix.diagonal (fun p : ι × α ↦ 2 * (1 : ℝ) * #({p.fst} : Finset ι) - 0) =
        Matrix.of fun p q : ι × α ↦
          if p.fst = q.fst then (if p.snd = q.snd then (-1 : ℝ) else 1) else 0 := by
    ext ⟨u, c⟩ ⟨v, c'⟩
    by_cases huv : u = v <;> by_cases hcc : c = c' <;> simp [huv, hcc]
    norm_num
  rw [hid, exactCoverEnergy_eq_qubo_add_const, hmat, one_mul]

private theorem sum_adj_eq_qubo {α : Type*} [Fintype α] [DecidableEq α] (x : ι × α → Bool) :
    (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
        (if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0) =
      qubo (Matrix.of fun p q : ι × α ↦
        if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0) x := by
  simp only [qubo_def, Matrix.of_apply, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [huv, ↓reduceIte, and_true, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_eq_single c (fun c' _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    simp only [↓reduceIte, mul_assoc]
  · simp [huv]

/-- The graph-coloring penalty is a quadratic pseudo-Boolean function plus `Fintype.card ι`. -/
theorem coloringEnergy_eq_qubo_add_const [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] (x : ι × α → Bool) :
    G.coloringEnergy x = qubo (G.coloringQuboMatrix α) x + Fintype.card ι := by
  rw [coloringEnergy_def, coloringQuboMatrix, qubo_add, sum_one_sub_sq_eq_qubo, G.sum_adj_eq_qubo]
  ring

/-- The graph-coloring penalty is always nonnegative. -/
theorem coloringEnergy_nonneg {α : Type*} [Fintype α] (x : ι × α → Bool) :
    0 ≤ G.coloringEnergy x := by
  rw [coloringEnergy_def]
  exact add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by norm_num) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      G.coloringEdgeTerm_nonneg x u v))

private theorem exists_coloring_of_vert_edge_zero {α : Type*} [Fintype α] {x : ι × α → Bool}
    (hvert : ∀ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 = 0)
    (hedge : ∀ u : ι, ∑ v : ι,
      (if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0) = 0) :
    ∃ col : G.Coloring α, ∀ v c, x (v, c) = true ↔ col v = c := by
  have hex (v : ι) : ∃! c : α, x (v, c) = true := by
    have hv : ∑ c : α, bit (fun c ↦ x (v, c)) c = 1 := by
      simpa only [bit_def] using (sub_eq_zero.mp (sq_eq_zero_iff.mp (hvert v))).symm
    rw [sum_bit_eq_card_filter, Nat.cast_eq_one, card_eq_one_iff_existsUnique] at hv
    simpa only [mem_filter, mem_univ, true_and] using hv
  choose col hcol_true hcol_uniq using hex
  have hvalid : ∀ {u v : ι}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hu0 := hedge u
    rw [sum_eq_zero_iff_of_nonneg fun w _ ↦ G.coloringEdgeTerm_nonneg x u w] at hu0
    have huv0 := hu0 v (mem_univ v)
    simp only [huv, ↓reduceIte] at huv0
    rw [sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (v, c))] at huv0
    have hc0 := huv0 (col u) (mem_univ _)
    rw [bit_of_true (hcol_true u), bit_of_true (heq ▸ hcol_true v)] at hc0
    norm_num at hc0
  exact ⟨Coloring.mk col hvalid, fun v c ↦
    ⟨fun h ↦ (hcol_uniq v c h).symm, fun h ↦ h ▸ hcol_true v⟩⟩

/-- The graph-coloring penalty vanishes if and only if `x` is the one-hot encoding of a proper
`α`-coloring of `G`. -/
theorem coloringEnergy_eq_zero_iff {α : Type*} [Fintype α] (x : ι × α → Bool) :
    G.coloringEnergy x = 0 ↔
      ∃ col : G.Coloring α, ∀ v c, x (v, c) = true ↔ col v = c := by
  have h1nn : 0 ≤ ∑ v : ι, (1 - ∑ c : α, bit x (v, c)) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
      (if G.Adj u v then ∑ c : α, bit x (u, c) * bit x (v, c) else 0) :=
    mul_nonneg (by norm_num) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      G.coloringEdgeTerm_nonneg x u v)
  rw [coloringEnergy_def, add_eq_zero_iff_of_nonneg_left h1nn h2nn,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ G.coloringEdgeTerm_nonneg x u v]
  refine ⟨fun ⟨hvert, hedge⟩ ↦ G.exists_coloring_of_vert_edge_zero
    (fun v ↦ hvert v (mem_univ v)) (fun u ↦ hedge u (mem_univ u)), ?_⟩
  rintro ⟨col, hcol⟩
  refine ⟨fun v _ ↦ ?_, fun u _ ↦ sum_eq_zero fun v _ ↦ ?_⟩
  · have hsum : ∑ c : α, bit x (v, c) = 1 := by
      rw [sum_eq_single (col v) (fun c _ hne ↦ bit_of_false <|
        Bool.eq_false_iff.mpr fun h ↦ hne ((hcol v c).mp h).symm) (by simp),
        bit_of_true ((hcol v (col v)).mpr rfl)]
    rw [hsum, sub_self, zero_pow two_ne_zero]
  · split_ifs with huv
    · refine sum_eq_zero fun c _ ↦ ?_
      by_cases huc : col u = c
      · have hvc : col v ≠ c := fun h ↦ col.valid huv (huc.trans h.symm)
        rw [bit_of_false (Bool.eq_false_iff.mpr (mt (hcol v c).mp hvc)), mul_zero]
      · rw [bit_of_false (Bool.eq_false_iff.mpr (mt (hcol u c).mp huc)), zero_mul]
    · rfl

/-- The one-hot encoding of any proper `α`-coloring has zero coloring energy. -/
@[simp]
theorem coloringEnergy_decide_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (col : G.Coloring α) :
    G.coloringEnergy (fun p ↦ decide (col p.fst = p.snd)) = 0 :=
  (G.coloringEnergy_eq_zero_iff _).mpr ⟨col, fun _ _ ↦ decide_eq_true_iff⟩

/-- When `G` admits a proper `α`-coloring, the global minimizers of `G.coloringEnergy` are
precisely the one-hot encodings of proper `α`-colorings. -/
theorem isMinOn_coloringEnergy_iff {α : Type*} [Fintype α]
    (hcol : Nonempty (G.Coloring α)) (x : ι × α → Bool) :
    IsMinOn G.coloringEnergy Set.univ x ↔
      ∃ col : G.Coloring α, ∀ v c, x (v, c) = true ↔ col v = c := by
  classical
  obtain ⟨col⟩ := hcol
  rw [← isMaxOn_dual_iff,
    isMaxOn_univ_iff_eq (f := OrderDual.toDual ∘ G.coloringEnergy) (M := OrderDual.toDual 0)
      (fun z ↦ OrderDual.toDual_le_toDual.mpr (G.coloringEnergy_nonneg z))
      ⟨_, congrArg OrderDual.toDual (G.coloringEnergy_decide_eq_zero col)⟩,
    Function.comp_apply, OrderDual.toDual.injective.eq_iff, G.coloringEnergy_eq_zero_iff]

/-- Global minimizers of `G.coloringEnergy` are the same as global minimizers of its QUBO
objective `qubo (G.coloringQuboMatrix α)`. -/
theorem isMinOn_coloringEnergy_iff_isMinOn_qubo [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] (x : ι × α → Bool) :
    IsMinOn G.coloringEnergy Set.univ x ↔
      IsMinOn (qubo (G.coloringQuboMatrix α)) Set.univ x := by
  rw [funext G.coloringEnergy_eq_qubo_add_const, isMinOn_add_const]

end Coloring

end SimpleGraph
