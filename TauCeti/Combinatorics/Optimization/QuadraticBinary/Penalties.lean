/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number partitioning and graph colouring as quadratic binary optimization

This file develops the Ising and QUBO penalty formulations of two combinatorial optimization
problems (Lucas 2014, Sections 2.1 and 6.1):

* **Number partitioning** (`TauCeti.ising_vecMulVec_self`,
  `TauCeti.ising_vecMulVec_self_eq_zero_iff`, `TauCeti.isMinOn_ising_vecMulVec_self_iff`): for
  weights `a : ι → ℝ`, the field-free Ising energy with rank-one coupling matrix `a aᵀ` satisfies
  `ising (Matrix.vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2`. It is nonnegative, vanishes
  precisely at perfect partitions (where the two part sums agree), and is minimized precisely by
  the partitions of least imbalance `|∑ i, a i * spin x i|`.
* **Graph `k`-colouring** (`SimpleGraph.coloringEnergy`,
  `SimpleGraph.coloringEnergy_eq_qubo_add_const`, `SimpleGraph.coloringEnergy_eq_zero_iff`,
  `SimpleGraph.isMinOn_coloringEnergy_iff`): for a simple graph `G` on `ι` and `k` colours, the
  one-hot penalty
  `∑ v, (1 - ∑ c, bit x (v, c)) ^ 2 + (1 / 2) * ∑ u, ∑ v, if G.Adj u v then ... else 0`
  is a quadratic pseudo-Boolean function plus `Fintype.card ι`, is nonnegative, and vanishes
  precisely at the one-hot encodings `fun p ↦ decide (col p.fst = p.snd)` of proper `k`-colourings
  `col : G.Coloring (Fin k)`.

## Main definitions

* `SimpleGraph.coloringEnergy`: the one-hot QUBO penalty for `k`-colouring a simple graph `G`.
* `SimpleGraph.coloringQuboMatrix`: the explicit QUBO matrix realizing `coloringEnergy G k` up to
  the constant `Fintype.card ι`.

## Main results

* `TauCeti.ising_vecMulVec_self`: `ising (vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2`.
* `TauCeti.ising_vecMulVec_self_eq_zero_iff`: zero Ising energy iff the two part sums are equal.
* `TauCeti.isMinOn_ising_vecMulVec_self_iff`: minimizers are the partitions of least imbalance.
* `SimpleGraph.coloringEnergy_eq_qubo_add_const`: `coloringEnergy G k x = qubo Q x + card ι`.
* `SimpleGraph.coloringEnergy_eq_zero_iff`: `coloringEnergy G k x = 0` iff `x` encodes a proper
  `k`-colouring of `G`.
* `SimpleGraph.isMinOn_coloringEnergy_iff`: when `G` is `k`-colourable, minimizers are precisely
  the encodings of proper `k`-colourings.

## References

* A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014), 5,
  arXiv:1302.5843, Section 2.1 (equation (6)) and Section 6.1 (equation (51)).
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

/-! ### Number partitioning -/

section NumberPartitioning

variable {ι : Type*} [Fintype ι]

/-- The rank-one field-free Ising energy with coupling `a aᵀ` is the squared imbalance
`(∑ i, a i * spin x i) ^ 2` of the partition `x`. -/
theorem ising_vecMulVec_self (a : ι → ℝ) (x : ι → Bool) :
    ising (vecMulVec a a) 0 x = (∑ i, a i * spin x i) ^ 2 := by
  simp only [ising_def, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, vecMulVec_apply, sq,
    sum_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- The weighted spin sum is the difference between the false-part sum and the true-part sum. -/
theorem sum_mul_spin_eq_sub (a : ι → ℝ) (x : ι → Bool) :
    ∑ i, a i * spin x i = (∑ i with x i = false, a i) - ∑ i with x i = true, a i := by
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ x i = false)]
  have h1 : ∑ i ∈ univ.filter (fun i ↦ x i = false), a i * spin x i =
      ∑ i with x i = false, a i :=
    sum_congr rfl fun i hi ↦ by rw [spin_of_false (mem_filter.mp hi).2, mul_one]
  have h2 : ∑ i ∈ univ.filter (fun i ↦ ¬x i = false), a i * spin x i =
      -(∑ i with x i = true, a i) := by
    have hfilt : univ.filter (fun i ↦ ¬x i = false) = univ.filter (fun i ↦ x i = true) := by
      ext i
      cases x i <;> simp
    rw [hfilt, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi ↦ by rw [spin_of_true (mem_filter.mp hi).2]; ring
  rw [h1, h2, sub_eq_add_neg]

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
  simp only [isMinOn_univ_iff, ising_vecMulVec_self]
  refine forall_congr' fun z ↦ ?_
  rw [← sq_abs (∑ i, a i * spin x i), ← sq_abs (∑ i, a i * spin z i),
    sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]

/-- When a perfect partition exists, the minimizers of the number-partitioning Ising energy are
precisely the perfect partitions. -/
theorem isMinOn_ising_vecMulVec_self_iff_eq_of_exists {a : ι → ℝ}
    (hex : ∃ z : ι → Bool, ∑ i with z i = false, a i = ∑ i with z i = true, a i) (x : ι → Bool) :
    IsMinOn (ising (vecMulVec a a) 0) Set.univ x ↔
      ∑ i with x i = false, a i = ∑ i with x i = true, a i := by
  rw [← ising_vecMulVec_self_eq_zero_iff]
  constructor
  · intro hmin
    obtain ⟨z, hz⟩ := hex
    have hle : ising (vecMulVec a a) 0 x ≤ ising (vecMulVec a a) 0 z := hmin (Set.mem_univ z)
    rw [(ising_vecMulVec_self_eq_zero_iff a z).mpr hz] at hle
    exact le_antisymm hle (ising_vecMulVec_self_nonneg a x)
  · intro hx z _
    rw [hx]
    exact ising_vecMulVec_self_nonneg a z

end NumberPartitioning

end TauCeti

namespace SimpleGraph

/-! ### Graph `k`-colouring -/

section Coloring

open TauCeti

variable {ι : Type*} [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The one-hot penalty function for `k`-colouring a simple graph `G`: penalizes vertices whose
assigned colour count differs from `1`, plus adjacent vertices sharing a colour (counted once per
unordered edge). -/
def coloringEnergy (k : ℕ) (x : ι × Fin k → Bool) : ℝ :=
  ∑ v : ι, (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 +
    (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι, if G.Adj u v then ∑ c : Fin k, bit x (u, c) * bit x (v, c)
      else 0

/-- The defining formula of `coloringEnergy`. -/
theorem coloringEnergy_def (k : ℕ) (x : ι × Fin k → Bool) :
    G.coloringEnergy k x =
      ∑ v : ι, (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 +
        (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
          if G.Adj u v then ∑ c : Fin k, bit x (u, c) * bit x (v, c) else 0 :=
  (rfl)

/-- The QUBO coefficient matrix whose quadratic form realizes `G.coloringEnergy k` up to the
additive constant `Fintype.card ι`. -/
def coloringQuboMatrix [DecidableEq ι] (k : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℝ :=
  Matrix.of fun p q ↦
    (if p.fst = q.fst then (if p.snd = q.snd then -1 else 1) else 0) +
      if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0

private theorem sum_one_sub_sq_eq_qubo [DecidableEq ι] (k : ℕ) (x : ι × Fin k → Bool) :
    ∑ v : ι, (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 =
      (Fintype.card ι : ℝ) + ∑ p : ι × Fin k, ∑ q : ι × Fin k,
        (if p.fst = q.fst then (if p.snd = q.snd then (-1 : ℝ) else 1) else 0) *
          bit x p * bit x q := by
  have hsingle (v : ι) :
      (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 =
        1 + ∑ c : Fin k, ∑ c' : Fin k,
          (if c = c' then (-1 : ℝ) else 1) * bit x (v, c) * bit x (v, c') := by
    have hsq : (∑ c : Fin k, bit x (v, c)) ^ 2 =
        ∑ c : Fin k, ∑ c' : Fin k, bit x (v, c) * bit x (v, c') := by
      rw [sq, sum_mul]
      exact sum_congr rfl fun c _ ↦ mul_sum _ _ _
    have hdiag : ∑ c : Fin k, ∑ c' : Fin k,
        (if c = c' then (-2 : ℝ) else 0) * bit x (v, c) * bit x (v, c') =
        -2 * ∑ c : Fin k, bit x (v, c) := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [sum_eq_single c (fun c' _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      simp only [↓reduceIte, mul_assoc, bit_mul_bit]
    have hsplit : ∑ c : Fin k, ∑ c' : Fin k,
        (if c = c' then (-1 : ℝ) else 1) * bit x (v, c) * bit x (v, c') =
        (∑ c : Fin k, ∑ c' : Fin k, bit x (v, c) * bit x (v, c')) +
          ∑ c : Fin k, ∑ c' : Fin k,
            (if c = c' then (-2 : ℝ) else 0) * bit x (v, c) * bit x (v, c') := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hdiag, ← hsq]
    ring
  simp_rw [hsingle, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [sum_eq_single v (fun w _ hne ↦ by simp [Ne.symm hne]) (by simp)]
  simp only [↓reduceIte]

private theorem sum_adj_eq_qubo (k : ℕ) (x : ι × Fin k → Bool) :
    (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
        (if G.Adj u v then ∑ c : Fin k, bit x (u, c) * bit x (v, c) else 0) =
      ∑ p : ι × Fin k, ∑ q : ι × Fin k,
        (if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0) * bit x p * bit x q := by
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [huv, ↓reduceIte, and_true, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_eq_single c (fun c' _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    simp only [↓reduceIte, mul_assoc]
  · simp [huv]

/-- The graph-colouring penalty is a quadratic pseudo-Boolean function plus `Fintype.card ι`. -/
theorem coloringEnergy_eq_qubo_add_const [DecidableEq ι] (k : ℕ) (x : ι × Fin k → Bool) :
    G.coloringEnergy k x = qubo (G.coloringQuboMatrix k) x + Fintype.card ι := by
  rw [coloringEnergy_def, sum_one_sub_sq_eq_qubo, sum_adj_eq_qubo, qubo_def]
  have hadd : ∑ p : ι × Fin k, ∑ q : ι × Fin k,
      G.coloringQuboMatrix k p q * bit x p * bit x q =
      (∑ p : ι × Fin k, ∑ q : ι × Fin k,
        (if p.fst = q.fst then (if p.snd = q.snd then (-1 : ℝ) else 1) else 0) *
          bit x p * bit x q) +
      ∑ p : ι × Fin k, ∑ q : ι × Fin k,
        (if p.snd = q.snd ∧ G.Adj p.fst q.fst then (1 / 2 : ℝ) else 0) * bit x p * bit x q := by
    simp only [coloringQuboMatrix, Matrix.of_apply, add_mul, sum_add_distrib]
  rw [hadd]
  ring

private theorem bit_nonneg {α : Type*} (x : α → Bool) (a : α) : 0 ≤ bit x a := by
  rw [bit_def]
  split_ifs <;> norm_num

/-- The graph-colouring penalty is always nonnegative. -/
theorem coloringEnergy_nonneg (k : ℕ) (x : ι × Fin k → Bool) : 0 ≤ G.coloringEnergy k x := by
  rw [coloringEnergy_def]
  refine add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  refine mul_nonneg (by norm_num) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_)
  split_ifs
  · exact sum_nonneg fun c _ ↦ mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (v, c))
  · exact le_rfl

omit [Fintype ι] in
private theorem sum_bit_eq_one_iff {k : ℕ} {x : ι × Fin k → Bool} {v : ι} :
    ∑ c : Fin k, bit x (v, c) = 1 ↔ ∃! c : Fin k, x (v, c) = true := by
  have hsum : ∑ c : Fin k, bit x (v, c) =
      ((univ.filter fun c : Fin k ↦ x (v, c) = true).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    cases h : x (v, c) <;> simp [h]
  rw [hsum, Nat.cast_eq_one, card_eq_one]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
    · have : c ∈ univ.filter fun c : Fin k ↦ x (v, c) = true := by rw [hc]; simp
      exact (mem_filter.mp this).2
    · have : c' ∈ ({c} : Finset (Fin k)) := by rw [← hc]; exact mem_filter.mpr ⟨mem_univ _, hc'⟩
      exact mem_singleton.mp this
  · rintro ⟨c, hc, huniq⟩
    refine ⟨c, ?_⟩
    ext c'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨huniq c', fun h ↦ h ▸ hc⟩

private theorem exists_coloring_of_vert_edge_zero {k : ℕ} {x : ι × Fin k → Bool}
    (hvert : ∀ v ∈ (univ : Finset ι), (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 = 0)
    (hedge : ∀ u ∈ (univ : Finset ι), ∑ v : ι,
      (if G.Adj u v then ∑ c : Fin k, bit x (u, c) * bit x (v, c) else 0) = 0) :
    ∃ col : G.Coloring (Fin k), ∀ v c, x (v, c) = decide (col v = c) := by
  have hex : ∀ v : ι, ∃! c : Fin k, x (v, c) = true := fun v ↦
    sum_bit_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp (hvert v (mem_univ v)))).symm
  choose col hcol_true hcol_uniq using hex
  have hvalid : ∀ {u v : ι}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hu0 := hedge u (mem_univ u)
    rw [sum_eq_zero_iff_of_nonneg (fun w _ ↦ by
      split_ifs
      · exact sum_nonneg fun c _ ↦ mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (w, c))
      · exact le_rfl)] at hu0
    have huv0 := hu0 v (mem_univ v)
    simp only [huv, ↓reduceIte] at huv0
    rw [sum_eq_zero_iff_of_nonneg (fun c _ ↦ mul_nonneg (bit_nonneg x (u, c))
      (bit_nonneg x (v, c)))] at huv0
    have hc0 := huv0 (col u) (mem_univ _)
    rw [bit_of_true (hcol_true u), bit_of_true (heq ▸ hcol_true v)] at hc0
    norm_num at hc0
  refine ⟨Coloring.mk col hvalid, fun v c ↦ ?_⟩
  cases hx : x (v, c)
  · simp only [Bool.false_eq, decide_eq_false_iff_not]
    intro h
    have h' : col v = c := h
    rw [← h', hcol_true v] at hx
    exact Bool.noConfusion hx
  · simp only [Bool.true_eq, decide_eq_true_eq]
    exact (hcol_uniq v c hx).symm

/-- The graph-colouring penalty vanishes if and only if `x` is the one-hot encoding of a proper
`k`-colouring of `G`. -/
theorem coloringEnergy_eq_zero_iff (k : ℕ) (x : ι × Fin k → Bool) :
    G.coloringEnergy k x = 0 ↔
      ∃ col : G.Coloring (Fin k), ∀ v c, x (v, c) = decide (col v = c) := by
  have h1nn : 0 ≤ ∑ v : ι, (1 - ∑ c : Fin k, bit x (v, c)) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : ι, ∑ v : ι,
      (if G.Adj u v then ∑ c : Fin k, bit x (u, c) * bit x (v, c) else 0) :=
    mul_nonneg (by norm_num) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by
      split_ifs
      · exact sum_nonneg fun c _ ↦ mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (v, c))
      · exact le_rfl)
  have hadd0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b = 0 ↔ a = 0 ∧ b = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  rw [coloringEnergy_def, hadd0 h1nn h2nn,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg (fun u _ ↦ sum_nonneg fun v _ ↦ by
      split_ifs
      · exact sum_nonneg fun c _ ↦ mul_nonneg (bit_nonneg x (u, c)) (bit_nonneg x (v, c))
      · exact le_rfl)]
  refine ⟨fun ⟨hvert, hedge⟩ ↦ G.exists_coloring_of_vert_edge_zero hvert hedge, ?_⟩
  rintro ⟨col, hcol⟩
  refine ⟨fun v _ ↦ ?_, fun u _ ↦ sum_eq_zero fun v _ ↦ ?_⟩
  · have hsum : ∑ c : Fin k, bit x (v, c) = 1 :=
      sum_bit_eq_one_iff.mpr ⟨col v, by simp [hcol],
        fun c hc ↦ (show col v = c by simpa [hcol] using hc).symm⟩
    rw [hsum, sub_self, zero_pow two_ne_zero]
  · split_ifs with huv
    · refine sum_eq_zero fun c _ ↦ ?_
      by_cases huc : col u = c
      · have hvc : col v ≠ c := fun h ↦ col.valid huv (huc.trans h.symm)
        rw [bit_of_false (i := (v, c)) (by simp [hcol, hvc]), mul_zero]
      · rw [bit_of_false (i := (u, c)) (by simp [hcol, huc]), zero_mul]
    · rfl

/-- The one-hot encoding of any proper `k`-colouring has zero colouring energy. -/
theorem coloringEnergy_encodeColoring {k : ℕ} (col : G.Coloring (Fin k)) :
    G.coloringEnergy k (fun p ↦ decide (col p.fst = p.snd)) = 0 :=
  (G.coloringEnergy_eq_zero_iff k _).mpr ⟨col, fun _ _ ↦ rfl⟩

/-- When `G` admits a proper `k`-colouring, the global minimizers of `G.coloringEnergy k` are
precisely the one-hot encodings of proper `k`-colourings. -/
theorem isMinOn_coloringEnergy_iff {k : ℕ} (hcol : Nonempty (G.Coloring (Fin k)))
    (x : ι × Fin k → Bool) :
    IsMinOn (G.coloringEnergy k) Set.univ x ↔
      ∃ col : G.Coloring (Fin k), ∀ v c, x (v, c) = decide (col v = c) := by
  rw [← G.coloringEnergy_eq_zero_iff]
  constructor
  · intro hmin
    obtain ⟨col⟩ := hcol
    have hle : G.coloringEnergy k x ≤
        G.coloringEnergy k (fun p ↦ decide (col p.fst = p.snd)) := hmin (Set.mem_univ _)
    rw [G.coloringEnergy_encodeColoring col] at hle
    exact le_antisymm hle (G.coloringEnergy_nonneg k x)
  · intro hx z _
    rw [hx]
    exact G.coloringEnergy_nonneg k z

/-! ### Sharpness checks -/

-- For number partitioning with weights `(1, 1, 2)`, the partition `{0, 1} ⊔ {2}` has energy `0`.
example :
    TauCeti.ising (vecMulVec (![(1 : ℝ), 1, 2]) ![1, 1, 2]) 0 ![true, true, false] = 0 := by
  rw [TauCeti.ising_vecMulVec_self, Fin.sum_univ_three]
  norm_num [TauCeti.spin_def]

-- On the single edge `K₂` with `k = 1` colour (uncolourable), `coloringEnergy` never vanishes,
-- showing the `Nonempty (G.Coloring (Fin k))` hypothesis is necessary in
-- `isMinOn_coloringEnergy_iff`.
example (x : Fin 2 × Fin 1 → Bool) : (⊤ : SimpleGraph (Fin 2)).coloringEnergy 1 x ≠ 0 := by
  intro h
  obtain ⟨col, -⟩ := ((⊤ : SimpleGraph (Fin 2)).coloringEnergy_eq_zero_iff 1 x).mp h
  exact col.valid (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) (Subsingleton.elim _ _)

end Coloring

end SimpleGraph
