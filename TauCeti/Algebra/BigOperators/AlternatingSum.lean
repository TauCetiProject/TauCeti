/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Order.Filter.AtTopBot.BigOperators

/-!
# Alternating sums

This file gives a telescoping formula for alternating sums of consecutive pairs in an additive
commutative group, the evaluation of the alternating triangular double sum
`∑_{j = 0}^n ∑_{r ≤ j} (-1)^(j - r) = n / 2 + 1`, and the cancellation of alternating double sums
whose terms satisfy the simplicial identity, which is the combinatorial core of `d ∘ d = 0` for
alternating face map differentials. The first-edge correction anticommutes with the alternating
face sum (`TauCeti.sum_succAbove_firstEdge_add_eq_zero`).
It also provides finite Euler sums for explicitly supported
`ℤ`-graded families, including support independence, comparison with the alternating `finsum`,
additivity, and translation of the grading, and shows that these sums stabilise as the set of
degrees grows exactly when the family has finite support.
Finally, it relates the alternating sums `xₙ - xₙ₋₁ + ⋯ ± x₀`, which appear in the strong Morse
inequalities, to the Euler sums `x₀ - x₁ + ⋯ ± xₙ` and to each other, and computes an alternating
sum of a finitely supported sequence shifted up by `r` as `(-1)ʳ` times its alternating `finsum`.
The four signs `(-1)^((x + a) (y + b))` with `a, b ∈ {0, 1}` sum to `2`.
-/

public section

namespace TauCeti

variable {G : Type*} [AddCommGroup G]

/-! ### Finite Euler sums -/

/-- The Euler sum of a `ℤ`-indexed family over an explicit finite set of degrees. -/
def finiteEulerSum (f : ℤ → G) (s : Finset ℤ) : G :=
  ∑ n ∈ s, (n.negOnePow : ℤ) • f n

/-- A finite Euler sum is the alternating sum over its chosen finite set of degrees. -/
theorem finiteEulerSum_def (f : ℤ → G) (s : Finset ℤ) :
    finiteEulerSum f s = ∑ n ∈ s, (n.negOnePow : ℤ) • f n := by
  rw [finiteEulerSum]

@[simp]
theorem finiteEulerSum_empty (f : ℤ → G) : finiteEulerSum f ∅ = 0 := by
  simp [finiteEulerSum]

@[simp]
theorem finiteEulerSum_insert (f : ℤ → G) {s : Finset ℤ} {n : ℤ} (hn : n ∉ s) :
    finiteEulerSum f (insert n s) = (n.negOnePow : ℤ) • f n + finiteEulerSum f s := by
  simp [finiteEulerSum, hn]

/-- The Euler sum of a family concentrated in the degree `n` is `(-1)ⁿ` times its value there if
the chosen set of degrees contains `n`, and `0` otherwise. -/
@[simp]
theorem finiteEulerSum_single (n : ℤ) (a : G) (s : Finset ℤ) :
    finiteEulerSum (Pi.single n a) s = if n ∈ s then (n.negOnePow : ℤ) • a else 0 := by
  simp [finiteEulerSum, Pi.single_apply]

/-- Pointwise equal families have equal Euler sums over the same finite set. -/
theorem finiteEulerSum_congr {f g : ℤ → G} {s : Finset ℤ} (h : ∀ n ∈ s, f n = g n) :
    finiteEulerSum f s = finiteEulerSum g s := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [h n hn]

@[simp]
theorem finiteEulerSum_zero (s : Finset ℤ) : finiteEulerSum (fun _ ↦ (0 : G)) s = 0 := by
  simp [finiteEulerSum]

/-- Euler sums distribute over pointwise addition. -/
@[simp]
theorem finiteEulerSum_add (f g : ℤ → G) (s : Finset ℤ) :
    finiteEulerSum (fun n ↦ f n + g n) s = finiteEulerSum f s + finiteEulerSum g s := by
  simp only [finiteEulerSum, smul_add, Finset.sum_add_distrib]

/-- Two finite sets compute the same Euler sum of a family that vanishes in every degree lying in
only one of them; for instance, when both sets contain the support of the family. -/
theorem finiteEulerSum_eq_of_eq_zero (f : ℤ → G) {s t : Finset ℤ}
    (hs : ∀ n ∈ t, n ∉ s → f n = 0) (ht : ∀ n ∈ s, n ∉ t → f n = 0) :
    finiteEulerSum f s = finiteEulerSum f t := by
  rw [finiteEulerSum_def, finiteEulerSum_def]
  exact Finset.sum_congr_of_eq_on_inter (fun n hn hnt ↦ by rw [ht n hn hnt, smul_zero])
    (fun n hn hns ↦ by rw [hs n hn hns, smul_zero]) fun _ _ _ ↦ rfl

/-- The Euler sum of a family over a finite set of degrees outside which the family vanishes is its
alternating `finsum`. -/
theorem finiteEulerSum_eq_finsum (f : ℤ → G) {s : Finset ℤ} (hs : ∀ n ∉ s, f n = 0) :
    finiteEulerSum f s = ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • f n := by
  rw [finiteEulerSum_def]
  exact (finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.2 fun n hn ↦ by
    rw [hs n hn, smul_zero]).symm

/-- The Euler sums of a family have a common value over all sufficiently large finite sets of
degrees exactly when the family has finite support. -/
theorem eventuallyConst_finiteEulerSum_iff (f : ℤ → G) :
    Filter.EventuallyConst (finiteEulerSum f) Filter.atTop ↔ (Function.support f).Finite := by
  have hsupp : (Function.support fun n : ℤ ↦ (n.negOnePow : ℤ) • f n) = Function.support f := by
    ext n
    simp
  rw [funext (finiteEulerSum_def f), eventuallyConst_finsetSum_iff, hsupp]

/-- Translating the grading by `m` multiplies its Euler sum by `(-1)ᵐ`. The set on the right is
the corresponding translate of the finite summation range. -/
theorem finiteEulerSum_reindex_add (f : ℤ → G) (m : ℤ) (s : Finset ℤ) :
    finiteEulerSum (fun n ↦ f (n + m)) s =
      (m.negOnePow : ℤ) •
        finiteEulerSum f (s.map (Equiv.addRight m).toEmbedding) := by
  rw [finiteEulerSum, finiteEulerSum, Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, Int.negOnePow_add,
    Units.val_mul, smul_smul]
  rw [mul_left_comm, ← Units.val_mul, Int.units_mul_self]
  simp

/-! ### Telescoping and simplicial sums -/

/-- An alternating sum of consecutive pairs telescopes to its two end terms. -/
@[simp]
theorem sum_Icc_negOnePow_smul_add (f : ℤ → G) (a b : ℤ)
    (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, ((n.negOnePow : ℤ) • f n + (n.negOnePow : ℤ) • f (n + 1)) =
      (a.negOnePow : ℤ) • f a + (b.negOnePow : ℤ) • f (b + 1) := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp), ih, Int.negOnePow_succ]
    simp only [Units.val_neg, neg_smul]
    abel

/-- An alternating double sum `∑ i, (-1)ⁱ • ∑ j, (-1)ʲ • F i j` vanishes when its terms satisfy
the simplicial identity `F (j + 1) i = F i j` for `i ≤ j`: the terms with `i ≤ j` cancel against
those with `j < i`. With `F i j = φ (d_j (d_i x))` this is `d ∘ d = 0` for an alternating sum of
faces `dᵢ`; the argument is that of Mathlib's
`AlgebraicTopology.AlternatingFaceMapComplex.d_squared`. -/
theorem sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero {G : Type*} [AddCommGroup G] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → G)
    (hF : ∀ i j : Fin (n + 1), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F i j = 0 := by
  simp only [Finset.smul_sum, smul_smul, ← pow_add, ← Finset.sum_product']
  -- split the index set into the pairs with `i ≤ j` and their complement
  let S : Finset (Fin (n + 2) × Fin (n + 1)) := {ij | (ij.1 : ℕ) ≤ ij.2}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  -- the bijection `(i, j) ↦ (j + 1, i)` from `S` to its complement matches opposite terms
  refine Finset.sum_bij (fun ij hij ↦ (ij.2.succ, ij.1.castLT
      (lt_of_le_of_lt (Finset.mem_filter.1 hij).2 ij.2.is_lt))) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [Prod.mk.injEq, Fin.succ_inj] at h
    ext
    · simpa using congrArg Fin.val h.2
    · exact congrArg Fin.val h.1
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(Fin.castSucc j', i'.pred fun h ↦ by simp [h] at hij'), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp
  · rintro ⟨i, j⟩ hij
    have hij : (i : ℕ) ≤ j := (Finset.mem_filter.1 hij).2
    dsimp only
    rw [hF _ _ (by simpa [Fin.le_def] using hij), Fin.castSucc_castLT, Fin.val_succ,
      Fin.val_castLT, ← neg_smul]
    congr 1
    ring

/-- In any ring, the alternating triangular double sum `∑_{j = 0}^n ∑_{r ≤ j} (-1)^(j - r)` equals
`n / 2 + 1`: the inner sum is `1` when `j` is even and `0` when `j` is odd. -/
theorem sum_Iic_neg_one_pow_sub {R : Type*} [Ring R] (n : ℕ) :
    ∑ j : Fin (n + 1), ∑ r ∈ Finset.Iic j, (-1 : R) ^ ((j : ℕ) - r) = (n / 2 + 1 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin (n + 1), ∑ r ∈ Finset.Iic i.castSucc,
        (-1 : R) ^ ((i.castSucc : ℕ) - r)) = (n / 2 + 1 : ℕ) := by
      simp_rw [Fin.sum_Iic_castSucc, Fin.val_castSucc]
      exact ih
    have hlast : (∑ r ∈ Finset.Iic (Fin.last (n + 1)),
        (-1 : R) ^ ((Fin.last (n + 1) : ℕ) - r)) = if Even (n + 2) then 0 else 1 := by
      rw [← Fin.top_eq_last, Finset.Iic_top, Fin.top_eq_last, Fin.val_last,
        ← Equiv.sum_comp Fin.revPerm]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Fin.sum_neg_one_pow R (n + 2))
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    rw [hinit, hlast]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have heven : Even (k + k + 2) := ⟨k + 1, by omega⟩
      rw [ite_eq_left heven, add_zero, show (k + k + 1) / 2 = (k + k) / 2 by omega]
    · have hodd : ¬Even (2 * k + 1 + 2) := fun ⟨m, hm⟩ ↦ by omega
      rw [ite_eq_right hodd, show (2 * k + 1 + 1) / 2 + 1 = (2 * k + 1) / 2 + 1 + 1 by omega]
      push_cast
      abel

/-- As `(a, b)` runs over `{0, 1}²`, the parities of `(x + a, y + b)` run over all four pairs, and
`(-1)^((x + a) (y + b))` is `-1` for the odd-odd pair only, so these four signs sum to `2`. -/
theorem sum_neg_one_pow_add_mul_add {R : Type*} [Ring R] (x y : ℕ) :
    ∑ a : Fin 2, ∑ b : Fin 2, (-1 : R) ^ ((x + (a : ℕ)) * (y + (b : ℕ))) = 2 := by
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy <;>
    simp [pow_mul, hx.neg_one_pow, hy.neg_one_pow, hx.add_one.neg_one_pow,
      hy.add_one.neg_one_pow, one_add_one_eq_two]

/-- For an additive cocycle `H`, the first-edge correction
`Kω(x₀,…,xₙ₊₁) = H(x₀,x₁)(ω(x₁,…,xₙ₊₁))` satisfies `δK + Kδ = 0` for the alternating
face sum `δ`. The second endpoint `x₁` is the first vertex of the input to `ω`. -/
theorem sum_succAbove_firstEdge_add_eq_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (H : ι → ι → M →+ N) (h : ∀ i j k, H i j + H j k = H i k)
    {n : ℕ} (x : Fin (n + 3) → ι) (ω : (Fin (n + 1) → ι) → M) :
    (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val •
      H (x (j.succAbove 0)) (x (j.succAbove 1)) (ω fun a ↦ x (j.succAbove a.succ))) +
    H (x 0) (x 1) (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
      ω (fun a ↦ x (j.succAbove a).succ)) = 0 := by
  simp only [Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1),
    Fin.val_zero, Fin.val_succ, Fin.succAbove_zero, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.succ_succAbove_one, Fin.succ_zero_eq_one,
    pow_zero, pow_succ, mul_neg_one, neg_smul, one_smul, map_add, map_sum, map_neg,
    map_zsmul, neg_neg, Finset.sum_neg_distrib]
  rw [← h (x 0) (x 1) (x (Fin.succ 1)), add_apply]
  abel

/-! ### Alternating sums ending in degree `n` -/

/-- The alternating sum `xₙ - xₙ₋₁ + ⋯ ± x₀` is `(-1)ⁿ (x₀ - x₁ + ⋯ ± xₙ)`. -/
theorem sum_range_neg_one_pow_sub_smul (x : ℕ → G) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) • x i =
      (-1 : ℤ) ^ n • ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • x i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [smul_smul]
  congr 1
  have h : (-1 : ℤ) ^ n = (-1) ^ (n - i) * (-1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)]
  have hsq : ((-1 : ℤ) ^ i) ^ 2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
  linear_combination (-(-1 : ℤ) ^ i) * h - (-1 : ℤ) ^ (n - i) * hsq

/-- The alternating sums `sₙ = xₙ - xₙ₋₁ + ⋯ ± x₀` satisfy `sₙ₊₁ = xₙ₊₁ - sₙ`. -/
theorem sum_range_succ_neg_one_pow_sub_smul (x : ℕ → G) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ (n + 1 - i) • x i =
      x (n + 1) - ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) • x i := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, sub_eq_add_neg, add_comm,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hi), pow_succ, mul_neg_one, neg_smul]

/-- The alternating sum `xₙ - xₙ₋₁ + ⋯ ± x₀` in a ring is `(-1)ⁿ (x₀ - x₁ + ⋯ ± xₙ)`. -/
theorem sum_range_neg_one_pow_sub_mul {R : Type*} [Ring R] (x : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * x i =
      (-1 : R) ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * x i := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    sum_range_neg_one_pow_sub_smul x n

/-- The alternating sums `sₙ = xₙ - xₙ₋₁ + ⋯ ± x₀` in a ring satisfy `sₙ₊₁ = xₙ₊₁ - sₙ`. -/
theorem sum_range_succ_neg_one_pow_sub_mul {R : Type*} [Ring R] (x : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - i) * x i =
      x (n + 1) - ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * x i := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    sum_range_succ_neg_one_pow_sub_smul x n

/-- A shifted alternating sum: if `t` vanishes from `N` on and `r + N ≤ n + 1`, then
`∑_{r ≤ k ≤ n} (-1)ᵏ t (k - r) = (-1)^r ∑ᶠ m, (-1)ᵐ t m`. -/
theorem sum_range_ite_neg_one_pow_mul_eq_neg_one_pow_mul_finsum {R : Type*} [Ring R]
    {t : ℕ → R} {r N n : ℕ} (ht : ∀ m, N ≤ m → t m = 0) (hn : r + N ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if r ≤ k then (-1 : R) ^ k * t (k - r) else 0) =
      (-1) ^ r * ∑ᶠ m, (-1 : R) ^ m * t m := by
  obtain ⟨d, hd⟩ : ∃ d, n + 1 = r + d := ⟨n + 1 - r, by omega⟩
  rw [hd, Finset.sum_range_add, Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by simp at hk; omega),
    zero_add, finsum_eq_sum_of_support_subset _ (s := Finset.range d) fun m hm ↦ ?_,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right r m), Nat.add_sub_cancel_left, pow_add, mul_assoc]
  · simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hm ⊢
    by_contra hmd
    exact hm (by rw [ht m (by omega), mul_zero])

end TauCeti
