/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.DotProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Approximate and well-supported Nash equilibria of bimatrix games

In the bimatrix game `(A, B)` with rows `ι` and columns `κ`, the row player plays a mixed
strategy `x ∈ simplex ι` and receives `x ⬝ᵥ (A *ᵥ y)`, the column player plays `y ∈ simplex κ`
and receives `x ⬝ᵥ (B *ᵥ y)`. The pair `(x, y)` is an `ε`-approximate Nash equilibrium if no
deviation gains a player more than `ε`, and an `ε`-well-supported one if every action played with
positive probability is within `ε` of a best response.

## Main definitions

* `TauCeti.IsApproxNash A B ε x y`: `(x, y)` is an `ε`-approximate Nash equilibrium.
* `TauCeti.IsWellSupportedNash A B ε x y`: `(x, y)` is an `ε`-well-supported Nash equilibrium.

## Main results

* `TauCeti.IsWellSupportedNash.isApproxNash`: well-supported equilibria are approximate ones,
  for all payoffs and all `ε`.
* `TauCeti.isApproxNash_iff_forall_le`: pure deviations suffice.
* `TauCeti.isApproxNash_zero_iff_isWellSupportedNash`: at `ε = 0` the two notions agree.
* `TauCeti.isApproxNash_smul_add_const_iff`: a positive affine change `c A + d`, `c B + d'` of
  the payoffs multiplies the tolerance by `c`.
* `TauCeti.exists_isWellSupportedNash_of_isApproxNash`: with payoffs in `[0, 1]` and `ε ≥ 0`,
  deleting the actions worse than another by at least `ε / 2` turns an `ε² / 8`-approximate
  equilibrium into an `ε`-well-supported one inside its supports.
* `TauCeti.isApproxNash_half`: the construction of Daskalakis, Mehta and Papadimitriou, a
  `1 / 2`-approximate equilibrium with supports of size at most two and one, for payoffs in
  `[0, 1]`.
* `TauCeti.isWellSupportedNash_one`: with payoffs in `[0, 1]`, every pair of mixed strategies is
  `1`-well-supported.

Along the way, `TauCeti.forall_dotProduct_le_iff`,
`TauCeti.dotProduct_le_dotProduct_add_of_forall_pos`, `TauCeti.le_of_forall_le_dotProduct`,
`TauCeti.mul_sum_le_of_forall_le_dotProduct_add`,
`TauCeti.abs_dotProduct_normalizeWeights_ite_sub_le`, `TauCeti.normalizeWeights_ite_mem_simplex`
and `TauCeti.mem_and_ne_zero_of_normalizeWeights_ite_ne_zero` record the corresponding facts for
one mixed strategy against a fixed payoff vector, and for deleting some of its actions and
renormalising; `TauCeti.dotProduct_smul_add_const_mulVec` and
`TauCeti.mulVec_apply_mem_Icc_of_mem_simplex` compute and bound payoffs against mixed strategies.

## References

* X. Chen, X. Deng and S.-H. Teng, *Computing Nash equilibria: approximation and smoothed
  complexity*, arXiv:cs/0602043v2 (2006), Definitions 7 and 8, p. 17, and Lemma 5 with its
  proof, p. 18.
* C. Daskalakis, A. Mehta and C. Papadimitriou, *A note on approximate Nash equilibria*,
  Internet and Network Economics (WINE 2006), Lecture Notes in Computer Science 4286, Springer,
  2006; Theoretical Computer Science 410 (2009), 1581–1588; §2 and §3, Theorem 1.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### One mixed strategy against a payoff vector -/

section Simplex

/-- Every mixed strategy earns at most `c` against `v` exactly when every pure strategy does. -/
theorem forall_dotProduct_le_iff {v : ι → ℝ} {c : ℝ} :
    (∀ p ∈ simplex ι, p ⬝ᵥ v ≤ c) ↔ ∀ i, v i ≤ c := by
  classical
  refine ⟨fun h i ↦ ?_, fun h p hp ↦ dotProduct_le_of_mem_simplex hp h⟩
  simpa [single_one_dotProduct] using h _ (single_mem_simplex i)

/-- If every action played by the mixed strategy `p` is within `ε` of every other action against
`v`, then no mixed strategy earns more than `p ⬝ᵥ v + ε` against `v`. -/
theorem dotProduct_le_dotProduct_add_of_forall_pos {p q v : ι → ℝ} {ε : ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (h : ∀ i, 0 < p i → ∀ j, v j ≤ v i + ε) :
    q ⬝ᵥ v ≤ p ⬝ᵥ v + ε := by
  have : Nonempty ι := nonempty_of_mem_simplex hp
  obtain ⟨k, hk⟩ := Finite.exists_max v
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hle : v k - ε ≤ p ⬝ᵥ v := by
    rw [dotProduct]
    calc v k - ε = ∑ i, p i * (v k - ε) := (sum_mul_const_of_sum_eq_one hp1 _).symm
      _ ≤ ∑ i, p i * v i := sum_le_sum fun i _ ↦ by
        rcases (hp0 i).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (by linarith [h i h0 k]) h0.le
  linarith [dotProduct_le_of_mem_simplex hq hk]

/-- If no pure strategy earns more than the mixed strategy `p` against `v`, then every action
played by `p` is a best response to `v`. -/
theorem le_of_forall_le_dotProduct {p v : ι → ℝ} (hp : p ∈ simplex ι)
    (h : ∀ j, v j ≤ p ⬝ᵥ v) {i : ι} (hi : 0 < p i) (j : ι) : v j ≤ v i := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hsum : ∑ k, p k * (p ⬝ᵥ v - v k) = 0 := by
    simp only [mul_sub, sum_sub_distrib, sum_mul_const_of_sum_eq_one hp1]
    rw [dotProduct, sub_self]
  have hi0 := (sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hp0 k) (sub_nonneg.2 (h k))).1 hsum i (mem_univ i)
  have hvi : v i = p ⬝ᵥ v := by
    rcases mul_eq_zero.1 hi0 with h0 | h0
    · exact absurd h0 hi.ne'
    · linarith
  exact hvi ▸ h j

/-- If no pure strategy earns more than `p ⬝ᵥ v + δ` against `v`, then `p` puts total weight at
most `δ / η` on actions that some other action beats by at least `η`: `η` times that weight is at
most `δ`. -/
theorem mul_sum_le_of_forall_le_dotProduct_add {p v : ι → ℝ} {δ η : ℝ} (hp : p ∈ simplex ι)
    (h : ∀ j, v j ≤ p ⬝ᵥ v + δ) {S : Finset ι} (hS : ∀ i ∈ S, ∃ j, v i + η ≤ v j) :
    η * ∑ i ∈ S, p i ≤ δ := by
  classical
  have : Nonempty ι := nonempty_of_mem_simplex hp
  obtain ⟨k, hk⟩ := Finite.exists_max v
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have key : p ⬝ᵥ v ≤ ∑ i, p i * (v k - if i ∈ S then η else 0) := by
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 i)
    split_ifs with hi
    · obtain ⟨j, hj⟩ := hS i hi
      linarith [hk j]
    · linarith [hk i]
  have hsum : ∑ i, p i * (v k - if i ∈ S then η else 0) = v k - η * ∑ i ∈ S, p i := by
    simp only [mul_sub, sum_sub_distrib, sum_mul_const_of_sum_eq_one hp1, mul_ite, mul_zero,
      sum_ite_mem, univ_inter, mul_sum, mul_comm]
  linarith [h k]

/-- Deleting the actions of `S` from a mixed strategy `p` and renormalising changes the expected
value of a vector `w` with entries in `[0, 1]` by at most the deleted weight. (When all the weight
is deleted, the renormalised vector is `0`.) -/
theorem abs_dotProduct_normalizeWeights_ite_sub_le [DecidableEq ι] {p w : ι → ℝ}
    (hp : p ∈ simplex ι) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) :
    |w ⬝ᵥ normalizeWeights (fun i ↦ if i ∈ S then 0 else p i) - w ⬝ᵥ p| ≤ ∑ i ∈ S, p i := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  set m := ∑ i ∈ S, p i with hm
  set q : ι → ℝ := fun i ↦ if i ∈ S then 0 else p i with hq
  have hq0 (i : ι) : 0 ≤ q i := by
    simp only [hq]
    split_ifs <;> simp [hp0 i]
  have hqsum : ∑ i, q i = 1 - m := by
    simp [hq, hm, sum_ite, filter_not, hp1]
  have hD0 : 0 ≤ w ⬝ᵥ q := sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hq0 i)
  have hD1 : w ⬝ᵥ q ≤ 1 - m :=
    hqsum ▸ sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hq0 i) (hw i).2
  have hE0 : 0 ≤ ∑ i ∈ S, w i * p i := sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hp0 i)
  have hE1 : ∑ i ∈ S, w i * p i ≤ m :=
    sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hp0 i) (hw i).2
  have hwp : w ⬝ᵥ p = w ⬝ᵥ q + ∑ i ∈ S, w i * p i := by
    simp only [dotProduct, hq, mul_ite, mul_zero]
    simp [sum_ite, filter_not]
  rcases (show m ≤ 1 by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hq0 i]).lt_or_eq
    with h1m | h1m
  · have hnorm : w ⬝ᵥ normalizeWeights q = w ⬝ᵥ q / (1 - m) := by
      simp only [dotProduct, normalizeWeights_apply, hqsum, mul_div_assoc', sum_div]
    have h1m : 0 < 1 - m := by linarith
    rw [hnorm, hwp, abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ h1m]
      nlinarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1m]
      nlinarith
  · rw [normalizeWeights_eq_zero_of_sum_eq_zero (by linarith), dotProduct_zero, zero_sub,
      abs_neg, abs_of_nonneg (by linarith), hwp]
    linarith

/-- Deleting the actions of `S` from a mixed strategy and renormalising gives a mixed strategy,
provided the deleted weight is less than `1`. -/
theorem normalizeWeights_ite_mem_simplex [DecidableEq ι] {p : ι → ℝ} (hp : p ∈ simplex ι)
    {S : Finset ι} (hS : ∑ i ∈ S, p i < 1) :
    normalizeWeights (fun i ↦ if i ∈ S then 0 else p i) ∈ simplex ι := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  refine normalizeWeights_mem_simplex (fun i ↦ by split_ifs <;> simp [hp0 i]) ?_
  have hsum : ∑ i, (if i ∈ S then 0 else p i) = ∑ i, p i - ∑ i ∈ S, p i := by
    simp [sum_ite, filter_not]
  rw [hsum]
  linarith

/-- An action kept with nonzero weight after deleting `S` and renormalising lies outside `S` and
had nonzero weight before. -/
theorem mem_and_ne_zero_of_normalizeWeights_ite_ne_zero [DecidableEq ι] {p : ι → ℝ}
    {S : Finset ι} {i : ι} (h : normalizeWeights (fun i ↦ if i ∈ S then 0 else p i) i ≠ 0) :
    i ∉ S ∧ p i ≠ 0 := by
  rw [normalizeWeights_apply] at h
  have h' := (div_ne_zero_iff.1 h).1
  split_ifs at h' with hi
  · exact absurd rfl h'
  · exact ⟨hi, h'⟩

end Simplex

/-! ### Approximate and well-supported equilibria -/

/-- `(x, y)` is an `ε`-approximate Nash equilibrium of the bimatrix game `(A, B)`: both are mixed
strategies, and no mixed deviation gains a player more than `ε`. -/
def IsApproxNash (A B : Matrix ι κ ℝ) (ε : ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  x ∈ simplex ι ∧ y ∈ simplex κ ∧
    (∀ x' ∈ simplex ι, x' ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧
    ∀ y' ∈ simplex κ, x ⬝ᵥ (B *ᵥ y') ≤ x ⬝ᵥ (B *ᵥ y) + ε

/-- `(x, y)` is an `ε`-well-supported Nash equilibrium of `(A, B)`: both are mixed strategies,
and every action played with positive probability is within `ε` of a best response. -/
def IsWellSupportedNash (A B : Matrix ι κ ℝ) (ε : ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  x ∈ simplex ι ∧ y ∈ simplex κ ∧
    (∀ a, 0 < x a → ∀ a', (A *ᵥ y) a' ≤ (A *ᵥ y) a + ε) ∧
    ∀ b, 0 < y b → ∀ b', (x ᵥ* B) b' ≤ (x ᵥ* B) b + ε

variable {A B : Matrix ι κ ℝ} {ε ε' : ℝ} {x : ι → ℝ} {y : κ → ℝ}

/-- Unfolding `IsApproxNash`. -/
theorem isApproxNash_iff : IsApproxNash A B ε x y ↔ x ∈ simplex ι ∧ y ∈ simplex κ ∧
    (∀ x' ∈ simplex ι, x' ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧
    ∀ y' ∈ simplex κ, x ⬝ᵥ (B *ᵥ y') ≤ x ⬝ᵥ (B *ᵥ y) + ε := Iff.rfl

/-- Unfolding `IsWellSupportedNash`. -/
theorem isWellSupportedNash_iff : IsWellSupportedNash A B ε x y ↔ x ∈ simplex ι ∧
    y ∈ simplex κ ∧ (∀ a, 0 < x a → ∀ a', (A *ᵥ y) a' ≤ (A *ᵥ y) a + ε) ∧
    ∀ b, 0 < y b → ∀ b', (x ᵥ* B) b' ≤ (x ᵥ* B) b + ε := Iff.rfl

/-- An `ε`-approximate equilibrium is `ε'`-approximate for every `ε' ≥ ε`. -/
theorem IsApproxNash.mono (h : IsApproxNash A B ε x y) (hε : ε ≤ ε') :
    IsApproxNash A B ε' x y :=
  ⟨h.1, h.2.1, fun x' hx' ↦ (h.2.2.1 x' hx').trans (by linarith),
    fun y' hy' ↦ (h.2.2.2 y' hy').trans (by linarith)⟩

/-- An `ε`-well-supported equilibrium is `ε'`-well-supported for every `ε' ≥ ε`. -/
theorem IsWellSupportedNash.mono (h : IsWellSupportedNash A B ε x y) (hε : ε ≤ ε') :
    IsWellSupportedNash A B ε' x y :=
  ⟨h.1, h.2.1, fun a ha a' ↦ (h.2.2.1 a ha a').trans (by linarith),
    fun b hb b' ↦ (h.2.2.2 b hb b').trans (by linarith)⟩

/-- Every well-supported equilibrium is an approximate equilibrium with the same tolerance. -/
theorem IsWellSupportedNash.isApproxNash (h : IsWellSupportedNash A B ε x y) :
    IsApproxNash A B ε x y := by
  obtain ⟨hx, hy, hr, hc⟩ := h
  refine ⟨hx, hy, fun x' hx' ↦ dotProduct_le_dotProduct_add_of_forall_pos hx hx' hr,
    fun y' hy' ↦ ?_⟩
  simp only [dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B)]
  exact dotProduct_le_dotProduct_add_of_forall_pos hy hy' hc

/-- Pure deviations suffice: `(x, y)` is `ε`-approximate exactly when both are mixed strategies
and no single row or column gains its player more than `ε`. -/
theorem isApproxNash_iff_forall_le : IsApproxNash A B ε x y ↔ x ∈ simplex ι ∧ y ∈ simplex κ ∧
    (∀ a, (A *ᵥ y) a ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧ ∀ b, (x ᵥ* B) b ≤ x ⬝ᵥ (B *ᵥ y) + ε := by
  simp only [isApproxNash_iff, dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B),
    forall_dotProduct_le_iff]

/-- At tolerance `0`, approximate and well-supported equilibria are the same. -/
theorem isApproxNash_zero_iff_isWellSupportedNash :
    IsApproxNash A B 0 x y ↔ IsWellSupportedNash A B 0 x y := by
  refine ⟨fun h ↦ ?_, IsWellSupportedNash.isApproxNash⟩
  obtain ⟨hx, hy, hr, hc⟩ := isApproxNash_iff_forall_le.1 h
  simp only [add_zero, dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B)] at hr hc
  exact ⟨hx, hy, fun a ha a' ↦ by simpa using le_of_forall_le_dotProduct hx hr ha a',
    fun b hb b' ↦ by simpa using le_of_forall_le_dotProduct hy hc hb b'⟩

/-- For mixed strategies `p` and `q`, the payoff `p ⬝ᵥ ((c A + d) *ᵥ q)` of the matrix `A` scaled
by `c` with `d` added to every entry is `c (p ⬝ᵥ (A *ᵥ q)) + d`. -/
theorem dotProduct_smul_add_const_mulVec {p : ι → ℝ} {q : κ → ℝ} (hp : p ∈ simplex ι)
    (hq : q ∈ simplex κ) (A : Matrix ι κ ℝ) (c d : ℝ) :
    p ⬝ᵥ ((c • A + of fun _ _ ↦ d) *ᵥ q) = c * (p ⬝ᵥ (A *ᵥ q)) + d := by
  have hconst : (of fun _ _ ↦ d : Matrix ι κ ℝ) *ᵥ q = fun _ ↦ d := by
    ext i
    simp only [mulVec, dotProduct, of_apply, ← mul_sum, (mem_simplex_iff.1 hq).2, mul_one]
  have hd : p ⬝ᵥ (fun _ ↦ d) = d := by
    rw [dotProduct, sum_mul_const_of_sum_eq_one (mem_simplex_iff.1 hp).2]
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hconst, smul_eq_mul, hd]

/-- Scaling the payoffs by `c > 0` and shifting every entry of `A` by `d` and of `B` by `d'`
multiplies the tolerance of an approximate equilibrium by `c`. -/
theorem isApproxNash_smul_add_const_iff {c : ℝ} (hc : 0 < c) (d d' : ℝ) :
    IsApproxNash (c • A + of fun _ _ ↦ d) (c • B + of fun _ _ ↦ d') (c * ε) x y ↔
      IsApproxNash A B ε x y := by
  have key (X X' e : ℝ) : c * X' + e ≤ c * X + e + c * ε ↔ X' ≤ X + ε := by
    rw [add_right_comm, add_le_add_iff_right, ← mul_add, mul_le_mul_iff_of_pos_left hc]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ and_congr ?_ ?_
  · refine forall₂_congr fun x' hx' ↦ ?_
    rw [dotProduct_smul_add_const_mulVec hx' hy, dotProduct_smul_add_const_mulVec hx hy, key]
  · refine forall₂_congr fun y' hy' ↦ ?_
    rw [dotProduct_smul_add_const_mulVec hx hy', dotProduct_smul_add_const_mulVec hx hy, key]

/-! ### Two constructions for payoffs in `[0, 1]` -/

omit [Fintype ι] in
/-- Payoffs against a mixed strategy lie in `[0, 1]` when the entries do. -/
theorem mulVec_apply_mem_Icc_of_mem_simplex {M : Matrix ι κ ℝ}
    (hM : ∀ a b, M a b ∈ Set.Icc (0 : ℝ) 1) {q : κ → ℝ} (hq : q ∈ simplex κ) (a : ι) :
    (M *ᵥ q) a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mulVec, dotProduct_comm]
  exact ⟨le_dotProduct_of_mem_simplex hq fun b ↦ (hM a b).1,
    dotProduct_le_of_mem_simplex hq fun b ↦ (hM a b).2⟩

/-- With payoffs in `[0, 1]`, every pair of mixed strategies is a `1`-well-supported
equilibrium. -/
theorem isWellSupportedNash_one (hA : ∀ a b, A a b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ simplex ι) (hy : y ∈ simplex κ) :
    IsWellSupportedNash A B 1 x y := by
  refine ⟨hx, hy, fun a _ a' ↦ ?_, fun b _ b' ↦ ?_⟩
  · linarith [(mulVec_apply_mem_Icc_of_mem_simplex hA hy a').2,
      (mulVec_apply_mem_Icc_of_mem_simplex hA hy a).1]
  · have hBt : ∀ b a, Bᵀ b a ∈ Set.Icc (0 : ℝ) 1 := fun b a ↦ hB a b
    rw [← mulVec_transpose]
    linarith [(mulVec_apply_mem_Icc_of_mem_simplex hBt hx b').2,
      (mulVec_apply_mem_Icc_of_mem_simplex hBt hx b).1]

omit [Fintype ι] in
/-- The row half of the deletion construction: if `a` is within `η` of every row against `v`, and
`y` deletes weight at most `μ` from `v` and renormalises, then `a` is within `η + 2 μ` of
every row against `y`. -/
private theorem mulVec_normalizeWeights_ite_le [DecidableEq κ] {M : Matrix ι κ ℝ}
    (hM : ∀ a b, M a b ∈ Set.Icc (0 : ℝ) 1) {v : κ → ℝ} (hv : v ∈ simplex κ) {T : Finset κ}
    {μ η : ℝ} (hT : ∑ b ∈ T, v b ≤ μ) {a : ι}
    (ha : ∀ a', (M *ᵥ v) a' < (M *ᵥ v) a + η) (a' : ι) :
    (M *ᵥ normalizeWeights fun b ↦ if b ∈ T then 0 else v b) a' ≤
      (M *ᵥ normalizeWeights fun b ↦ if b ∈ T then 0 else v b) a + (η + 2 * μ) := by
  have h (a : ι) := abs_le.1 ((abs_dotProduct_normalizeWeights_ite_sub_le hv (hM a) T).trans hT)
  simp only [mulVec] at ha ⊢
  linarith [h a, h a', ha a']

/-- From approximate to well-supported equilibria: with payoffs in `[0, 1]` and `ε ≥ 0`, every
`ε² / 8`-approximate equilibrium `(u, v)` yields an `ε`-well-supported equilibrium supported
inside the supports of `u` and `v`. -/
theorem exists_isWellSupportedNash_of_isApproxNash (hA : ∀ a b, A a b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) {u : ι → ℝ} {v : κ → ℝ}
    (huv : IsApproxNash A B (ε ^ 2 / 8) u v) :
    ∃ x y, IsWellSupportedNash A B ε x y ∧ (∀ a, x a ≠ 0 → u a ≠ 0) ∧
      ∀ b, y b ≠ 0 → v b ≠ 0 := by
  classical
  rcases hε.eq_or_lt with rfl | hε0
  · refine ⟨u, v, isApproxNash_zero_iff_isWellSupportedNash.1 ?_, fun _ h ↦ h, fun _ h ↦ h⟩
    simpa using huv
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact ⟨u, v, (isWellSupportedNash_one hA hB huv.1 huv.2.1).mono hε1, fun _ h ↦ h,
      fun _ h ↦ h⟩
  obtain ⟨hu, hv, hr, hc⟩ := isApproxNash_iff_forall_le.1 huv
  simp only [dotProduct_mulVec u B, dotProduct_comm (u ᵥ* B)] at hc
  -- Delete the actions that another action beats by at least `ε / 2`.
  set S := univ.filter fun a ↦ ∃ a', (A *ᵥ v) a + ε / 2 ≤ (A *ᵥ v) a'
  set T := univ.filter fun b ↦ ∃ b', (u ᵥ* B) b + ε / 2 ≤ (u ᵥ* B) b'
  have hS : ∑ a ∈ S, u a ≤ ε / 4 := by
    have := mul_sum_le_of_forall_le_dotProduct_add hu hr (S := S) fun a ha ↦ (mem_filter.1 ha).2
    nlinarith
  have hT : ∑ b ∈ T, v b ≤ ε / 4 := by
    have := mul_sum_le_of_forall_le_dotProduct_add hv hc (S := T) fun b hb ↦ (mem_filter.1 hb).2
    nlinarith
  set x := normalizeWeights fun a ↦ if a ∈ S then 0 else u a
  set y := normalizeWeights fun b ↦ if b ∈ T then 0 else v b
  have hBt : ∀ b a, Bᵀ b a ∈ Set.Icc (0 : ℝ) 1 := fun b a ↦ hB a b
  refine ⟨x, y, ⟨normalizeWeights_ite_mem_simplex hu (by linarith),
    normalizeWeights_ite_mem_simplex hv (by linarith), fun a ha a' ↦ ?_, fun b hb b' ↦ ?_⟩,
    fun a ha ↦ (mem_and_ne_zero_of_normalizeWeights_ite_ne_zero ha).2,
    fun b hb ↦ (mem_and_ne_zero_of_normalizeWeights_ite_ne_zero hb).2⟩
  · have haS := (mem_and_ne_zero_of_normalizeWeights_ite_ne_zero ha.ne').1
    simp only [S, mem_filter, mem_univ, true_and, not_exists, not_le] at haS
    linarith [mulVec_normalizeWeights_ite_le hA hv hT haS a']
  · have hbT := (mem_and_ne_zero_of_normalizeWeights_ite_ne_zero hb.ne').1
    simp only [T, mem_filter, mem_univ, true_and, not_exists, not_le,
      ← mulVec_transpose] at hbT
    rw [← mulVec_transpose]
    linarith [mulVec_normalizeWeights_ite_le hBt hu hS hbT b']

/-- The `1 / 2`-approximate equilibrium of Daskalakis, Mehta and Papadimitriou: with payoffs in
`[0, 1]`, if `b` is a best response of the column player to the row `a₁` and `a₂` a best response
of the row player to `b`, then the even mixture of `a₁` and `a₂` against `b` is a
`1 / 2`-approximate equilibrium. -/
theorem isApproxNash_half [DecidableEq ι] [DecidableEq κ]
    (hA : ∀ a b, A a b ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1)
    (a₁ : ι) (b : κ) (a₂ : ι) (hb : ∀ b', B a₁ b' ≤ B a₁ b) (ha₂ : ∀ a', A a' b ≤ A a₂ b) :
    IsApproxNash A B 2⁻¹ ((2⁻¹ : ℝ) • Pi.single a₁ 1 + (2⁻¹ : ℝ) • Pi.single a₂ 1)
      (Pi.single b 1) := by
  refine isApproxNash_iff_forall_le.2 ⟨convex_simplex (ι := ι) (single_mem_simplex a₁)
    (single_mem_simplex a₂) (by norm_num) (by norm_num) (by norm_num), single_mem_simplex b,
    fun a ↦ ?_, fun b' ↦ ?_⟩
  · simp only [mulVec_single_one, add_dotProduct, smul_dotProduct, single_one_dotProduct,
      col_apply, smul_eq_mul]
    linarith [ha₂ a, (hA a₂ b).2, (hA a₁ b).1]
  · simp only [mulVec_single_one, add_vecMul, smul_vecMul, single_one_vecMul, add_dotProduct,
      smul_dotProduct, single_one_dotProduct, Pi.add_apply, Pi.smul_apply, row_apply,
      col_apply, smul_eq_mul]
    linarith [hb b', (hB a₂ b').2, (hB a₂ b).1]

end TauCeti
