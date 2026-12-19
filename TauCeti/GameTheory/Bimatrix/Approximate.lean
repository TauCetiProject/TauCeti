/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.DotProduct
import Mathlib.Tactic.Linarith
import TauCeti.Data.Matrix.DotProduct

/-!
# Approximate and well-supported Nash equilibria of bimatrix games

In the bimatrix game `(A, B)` with rows `ι` and columns `κ`, the row player plays a mixed
strategy `x ∈ simplex ι` and receives `x ⬝ᵥ (A *ᵥ y)`, the column player plays `y ∈ simplex κ`
and receives `x ⬝ᵥ (B *ᵥ y)`. The pair `(x, y)` is an `ε`-approximate Nash equilibrium if no
deviation gains a player more than `ε`, and an `ε`-well-supported one if every action played with
positive probability is within `ε` of a best response.

## Main definitions

* `Matrix.IsApproxNash A B ε x y`: `(x, y)` is an `ε`-approximate Nash equilibrium.
* `Matrix.IsWellSupportedNash A B ε x y`: `(x, y)` is an `ε`-well-supported Nash equilibrium.

## Main results

* `Matrix.IsWellSupportedNash.isApproxNash`: well-supported equilibria are approximate ones,
  for all payoffs and all `ε`.
* `Matrix.isApproxNash_iff_forall_le`: pure deviations suffice.
* `Matrix.isApproxNash_zero_iff_isWellSupportedNash`: at `ε = 0` the two notions agree.
* `Matrix.isApproxNash_smul_add_const_iff`, `Matrix.isWellSupportedNash_smul_add_const_iff`: a
  positive affine change `c A + d`, `c B + d'` of the payoffs multiplies the tolerance by `c`,
  for both notions.
* `Matrix.exists_isWellSupportedNash_of_isApproxNash`: with payoffs in `[0, 1]` and `ε ≥ 0`,
  every `ε² / 8`-approximate equilibrium yields an `ε`-well-supported one inside its supports.
* `Matrix.isApproxNash_half`: the construction of Daskalakis, Mehta and Papadimitriou, a
  `1 / 2`-approximate equilibrium with supports of size at most two and one, for payoffs in
  `[0, 1]`.
* `Matrix.isWellSupportedNash_of_mem_Icc`: if each player's payoffs lie in an interval of
  width at most `ε`, every pair of mixed strategies is `ε`-well-supported.

## References

* X. Chen, X. Deng and S.-H. Teng, *Computing Nash equilibria: approximation and smoothed
  complexity*, arXiv:cs/0602043v2 (2006), Definitions 7 and 8, p. 17, and Lemma 5 with its
  proof, p. 18.
* C. Daskalakis, A. Mehta and C. Papadimitriou, *A note on approximate Nash equilibria*,
  Internet and Network Economics (WINE 2006), Lecture Notes in Computer Science 4286, Springer,
  2006; Theoretical Computer Science 410 (2009), 1581–1588; §2 and §3, Theorem 1.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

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
    IsApproxNash A B ε' x y := by
  obtain ⟨hx, hy, hr, hc⟩ := isApproxNash_iff.1 h
  exact isApproxNash_iff.2 ⟨hx, hy, fun x' hx' ↦ (hr x' hx').trans (by linarith),
    fun y' hy' ↦ (hc y' hy').trans (by linarith)⟩

/-- An `ε`-well-supported equilibrium is `ε'`-well-supported for every `ε' ≥ ε`. -/
theorem IsWellSupportedNash.mono (h : IsWellSupportedNash A B ε x y) (hε : ε ≤ ε') :
    IsWellSupportedNash A B ε' x y := by
  obtain ⟨hx, hy, hr, hc⟩ := isWellSupportedNash_iff.1 h
  exact isWellSupportedNash_iff.2 ⟨hx, hy, fun a ha a' ↦ (hr a ha a').trans (by linarith),
    fun b hb b' ↦ (hc b hb b').trans (by linarith)⟩

/-- Every well-supported equilibrium is an approximate equilibrium with the same tolerance. -/
theorem IsWellSupportedNash.isApproxNash (h : IsWellSupportedNash A B ε x y) :
    IsApproxNash A B ε x y := by
  obtain ⟨hx, hy, hr, hc⟩ := isWellSupportedNash_iff.1 h
  refine isApproxNash_iff.2 ⟨hx, hy,
    fun x' hx' ↦ dotProduct_le_dotProduct_add_of_forall_pos hx hx' hr,
    fun y' hy' ↦ ?_⟩
  simp only [dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B)]
  exact dotProduct_le_dotProduct_add_of_forall_pos hy hy' hc

/-- Staying with the current strategy shows that the tolerance is nonnegative. -/
theorem IsApproxNash.tolerance_nonneg (h : IsApproxNash A B ε x y) : 0 ≤ ε := by
  obtain ⟨hx, _, hr, _⟩ := isApproxNash_iff.1 h
  linarith [hr x hx]

/-- A well-supported equilibrium has nonnegative tolerance. -/
theorem IsWellSupportedNash.tolerance_nonneg (h : IsWellSupportedNash A B ε x y) : 0 ≤ ε :=
  h.isApproxNash.tolerance_nonneg

/-- Pure deviations suffice: `(x, y)` is `ε`-approximate exactly when both are mixed strategies
and no single row or column gains its player more than `ε`. -/
theorem isApproxNash_iff_forall_le : IsApproxNash A B ε x y ↔ x ∈ simplex ι ∧ y ∈ simplex κ ∧
    (∀ a, (A *ᵥ y) a ≤ x ⬝ᵥ (A *ᵥ y) + ε) ∧ ∀ b, (x ᵥ* B) b ≤ x ⬝ᵥ (B *ᵥ y) + ε := by
  simp only [isApproxNash_iff, dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B),
    forall_mem_simplex_dotProduct_le_iff]

/-- At tolerance `0`, approximate and well-supported equilibria are the same. -/
theorem isApproxNash_zero_iff_isWellSupportedNash :
    IsApproxNash A B 0 x y ↔ IsWellSupportedNash A B 0 x y := by
  refine ⟨fun h ↦ ?_, IsWellSupportedNash.isApproxNash⟩
  obtain ⟨hx, hy, hr, hc⟩ := isApproxNash_iff_forall_le.1 h
  simp only [add_zero, dotProduct_mulVec x B, dotProduct_comm (x ᵥ* B)] at hr hc
  exact isWellSupportedNash_iff.2 ⟨hx, hy,
    fun a ha a' ↦ by simpa using le_of_forall_le_dotProduct hx hr ha a',
    fun b hb b' ↦ by simpa using le_of_forall_le_dotProduct hy hc hb b'⟩

/-- A positive affine change `c X + e` of two payoffs multiplies the gap between them by `c`. -/
private theorem mul_add_le_mul_add_add_mul_iff {c : ℝ} (hc : 0 < c) (X X' e : ℝ) :
    c * X' + e ≤ c * X + e + c * ε ↔ X' ≤ X + ε := by
  rw [add_right_comm, add_le_add_iff_right, ← mul_add, mul_le_mul_iff_of_pos_left hc]

/-- Scaling the payoffs by `c > 0` and shifting every entry of `A` by `d` and of `B` by `d'`
multiplies the tolerance of an approximate equilibrium by `c`. -/
@[simp] theorem isApproxNash_smul_add_const_iff {c : ℝ} (hc : 0 < c) (d d' : ℝ) :
    IsApproxNash (c • A + of fun _ _ ↦ d) (c • B + of fun _ _ ↦ d') (c * ε) x y ↔
      IsApproxNash A B ε x y := by
  rw [isApproxNash_iff, isApproxNash_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hp := (mem_simplex_iff.1 hx).2
  have hq := (mem_simplex_iff.1 hy).2
  refine and_congr ?_ ?_
  · refine forall₂_congr fun x' hx' ↦ ?_
    rw [dotProduct_smul_add_const_mulVec (mem_simplex_iff.1 hx').2 hq,
      dotProduct_smul_add_const_mulVec hp hq, mul_add_le_mul_add_add_mul_iff hc]
  · refine forall₂_congr fun y' hy' ↦ ?_
    rw [dotProduct_smul_add_const_mulVec hp (mem_simplex_iff.1 hy').2,
      dotProduct_smul_add_const_mulVec hp hq, mul_add_le_mul_add_add_mul_iff hc]

/-- Scaling the payoffs by `c > 0` and shifting every entry of `A` by `d` and of `B` by `d'`
multiplies the tolerance of a well-supported equilibrium by `c`. -/
@[simp] theorem isWellSupportedNash_smul_add_const_iff {c : ℝ} (hc : 0 < c) (d d' : ℝ) :
    IsWellSupportedNash (c • A + of fun _ _ ↦ d) (c • B + of fun _ _ ↦ d') (c * ε) x y ↔
      IsWellSupportedNash A B ε x y := by
  rw [isWellSupportedNash_iff, isWellSupportedNash_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  rw [smul_add_const_mulVec (mem_simplex_iff.1 hy).2,
    vecMul_smul_add_const (mem_simplex_iff.1 hx).2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add_le_mul_add_add_mul_iff hc]

/-! ### Constructing well-supported and approximate equilibria -/

/-- Every pair of mixed strategies is well-supported if each player's payoff interval
has width at most the tolerance. -/
theorem isWellSupportedNash_of_mem_Icc {l u l' u' : ℝ} (hA : ∀ a b, A a b ∈ Set.Icc l u)
    (hB : ∀ a b, B a b ∈ Set.Icc l' u') (hε : u - l ≤ ε) (hε' : u' - l' ≤ ε)
    (hx : x ∈ simplex ι) (hy : y ∈ simplex κ) : IsWellSupportedNash A B ε x y := by
  refine isWellSupportedNash_iff.2 ⟨hx, hy, fun a _ a' ↦ ?_, fun b _ b' ↦ ?_⟩
  · linarith [(mulVec_apply_mem_Icc_of_mem_simplex (hA a') hy).2,
      (mulVec_apply_mem_Icc_of_mem_simplex (hA a) hy).1]
  · have hBt : ∀ b a, Bᵀ b a ∈ Set.Icc l' u' := fun b a ↦ by
      simpa only [transpose_apply] using hB a b
    rw [← mulVec_transpose]
    linarith [(mulVec_apply_mem_Icc_of_mem_simplex (hBt b') hx).2,
      (mulVec_apply_mem_Icc_of_mem_simplex (hBt b) hx).1]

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
  · obtain ⟨hu, hv, _, _⟩ := isApproxNash_iff.1 huv
    exact ⟨u, v, isWellSupportedNash_of_mem_Icc hA hB (by simpa) (by simpa) hu hv,
      fun _ h ↦ h, fun _ h ↦ h⟩
  obtain ⟨hu, hv, hr, hc⟩ := isApproxNash_iff_forall_le.1 huv
  simp only [dotProduct_mulVec u B, dotProduct_comm (u ᵥ* B)] at hc
  -- Delete the actions that another action beats by at least `ε / 2`.
  set S := univ.filter fun a ↦ ∃ a', (A *ᵥ v) a + ε / 2 ≤ (A *ᵥ v) a'
  set T := univ.filter fun b ↦ ∃ b', (u ᵥ* B) b + ε / 2 ≤ (u ᵥ* B) b'
  have hS : ∑ a ∈ S, u a ≤ ε / 4 := by
    have := mul_sum_le_of_forall_le_dotProduct_add hu hr (S := S) fun a ha ↦ (mem_filter.1 ha).2
    refine le_of_mul_le_mul_left ?_ (half_pos hε0)
    linarith
  have hT : ∑ b ∈ T, v b ≤ ε / 4 := by
    have := mul_sum_le_of_forall_le_dotProduct_add hv hc (S := T) fun b hb ↦ (mem_filter.1 hb).2
    refine le_of_mul_le_mul_left ?_ (half_pos hε0)
    linarith
  set x := normalizeWeights ((↑(Sᶜ) : Set ι).indicator u)
  set y := normalizeWeights ((↑(Tᶜ) : Set κ).indicator v)
  have hBt : ∀ b a, Bᵀ b a ∈ Set.Icc (0 : ℝ) 1 := fun b a ↦ by
    simpa only [transpose_apply] using hB a b
  refine ⟨x, y, isWellSupportedNash_iff.2
    ⟨normalizeWeights_indicator_compl_mem_simplex hu (by linarith),
      normalizeWeights_indicator_compl_mem_simplex hv (by linarith),
      fun a ha a' ↦ ?_, fun b hb b' ↦ ?_⟩,
    fun a ha ↦ (notMem_and_ne_zero_of_normalizeWeights_indicator_compl_ne_zero ha).2,
    fun b hb ↦ (notMem_and_ne_zero_of_normalizeWeights_indicator_compl_ne_zero hb).2⟩
  · have haS := (notMem_and_ne_zero_of_normalizeWeights_indicator_compl_ne_zero ha.ne').1
    simp only [S, mem_filter, mem_univ, true_and, not_exists, not_le] at haS
    linarith [mulVec_normalizeWeights_indicator_compl_le (hA a) (hA a') hv (haS a').le T]
  · have hbT := (notMem_and_ne_zero_of_normalizeWeights_indicator_compl_ne_zero hb.ne').1
    simp only [T, mem_filter, mem_univ, true_and, not_exists, not_le,
      ← mulVec_transpose] at hbT
    rw [← mulVec_transpose]
    linarith [mulVec_normalizeWeights_indicator_compl_le (hBt b) (hBt b') hu (hbT b').le S]

/-- The even mixture against `b` needs only a unit bound on the row player's loss at `a₁`
and on the column player's possible gains at `a₂`, in addition to the two best responses. -/
theorem isApproxNash_half_of_le_add_one [DecidableEq ι] [DecidableEq κ]
    (a₁ : ι) (b : κ) (a₂ : ι) (hb : ∀ b', B a₁ b' ≤ B a₁ b) (ha₂ : ∀ a', A a' b ≤ A a₂ b)
    (hA : A a₂ b ≤ A a₁ b + 1) (hB : ∀ b', B a₂ b' ≤ B a₂ b + 1) :
    IsApproxNash A B 2⁻¹ ((2⁻¹ : ℝ) • Pi.single a₁ 1 + (2⁻¹ : ℝ) • Pi.single a₂ 1)
      (Pi.single b 1) := by
  refine isApproxNash_iff_forall_le.2 ⟨convex_simplex (ι := ι) (single_mem_simplex a₁)
    (single_mem_simplex a₂) (by norm_num) (by norm_num) (by norm_num), single_mem_simplex b,
    fun a ↦ ?_, fun b' ↦ ?_⟩
  · simp only [mulVec_single_one, add_dotProduct, smul_dotProduct, single_one_dotProduct,
      col_apply, smul_eq_mul]
    linarith [ha₂ a]
  · have havg (j : κ) :
        (((2⁻¹ : ℝ) • Pi.single a₁ 1 + (2⁻¹ : ℝ) • Pi.single a₂ 1) ᵥ* B) j =
          2⁻¹ * B a₁ j + 2⁻¹ * B a₂ j := by
      simp only [add_vecMul, smul_vecMul, single_one_vecMul, Pi.add_apply, Pi.smul_apply,
        row_apply, smul_eq_mul]
    rw [dotProduct_mulVec, dotProduct_single_one, havg, havg]
    linarith [hb b', hB b']

/-- The `1 / 2`-approximate equilibrium of Daskalakis, Mehta and Papadimitriou: with payoffs in
`[0, 1]`, if `b` is a best response of the column player to the row `a₁` and `a₂` a best response
of the row player to `b`, then the even mixture of `a₁` and `a₂` against `b` is a
`1 / 2`-approximate equilibrium. -/
theorem isApproxNash_half [DecidableEq ι] [DecidableEq κ]
    (hA : ∀ a b, A a b ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1)
    (a₁ : ι) (b : κ) (a₂ : ι) (hb : ∀ b', B a₁ b' ≤ B a₁ b) (ha₂ : ∀ a', A a' b ≤ A a₂ b) :
    IsApproxNash A B 2⁻¹ ((2⁻¹ : ℝ) • Pi.single a₁ 1 + (2⁻¹ : ℝ) • Pi.single a₂ 1)
      (Pi.single b 1) := by
  apply isApproxNash_half_of_le_add_one a₁ b a₂ hb ha₂
  · linarith [(hA a₂ b).2, (hA a₁ b).1]
  · intro b'
    linarith [(hB a₂ b').2, (hB a₂ b).1]

end Matrix
