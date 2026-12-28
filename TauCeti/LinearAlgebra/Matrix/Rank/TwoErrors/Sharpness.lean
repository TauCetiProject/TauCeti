/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.ERank

/-!
# Sharpness of the rank bounds under a small and a divisible error

`Matrix.le_rank_of_add_add_eq_one` bounds the rank of `Z` from below when the identity matrix of
size `N` is `Z + G + E`, with the entries of `Z` in `p ^ (-b) ℤ`, those of `G` in `p ^ q ℤ` and a
small error `E`: `rank Z ≥ (q N - ε₁ log_p e) / (q + b)` for `ε₁ = ∑ i j, |E i j|`. This file gives
the examples showing that this bound is asymptotically sharp, and that it must depend on `b`.

Both rest on the `m × m` matrix `zpowSub x m = (x ^ (i - j))_{i, j < m}`. For `x ≠ 0` it is
`vecMulVec (x ^ i) (x⁻¹ ^ j)`, which has rank one for `m > 0`. For a nonzero integer `a`, its
entries lie in `a ^ (-(m - 1)) ℤ`. It is `1` on the diagonal, its entries below the diagonal lie in
`a ℤ`, and those above the diagonal are at most `|a|⁻¹` in absolute value. So
`1 = zpowSub a m + G + E` with the entries of `G` in `a ℤ` and those of `E` at most `|a|⁻¹` in
absolute value.

* *The role of `b`.* For `a = p ^ c` this writes the identity matrix of size `m` as a matrix of
  rank one with entries in `p ^ (-c (m - 1)) ℤ`, plus a matrix in `p ^ c ℤ`, plus an error with
  entries at most `p ^ (-c)`. So a lower bound on the rank of `Z` that does not depend on `b` is at
  most one, however large `q = c` is and however small the entries of `E` are.
* *Asymptotic sharpness.* For `a = p ^ q`, the block diagonal matrix with `k` blocks
  `zpowSub (p ^ q) m` has size `N = m k`, rank `N / m = k`, entries in `p ^ (-q (m - 1)) ℤ`, and the
  same decomposition of the identity, blockwise. Its errors have entries at most `p ^ (-q) ≤ 1`, so
  `ε₁ ≤ N ^ 2` stays bounded, and the bound `(q N - ε₁ log_p e) / (q + q (m - 1))` tends to
  `N / m` as `q → ∞`.

## Main definitions

* `Matrix.zpowSub x m`: the `m × m` matrix `(x ^ (i - j))_{i, j < m}`.

## Main results

* `Matrix.rank_zpowSub`: for `x ≠ 0` and `m > 0`, `zpowSub x m` has rank one.
* `Matrix.exists_zpowSub_apply_eq_intCast_div`: for a nonzero integer `a`, the entries of
  `zpowSub a m` lie in `a ^ (-(m - 1)) ℤ`.
* `Matrix.exists_zpowSub_add_add_eq_one`: for an integer `a`, `zpowSub a m + G + E = 1` with the
  entries of `G` in `a ℤ` and those of `E` at most `|a|⁻¹` in absolute value.
* `Matrix.rank_blockDiagonal_zpowSub`, `Matrix.exists_blockDiagonal_zpowSub_apply_eq_intCast_div`
  and `Matrix.exists_blockDiagonal_zpowSub_add_add_eq_one`: the same for the block diagonal matrix
  with `k` blocks `zpowSub a m`, of rank `k`.
* `Matrix.tendsto_mul_card_sub_sum_abs_mul_logb_div_atTop_nhds_div`: if the entries of the errors
  are bounded, the bound of `Matrix.le_rank_of_add_add_eq_one` with `b = q (m - 1)` tends to
  `N / m` as `q → ∞`.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, the example after Theorem 6.1
  (p. 19), for the rank-one matrix `(p ^ (c (i - j)))_{i, j}` with `p` replaced by a power; not
  peer reviewed.
-/

public section

open Filter Topology

namespace Matrix

section DivInvMonoid

variable {K : Type*} [DivInvMonoid K]

/-- The `m × m` matrix `(x ^ (i - j))_{i, j < m}`, with integer exponents. For `x ≠ 0` and `m > 0`
it has rank one (`Matrix.rank_zpowSub`). -/
def zpowSub (x : K) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  of fun i j ↦ x ^ ((i : ℤ) - j)

@[simp]
theorem zpowSub_apply (x : K) {m : ℕ} (i j : Fin m) : zpowSub x m i j = x ^ ((i : ℤ) - j) :=
  (rfl)

/-- The diagonal entries of `zpowSub x m` are `1`. -/
theorem zpowSub_apply_self (x : K) {m : ℕ} (i : Fin m) : zpowSub x m i i = 1 := by
  rw [zpowSub_apply, sub_self, zpow_zero]

end DivInvMonoid

section GroupWithZero

variable {K : Type*} [GroupWithZero K] {m : ℕ}

/-- For `x ≠ 0`, `zpowSub x m` is the product of the column `(x ^ i)_i` and the row
`(x⁻¹ ^ j)_j`. -/
theorem zpowSub_eq_vecMulVec {x : K} (hx : x ≠ 0) :
    zpowSub x m = vecMulVec (fun i : Fin m ↦ x ^ (i : ℕ)) fun j : Fin m ↦ x⁻¹ ^ (j : ℕ) := by
  ext i j
  rw [zpowSub_apply, vecMulVec_apply, zpow_sub₀ hx, zpow_natCast, zpow_natCast, inv_pow,
    div_eq_mul_inv]

end GroupWithZero

section DivisionRing

variable {K : Type*} [DivisionRing K] {m : ℕ}

/-- For an integer `a` with `(a : K) ≠ 0`, the entries of `zpowSub a m` lie in
`a ^ (-(m - 1)) ℤ`. -/
theorem exists_zpowSub_apply_eq_intCast_div {a : ℤ} (ha : (a : K) ≠ 0) (i j : Fin m) :
    ∃ k : ℤ, zpowSub (a : K) m i j = k / (a : K) ^ (m - 1) := by
  refine ⟨a ^ (i + (m - 1) - j : ℕ), ?_⟩
  have hj := j.isLt
  rw [eq_div_iff (pow_ne_zero _ ha), zpowSub_apply, ← zpow_natCast, ← zpow_add₀ ha, Int.cast_pow,
    ← zpow_natCast]
  congr 1
  omega

/-- For an integer `a`, the entries of `zpowSub a m` below the diagonal lie in `a ℤ`. -/
theorem exists_zpowSub_apply_eq_mul_intCast_of_lt (a : ℤ) {i j : Fin m} (h : j < i) :
    ∃ k : ℤ, zpowSub (a : K) m i j = a * k := by
  refine ⟨a ^ (i - j - 1 : ℕ), ?_⟩
  have hij : (i : ℤ) - j = ((i - j - 1 + 1 : ℕ) : ℤ) := by
    have := Fin.lt_def.1 h
    omega
  rw [zpowSub_apply, hij, zpow_natCast, pow_succ', Int.cast_pow]

/-- For an integer `a` with `(a : K) ≠ 0`, the entries of the block diagonal matrix with blocks
`zpowSub a m` lie in `a ^ (-(m - 1)) ℤ`. -/
theorem exists_blockDiagonal_zpowSub_apply_eq_intCast_div {ι : Type*} [DecidableEq ι] {a : ℤ}
    (ha : (a : K) ≠ 0) (x y : Fin m × ι) :
    ∃ k : ℤ, blockDiagonal (fun _ : ι ↦ zpowSub (a : K) m) x y = k / (a : K) ^ (m - 1) := by
  rw [blockDiagonal_apply]
  split_ifs
  · exact exists_zpowSub_apply_eq_intCast_div ha _ _
  · exact ⟨0, by simp⟩

end DivisionRing

section Field

variable {K : Type*} [Field K] {m : ℕ}

/-- For `x ≠ 0` and `m > 0`, the matrix `zpowSub x m = (x ^ (i - j))_{i, j < m}` has rank one. -/
@[simp]
theorem rank_zpowSub {x : K} (hx : x ≠ 0) (hm : 0 < m) : (zpowSub x m).rank = 1 := by
  rw [zpowSub_eq_vecMulVec hx]
  refine rank_vecMulVec_eq_one_of_isUnit (i := ⟨0, hm⟩) (j := ⟨0, hm⟩) ?_
  simp [vecMulVec_apply]

/-- For `x ≠ 0` and `m > 0`, the block diagonal matrix with blocks `zpowSub x m` indexed by `ι`
has rank `Fintype.card ι`. -/
@[simp]
theorem rank_blockDiagonal_zpowSub {ι : Type*} [Fintype ι] [DecidableEq ι] {x : K} (hx : x ≠ 0)
    (hm : 0 < m) : (blockDiagonal fun _ : ι ↦ zpowSub x m).rank = Fintype.card ι := by
  simp [rank_blockDiagonal fun _ ↦ eRank_ne_top_of_finite_width _, rank_zpowSub hx hm]

end Field

section LinearOrderedDivisionRing

variable {K : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}

/-- If `|x| ≥ 1`, the entries of `zpowSub x m` above the diagonal are at most `|x|⁻¹` in absolute
value. -/
theorem abs_zpowSub_apply_le_of_lt {x : K} (hx : 1 ≤ |x|) {i j : Fin m} (h : i < j) :
    |zpowSub x m i j| ≤ |x|⁻¹ := by
  have habs (n : ℤ) : |x ^ n| = |x| ^ n := map_zpow₀ (absHom : K →*₀ K) x n
  rw [zpowSub_apply, habs, ← _root_.zpow_neg_one]
  have := Fin.lt_def.1 h
  exact zpow_le_zpow_right₀ hx (by omega)

/-- **The identity as `zpowSub a m` plus two errors.** For an integer `a`, the identity matrix of
size `m` is `zpowSub a m + G + E`, with the entries of `G` in `a ℤ` and those of `E` at most `|a|⁻¹`
in absolute value. -/
theorem exists_zpowSub_add_add_eq_one (a : ℤ) :
    ∃ G E : Matrix (Fin m) (Fin m) K, zpowSub (a : K) m + G + E = 1 ∧
      (∀ i j, ∃ k : ℤ, G i j = a * k) ∧ ∀ i j, |E i j| ≤ |(a : K)|⁻¹ := by
  -- `G` and `E` are minus the parts of `zpowSub a m` below and above the diagonal.
  refine ⟨of fun i j ↦ if j < i then -zpowSub (a : K) m i j else 0,
    of fun i j ↦ if i < j then -zpowSub (a : K) m i j else 0, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  · simp only [of_apply]
    split_ifs with h
    · obtain ⟨k, hk⟩ := exists_zpowSub_apply_eq_mul_intCast_of_lt (K := K) a h
      exact ⟨-k, by rw [hk, Int.cast_neg, mul_neg]⟩
    · exact ⟨0, by simp⟩
  · simp only [of_apply]
    split_ifs with h
    · rw [abs_neg]
      rcases eq_or_ne a 0 with rfl | ha
      -- For `a = 0` the entries above the diagonal are `0 ^ (i - j) = 0`.
      · have := Fin.lt_def.1 h
        rw [Int.cast_zero, zpowSub_apply, _root_.zero_zpow _ (show (i : ℤ) - j ≠ 0 by omega)]
        simp
      · exact abs_zpowSub_apply_le_of_lt (by exact_mod_cast Int.one_le_abs ha) h
    · simp

variable {ι : Type*} [DecidableEq ι]

/-- **The identity as a block diagonal matrix plus two errors.** For an integer `a`, the identity
matrix with rows `Fin m × ι` is the block diagonal matrix with blocks `zpowSub a m` plus
`G + E`, with the entries of `G` in `a ℤ` and those of `E` at most `|a|⁻¹` in absolute value. -/
theorem exists_blockDiagonal_zpowSub_add_add_eq_one (a : ℤ) :
    ∃ G E : Matrix (Fin m × ι) (Fin m × ι) K,
      blockDiagonal (fun _ : ι ↦ zpowSub (a : K) m) + G + E = 1 ∧
      (∀ x y, ∃ k : ℤ, G x y = a * k) ∧ ∀ x y, |E x y| ≤ |(a : K)|⁻¹ := by
  obtain ⟨G, E, hsum, hG, hE⟩ := exists_zpowSub_add_add_eq_one (K := K) (m := m) a
  refine ⟨blockDiagonal fun _ ↦ G, blockDiagonal fun _ ↦ E, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [← blockDiagonal_add, ← blockDiagonal_add, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun _ ↦ hsum)
  · rw [blockDiagonal_apply]
    split_ifs
    · exact hG _ _
    · exact ⟨0, by simp⟩
  · rw [blockDiagonal_apply]
    split_ifs
    · exact hE _ _
    · simp

end LinearOrderedDivisionRing

/-- **The bound under two errors is asymptotically sharp.** Let `m > 0`, and let `E q` be square
matrices of size `N` whose entries are bounded in absolute value by a constant `C`. Then the lower
bound `(q N - ε₁ log_p e) / (q + b)` of `Matrix.le_rank_of_add_add_eq_one`, with `b = q (m - 1)` and
`ε₁ = ∑ i j, |E q i j|`, tends to `N / m` as `q → ∞`. For `p > 1`, the block diagonal matrices with
blocks `zpowSub (p ^ q) m` have such errors, with entries at most `p ^ (-q) ≤ 1`
(`Matrix.exists_blockDiagonal_zpowSub_add_add_eq_one`), entries in `p ^ (-b) ℤ`
(`Matrix.exists_blockDiagonal_zpowSub_apply_eq_intCast_div`), and rank exactly `N / m`
(`Matrix.rank_blockDiagonal_zpowSub`). -/
theorem tendsto_mul_card_sub_sum_abs_mul_logb_div_atTop_nhds_div {n : Type*} [Fintype n] (p : ℕ)
    {m : ℕ} (hm : 0 < m) {E : ℕ → Matrix n n ℝ} {C : ℝ} (hE : ∀ q i j, |E q i j| ≤ C) :
    Tendsto (fun q : ℕ ↦ ((q : ℝ) * Fintype.card n -
        (∑ i, ∑ j, |E q i j|) * Real.logb p (Real.exp 1)) / (q + (q * (m - 1) : ℕ)))
      atTop (𝓝 ((Fintype.card n : ℝ) / m)) := by
  set N : ℝ := (Fintype.card n : ℝ)
  set L := Real.logb p (Real.exp 1)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hqm : Tendsto (fun q : ℕ ↦ (q : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hm0
  -- `ε₁ ≤ N ^ 2 C` is bounded, so `ε₁ L / (q m)` tends to zero.
  have hε (q : ℕ) : |(∑ i, ∑ j, |E q i j|) * L| ≤ N * N * C * |L| := by
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      abs_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg L)
    calc ∑ i, ∑ j, |E q i j| ≤ ∑ _i : n, ∑ _j : n, C :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hE q i j
      _ = N * N * C := by simp [N, mul_assoc]
  have hzero : Tendsto (fun q : ℕ ↦ (∑ i, ∑ j, |E q i j|) * L / (q * m)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall fun q ↦ (abs_le.1 (hε q)).1)
      (.of_forall fun q ↦ (abs_le.1 (hε q)).2) hqm
  -- For `q > 0` the bound is `N / m - ε₁ L / (q m)`.
  refine (by simpa using tendsto_const_nhds.sub hzero :
    Tendsto (fun q : ℕ ↦ N / m - (∑ i, ∑ j, |E q i j|) * L / (q * m)) atTop (𝓝 (N / m))).congr'
    ((eventually_gt_atTop 0).mono fun q hq ↦ ?_)
  have hden : (q : ℝ) + (q * (m - 1) : ℕ) = q * m := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  dsimp only
  rw [hden]
  field_simp

end Matrix
