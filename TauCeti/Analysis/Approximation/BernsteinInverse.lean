/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TrigPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Polynomial.DerivativeBound
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder.DyadicSum

/-!
# Bernstein's inverse theorem of trigonometric approximation

Smooth functions are well approximated by trigonometric polynomials; Bernstein's inverse theorem is
the converse. If for every `n ≥ 1` some trigonometric polynomial of degree at most `n` is uniformly
within `M / n ^ (r + α)` of `g : ℝ → ℝ`, where `r : ℕ` and `0 < α < 1`, then `g` is `C^r` and its
`r`-th derivative is `α`-Hölder. At `α = 1` the conclusion fails: approximation at the rate
`n ^ (-(r + 1))` does not make the `r`-th derivative Lipschitz.

Both statements go through dyadic blocks. A function is approximable at the rate `n ^ (-s)` exactly
when it is a series of trigonometric polynomials of degrees `2 ^ j` and sizes `O(2 ^ (-j s))`.
Bernstein's inequality bounds the derivatives of the blocks, and summing the bounds gives the
regularity of the series.

## Main results

* `TauCeti.exists_trigPoly_error_le_iff_exists_hasSum`: the dyadic characterisation of the
  functions approximable at the rate `n ^ (-s)`, for `s > 0`.
* `TauCeti.contDiff_tsum_trigPoly`, `TauCeti.iteratedDeriv_tsum_trigPoly`,
  `TauCeti.exists_holderWith_iteratedDeriv_tsum_trigPoly`: regularity of a series of blocks.
* `TauCeti.contDiff_and_exists_holderWith_iteratedDeriv_of_trigPoly_error_le`: Bernstein's inverse
  theorem.
* `TauCeti.not_lipschitzWith_tsum_inv_two_pow_mul_sin`: the function `∑ 2 ^ (-j) sin (2 ^ j θ)` is
  not Lipschitz.
* `TauCeti.exists_contDiff_trigPoly_error_le_and_not_lipschitzWith_iteratedDeriv`: the failure of
  the inverse theorem at `α = 1`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 7,
  Theorem 3.3, and Chapter 2, §9.
-/

public section

noncomputable section

open Filter Finset Real
open scoped NNReal

namespace TauCeti

variable {a b : ℕ → ℕ → ℝ} {r : ℕ} {s K : ℝ}

private theorem inv_two_rpow_mem_Ico (hs : 0 < s) : ((2 : ℝ) ^ s)⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_rpow one_lt_two hs)⟩

private theorem div_two_pow_rpow (K s : ℝ) (j : ℕ) :
    K / ((2 : ℝ) ^ j) ^ s = K * ((2 : ℝ) ^ s)⁻¹ ^ j := by
  rw [← Real.rpow_pow_comm zero_le_two, inv_pow, div_eq_mul_inv]

/-- The differences of consecutive terms of a sequence of trigonometric polynomials of degrees
`2 ^ j` are again trigonometric polynomials of degrees `2 ^ j`. -/
private theorem exists_trigPoly_two_pow_eq_sub (A B : ℕ → ℕ → ℝ) :
    ∃ a b : ℕ → ℕ → ℝ,
      (∀ θ, trigPoly (2 ^ 0) (a 0) (b 0) θ = trigPoly (2 ^ 0) (A 0) (B 0) θ) ∧
      ∀ j θ, trigPoly (2 ^ (j + 1)) (a (j + 1)) (b (j + 1)) θ =
        trigPoly (2 ^ (j + 1)) (A (j + 1)) (B (j + 1)) θ - trigPoly (2 ^ j) (A j) (B j) θ := by
  choose A' B' h using fun j ↦ exists_trigPoly_eq_of_le
    (Nat.pow_le_pow_right two_pos (Nat.le_succ j)) (A j) (B j)
  refine ⟨fun j ↦ j.casesOn (A 0) fun i ↦ A (i + 1) - A' i,
    fun j ↦ j.casesOn (B 0) fun i ↦ B (i + 1) - B' i, fun _ ↦ rfl, fun j θ ↦ ?_⟩
  exact (trigPoly_sub _ _ _ _ _ θ).trans (congrArg _ (h j θ))

/-- A function approximable at the rate `n ^ (-s)` is the sum of a dyadic series of rate `s`: the
blocks are the differences of consecutive approximations of degrees `2 ^ j`. -/
private theorem exists_hasSum_of_trigPoly_error_le {g : ℝ → ℝ} {M : ℝ} (hs : 0 < s)
    (hM : ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ → ℝ, ∀ θ, |g θ - trigPoly n a b θ| ≤ M / (n : ℝ) ^ s) :
    ∃ (K : ℝ) (a b : ℕ → ℕ → ℝ),
      (∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ s) ∧
      ∀ θ, HasSum (fun j ↦ trigPoly (2 ^ j) (a j) (b j) θ) (g θ) := by
  obtain ⟨hq0, hq1⟩ := inv_two_rpow_mem_Ico hs
  choose A B hAB using fun j : ℕ ↦ hM (2 ^ j) Nat.one_le_two_pow
  push_cast at hAB
  obtain ⟨a, b, hzero, hsucc⟩ := exists_trigPoly_two_pow_eq_sub A B
  set L := ∑ k ∈ range (2 ^ 0 + 1), (|A 0 k| + |B 0 k|)
  have hL : 0 ≤ L := (abs_nonneg _).trans (abs_trigPoly_le _ (A 0) (B 0) 0)
  have hM0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hAB 0 0)
  -- The first block is bounded by its coefficients, the others by the triangle inequality.
  have hbound (j : ℕ) (θ : ℝ) :
      |trigPoly (2 ^ j) (a j) (b j) θ| ≤ (L + M * (1 + 2 ^ s)) / ((2 : ℝ) ^ j) ^ s := by
    cases j with
    | zero =>
      rw [hzero, pow_zero (2 : ℝ), one_rpow, div_one]
      exact (abs_trigPoly_le _ _ _ θ).trans (le_add_of_nonneg_right (by positivity))
    | succ i =>
      rw [hsucc]
      calc _ ≤ |trigPoly (2 ^ (i + 1)) (A (i + 1)) (B (i + 1)) θ - g θ| +
              |g θ - trigPoly (2 ^ i) (A i) (B i) θ| := abs_sub_le _ _ _
        _ ≤ M / ((2 : ℝ) ^ (i + 1)) ^ s + M / ((2 : ℝ) ^ i) ^ s :=
            add_le_add ((abs_sub_comm _ _).trans_le (hAB (i + 1) θ)) (hAB i θ)
        _ = M * (1 + 2 ^ s) / ((2 : ℝ) ^ (i + 1)) ^ s := by
            rw [pow_succ, mul_rpow (by positivity) zero_le_two]
            field_simp
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hL
  refine ⟨_, a, b, hbound, fun θ ↦ ?_⟩
  -- The partial sums telescope to the approximations, which converge to `g θ`.
  have hpartial (n : ℕ) : ∑ j ∈ range (n + 1), trigPoly (2 ^ j) (a j) (b j) θ =
      trigPoly (2 ^ n) (A n) (B n) θ := by
    induction n with
    | zero => rw [zero_add, sum_range_one, hzero]
    | succ n ih => rw [sum_range_succ, ih, hsucc, add_sub_cancel]
  have hsum : Summable fun j ↦ trigPoly (2 ^ j) (a j) (b j) θ :=
    .of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _) fun j ↦
      (hbound j θ).trans_eq (div_two_pow_rpow _ s j)
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  simp only [hpartial]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (mul_zero M ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M))
  rw [norm_sub_rev, ← div_two_pow_rpow]
  exact hAB n θ

/-- The sum of a dyadic series of rate `s` is approximable at the rate `n ^ (-s)`: the approximation
of degree `n` is the sum of the blocks of degrees at most `n`. -/
private theorem exists_trigPoly_error_le_of_hasSum {g : ℝ → ℝ} (hs : 0 < s)
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ s)
    (hg : ∀ θ, HasSum (fun j ↦ trigPoly (2 ^ j) (a j) (b j) θ) (g θ)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a' b' : ℕ → ℝ, ∀ θ,
      |g θ - trigPoly n a' b' θ| ≤ K * (1 - ((2 : ℝ) ^ s)⁻¹)⁻¹ / (n : ℝ) ^ s := by
  have hq1 := (inv_two_rpow_mem_Ico hs).2
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0 0)
  set J := Nat.log 2 n + 1
  have hraise : ∀ j ∈ range J, ∃ a' b' : ℕ → ℝ,
      ∀ θ, trigPoly n a' b' θ = trigPoly (2 ^ j) (a j) (b j) θ := fun j hj ↦
    exists_trigPoly_eq_of_le ((Nat.pow_le_pow_right two_pos (mem_range_succ_iff.1 hj)).trans
      (Nat.pow_log_le_self 2 (by lia))) _ _
  choose! a' b' h using hraise
  refine ⟨∑ j ∈ range J, a' j, ∑ j ∈ range J, b' j, fun θ ↦ ?_⟩
  rw [trigPoly_sum, sum_congr rfl fun j hj ↦ h j hj θ]
  have hn' : (n : ℝ) ≤ 2 ^ J := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  calc |g θ - ∑ j ∈ range J, trigPoly (2 ^ j) (a j) (b j) θ|
      ≤ K * ((2 : ℝ) ^ s)⁻¹ ^ J / (1 - ((2 : ℝ) ^ s)⁻¹) :=
        (abs_sub_comm _ _).trans_le (norm_sub_le_of_geometric_bound_of_hasSum hq1
          (fun j ↦ (hK j θ).trans_eq (div_two_pow_rpow K s j)) (hg θ) J)
    _ = K * (1 - ((2 : ℝ) ^ s)⁻¹)⁻¹ / ((2 : ℝ) ^ J) ^ s := by
        rw [← div_two_pow_rpow, div_eq_mul_inv, div_mul_eq_mul_div]
    _ ≤ _ := by
        have := sub_nonneg.2 hq1.le
        gcongr

/-- **Dyadic characterisation of approximability.** For `s > 0`, a function `g` is uniformly within
`O(n ^ (-s))` of trigonometric polynomials of degree at most `n`, for every `n ≥ 1`, if and only if
it is the sum of a series of trigonometric polynomials of degrees at most `2 ^ j` that are uniformly
`O(2 ^ (-j s))`. -/
theorem exists_trigPoly_error_le_iff_exists_hasSum {g : ℝ → ℝ} (hs : 0 < s) :
    (∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ → ℝ, ∀ θ, |g θ - trigPoly n a b θ| ≤ M / (n : ℝ) ^ s) ↔
      ∃ (K : ℝ) (a b : ℕ → ℕ → ℝ),
        (∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ s) ∧
        ∀ θ, HasSum (fun j ↦ trigPoly (2 ^ j) (a j) (b j) θ) (g θ) :=
  ⟨fun ⟨_, hM⟩ ↦ exists_hasSum_of_trigPoly_error_le hs hM,
    fun ⟨_, _, _, hK, hg⟩ ↦ ⟨_, fun _ hn ↦ exists_trigPoly_error_le_of_hasSum hs hK hg hn⟩⟩

/-- Bernstein's inequality for the blocks of a dyadic series of rate `r + s`. -/
private theorem abs_iteratedDeriv_block_le
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ ((r : ℝ) + s))
    (m j : ℕ) (x : ℝ) :
    |iteratedDeriv m (trigPoly (2 ^ j) (a j) (b j)) x| ≤
      ((2 : ℝ) ^ j) ^ m / ((2 : ℝ) ^ j) ^ r * (K * ((2 : ℝ) ^ s)⁻¹ ^ j) := by
  refine (abs_iteratedDeriv_trigPoly_le m _ _ _ (hK j) x).trans_eq ?_
  rw [rpow_add (by positivity), rpow_natCast, ← div_two_pow_rpow]
  push_cast
  field_simp

/-- The derivatives of order at most `r` of the blocks of a dyadic series of rate `r + s` decay
geometrically with ratio `2 ^ (-s)`. -/
private theorem norm_iteratedDeriv_block_le
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ ((r : ℝ) + s))
    (m : ℕ) (hm : m ≤ r) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv m (trigPoly (2 ^ j) (a j) (b j)) x‖ ≤ K * ((2 : ℝ) ^ s)⁻¹ ^ j := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0 0)
  refine (abs_iteratedDeriv_block_le hK m j x).trans (mul_le_of_le_one_left (by positivity) ?_)
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hm) (by positivity)

/-- A series of trigonometric polynomials of degrees at most `2 ^ j` that are uniformly
`O(2 ^ (-j (r + s)))`, with `s > 0`, is `C^r`. -/
theorem contDiff_tsum_trigPoly (hs : 0 < s)
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ ((r : ℝ) + s)) :
    ContDiff ℝ r fun θ ↦ ∑' j, trigPoly (2 ^ j) (a j) (b j) θ :=
  contDiff_tsum_of_norm_iteratedFDeriv_le_geometric (B := fun _ ↦ K)
    (fun _ ↦ contDiff_trigPoly _ _ _) (inv_two_rpow_mem_Ico hs).1 (inv_two_rpow_mem_Ico hs).2
    fun m hm j x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact norm_iteratedDeriv_block_le hK m hm j x

/-- A series of trigonometric polynomials of degrees at most `2 ^ j` that are uniformly
`O(2 ^ (-j (r + s)))`, with `s > 0`, can be differentiated term by term through order `r`. -/
theorem iteratedDeriv_tsum_trigPoly (hs : 0 < s)
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ ((r : ℝ) + s))
    {m : ℕ} (hm : m ≤ r) :
    iteratedDeriv m (fun θ ↦ ∑' j, trigPoly (2 ^ j) (a j) (b j) θ) =
      fun θ ↦ ∑' j, iteratedDeriv m (trigPoly (2 ^ j) (a j) (b j)) θ :=
  iteratedDeriv_tsum_of_norm_iteratedDeriv_le_geometric (B := fun _ ↦ K)
    (fun _ ↦ contDiff_trigPoly _ _ _) (inv_two_rpow_mem_Ico hs).1 (inv_two_rpow_mem_Ico hs).2
    (norm_iteratedDeriv_block_le hK) hm

/-- The `r`-th derivative of a series of trigonometric polynomials of degrees at most `2 ^ j` that
are uniformly `O(2 ^ (-j (r + α)))`, with `0 < α < 1`, is `α`-Hölder. -/
theorem exists_holderWith_iteratedDeriv_tsum_trigPoly {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : ∀ j θ, |trigPoly (2 ^ j) (a j) (b j) θ| ≤ K / ((2 : ℝ) ^ j) ^ ((r : ℝ) + α)) :
    ∃ C : ℝ≥0, HolderWith C α
      (iteratedDeriv r fun θ ↦ ∑' j, trigPoly (2 ^ j) (a j) (b j) θ) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0 0)
  lift K to ℝ≥0 using hK0
  rw [iteratedDeriv_tsum_trigPoly (NNReal.coe_pos.2 hα0) hK le_rfl]
  obtain ⟨C, hC⟩ := exists_holderWith_tsum_of_rpow_mul_le (X := ℝ) (Y := ℝ) hα0 hα1
  have hpow (j : ℕ) : (2 : ℝ) ^ ((α : ℝ) * j) * (((2 : ℝ) ^ (α : ℝ))⁻¹ ^ j) = 1 := by
    rw [rpow_mul_natCast zero_le_two, inv_pow, mul_inv_cancel₀ (by positivity)]
  refine ⟨_, hC _ K K (fun j x ↦ ?_) fun j x y ↦ ?_⟩
  · calc _ ≤ (2 : ℝ) ^ ((α : ℝ) * j) * (K * ((2 : ℝ) ^ (α : ℝ))⁻¹ ^ j) := by
          gcongr
          exact norm_iteratedDeriv_block_le hK r le_rfl j x
      _ = K := by rw [mul_left_comm, hpow, mul_one]
  · have hderiv (z : ℝ) : ‖deriv (iteratedDeriv r (trigPoly (2 ^ j) (a j) (b j))) z‖ ≤
        2 ^ j * (K * ((2 : ℝ) ^ (α : ℝ))⁻¹ ^ j) := by
      rw [← iteratedDeriv_succ]
      refine (abs_iteratedDeriv_block_le hK (r + 1) j z).trans_eq ?_
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ ↦ ((contDiff_trigPoly (2 ^ j) (a j) (b j) (m := r + 1)).differentiable_iteratedDeriv
        r (by exact_mod_cast r.lt_succ_self)) z)
      (fun z _ ↦ hderiv z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    calc _ ≤ (2 : ℝ) ^ ((α : ℝ) * j) * (2 ^ j * (K * ((2 : ℝ) ^ (α : ℝ))⁻¹ ^ j) * ‖x - y‖) := by
          rw [dist_eq_norm]
          gcongr
      _ = 2 ^ ((α : ℝ) * j) * ((2 : ℝ) ^ (α : ℝ))⁻¹ ^ j * (K * 2 ^ j * dist x y) := by
          rw [dist_eq_norm]; ring
      _ = _ := by rw [hpow, one_mul]

/-- **Bernstein's inverse theorem.** Let `0 < α < 1`. If for every `n ≥ 1` the function `g` is
uniformly within `M / n ^ (r + α)` of a trigonometric polynomial of degree at most `n`, then `g` is
`C^r` and its `r`-th derivative is `α`-Hölder. The restriction `α < 1` is needed, by
`TauCeti.exists_contDiff_trigPoly_error_le_and_not_lipschitzWith_iteratedDeriv`. -/
theorem contDiff_and_exists_holderWith_iteratedDeriv_of_trigPoly_error_le
    {g : ℝ → ℝ} {α : ℝ≥0} {M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hg : ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ → ℝ, ∀ θ,
      |g θ - trigPoly n a b θ| ≤ M / (n : ℝ) ^ ((r : ℝ) + α)) :
    ContDiff ℝ r g ∧ ∃ C : ℝ≥0, HolderWith C α (iteratedDeriv r g) := by
  have hα : (0 : ℝ) < α := hα0
  obtain ⟨K, a, b, hK, hsum⟩ :=
    (exists_trigPoly_error_le_iff_exists_hasSum (by positivity)).1 ⟨M, hg⟩
  obtain rfl : (fun θ ↦ ∑' j, trigPoly (2 ^ j) (a j) (b j) θ) = g :=
    funext fun θ ↦ (hsum θ).tsum_eq
  exact ⟨contDiff_tsum_trigPoly hα hK, exists_holderWith_iteratedDeriv_tsum_trigPoly hα0 hα1 hK⟩

/-- The lacunary series `∑ 2 ^ (-j) sin (2 ^ j θ)` is not Lipschitz: at `θ = π / 2 ^ m` it is at
least `2 m / 2 ^ m`. -/
theorem not_lipschitzWith_tsum_inv_two_pow_mul_sin (C : ℝ≥0) :
    ¬ LipschitzWith C fun θ : ℝ ↦ ∑' j : ℕ, ((2 : ℝ) ^ j)⁻¹ * sin (2 ^ j * θ) := by
  intro hC
  obtain ⟨m, hm⟩ := exists_nat_gt (C * π / 2)
  -- At `θ = π / 2 ^ m` the terms with `j ≥ m` vanish and the other `m` terms are at least
  -- `2 / 2 ^ m`.
  have hzero (j : ℕ) (hj : j ∉ range m) : ((2 : ℝ) ^ j)⁻¹ * sin (2 ^ j * (π / 2 ^ m)) = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt mem_range.2 hj))
    have : (2 : ℝ) ^ (m + i) * (π / 2 ^ m) = (2 ^ i : ℕ) * π := by
      push_cast
      field_simp
      ring
    rw [this, sin_nat_mul_pi, mul_zero]
  have hterm (j : ℕ) (hj : j ∈ range m) :
      2 / 2 ^ m ≤ ((2 : ℝ) ^ j)⁻¹ * sin (2 ^ j * (π / 2 ^ m)) := by
    have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (mem_range.1 hj)
    have hle : (2 : ℝ) ^ j * (π / 2 ^ m) ≤ π / 2 :=
      calc (2 : ℝ) ^ j * (π / 2 ^ m) = 2 ^ (j + 1) * (π / 2 / 2 ^ m) := by ring
        _ ≤ 2 ^ m * (π / 2 / 2 ^ m) := by gcongr
        _ = π / 2 := by field_simp
    calc 2 / 2 ^ m = ((2 : ℝ) ^ j)⁻¹ * (2 / π * (2 ^ j * (π / 2 ^ m))) := by field_simp
      _ ≤ _ := by gcongr; exact mul_le_sin (by positivity) hle
  have hlow := card_nsmul_le_sum _ _ _ hterm
  have hdist := hC.dist_le_mul (π / 2 ^ m) 0
  simp only [mul_zero, sin_zero, tsum_zero, dist_zero_right, tsum_eq_sum hzero] at hdist
  rw [card_range, nsmul_eq_mul] at hlow
  have hle : m * (2 / 2 ^ m) ≤ C * (π / 2 ^ m) := by
    simpa only [norm_of_nonneg (show 0 ≤ π / 2 ^ m by positivity)] using
      (hlow.trans (le_abs_self _)).trans hdist
  have hlt : C * (π / 2 ^ m) < m * (2 / 2 ^ m) :=
    calc C * (π / 2 ^ m) = C * π / 2 * (2 / 2 ^ m) := by field_simp
      _ < m * (2 / 2 ^ m) := by gcongr
  exact hle.not_gt hlt

/-- **Bernstein's inverse theorem fails at `α = 1`.** For every `r` there is a `2π`-periodic `C^r`
function that is uniformly within `O(n ^ (-(r + 1)))` of trigonometric polynomials of degree at most
`n`, for every `n ≥ 1`, but whose `r`-th derivative is not Lipschitz. -/
theorem exists_contDiff_trigPoly_error_le_and_not_lipschitzWith_iteratedDeriv (r : ℕ) :
    ∃ g : ℝ → ℝ, Function.Periodic g (2 * π) ∧ ContDiff ℝ r g ∧
      (∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ → ℝ, ∀ θ,
        |g θ - trigPoly n a b θ| ≤ M / (n : ℝ) ^ (r + 1)) ∧
      ∀ C : ℝ≥0, ¬ LipschitzWith C (iteratedDeriv r g) := by
  -- The `r`-th derivative of the block `(2 ^ j) ^ (-r - 1) sin (2 ^ j θ - r π / 2)` is
  -- `2 ^ (-j) sin (2 ^ j θ)`.
  set c : ℕ → ℝ := fun j ↦ (((2 : ℝ) ^ j) ^ (r + 1))⁻¹
  set a : ℕ → ℕ → ℝ := fun j ↦ Pi.single (2 ^ j) (-(c j * sin (r * (π / 2))))
  set b : ℕ → ℕ → ℝ := fun j ↦ Pi.single (2 ^ j) (c j * cos (r * (π / 2)))
  have hblock (j : ℕ) (θ : ℝ) :
      trigPoly (2 ^ j) (a j) (b j) θ = c j * sin (2 ^ j * θ - r * (π / 2)) := by
    rw [trigPoly_single le_rfl, sin_sub]
    push_cast
    ring
  have hK (j : ℕ) (θ : ℝ) :
      |trigPoly (2 ^ j) (a j) (b j) θ| ≤ 1 / ((2 : ℝ) ^ j) ^ ((r : ℝ) + 1) := by
    rw [hblock, abs_mul, abs_of_nonneg (by positivity), one_div, ← Nat.cast_add_one, rpow_natCast]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hsum (θ : ℝ) : Summable fun j ↦ trigPoly (2 ^ j) (a j) (b j) θ :=
    .of_norm_bounded ((summable_geometric_of_lt_one (inv_two_rpow_mem_Ico (by positivity)).1
      (inv_two_rpow_mem_Ico (by positivity)).2).mul_left _) fun j ↦
        (hK j θ).trans_eq (div_two_pow_rpow _ _ j)
  have hderiv (j : ℕ) (θ : ℝ) :
      iteratedDeriv r (trigPoly (2 ^ j) (a j) (b j)) θ = ((2 : ℝ) ^ j)⁻¹ * sin (2 ^ j * θ) := by
    rw [funext (hblock j), iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (f := fun y ↦ sin (y - r * (π / 2))) (by fun_prop),
      iteratedDeriv_comp_sub_const]
    simp only [iteratedDeriv_sin_eq_sin_add, sub_add_cancel, c]
    field_simp
    ring
  refine ⟨fun θ ↦ ∑' j, trigPoly (2 ^ j) (a j) (b j) θ,
    fun θ ↦ tsum_congr fun j ↦ periodic_trigPoly _ _ _ θ, contDiff_tsum_trigPoly one_pos hK, ?_,
    fun C ↦ ?_⟩
  · simpa only [← rpow_natCast, Nat.cast_add, Nat.cast_one] using
      (exists_trigPoly_error_le_iff_exists_hasSum (by positivity)).2
        ⟨1, a, b, hK, fun θ ↦ (hsum θ).hasSum⟩
  · rw [iteratedDeriv_tsum_trigPoly one_pos hK le_rfl]
    simpa only [hderiv] using not_lipschitzWith_tsum_inv_two_pow_mul_sin C

end TauCeti
