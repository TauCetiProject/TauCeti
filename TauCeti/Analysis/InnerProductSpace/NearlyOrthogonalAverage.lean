/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Averages of nearly orthogonal vectors

Let `v 0, …, v (n - 1)` be bounded vectors of an inner product space for which the inner products
`⟪v j, v (j + k)⟫` are small for every fixed lag `k ≥ 1`. Then their average has small norm: in a
block of `M` consecutive indices the diagonal contributes only `M` of the `M²` terms of the squared
norm of the sum, and the triangle inequality adds the blocks. No decay in `k` that is uniform in
the family is needed, and nothing is assumed about lags that grow with the family. This is the
weak law of large numbers for arrays whose correlations vanish at each fixed lag.

## Main results

* `TauCeti.norm_sum_range_le_of_norm_inner_le`: the bound
  `‖∑ j < n, v j‖ ≤ (n / M + 1) √(M B² + M² ε)`, if `‖v j‖ ≤ B` and the inner products at lags
  below `M` are at most `ε`.
* `TauCeti.tendsto_average_zero_of_norm_inner_le`: for a family of finite sequences whose lengths
  tend to infinity, the averages tend to `0` if the norms are bounded and, at each fixed positive
  lag, the inner products tend to `0` uniformly in the position.
-/

public section

open Filter Finset Topology
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A sum of at most `M` vectors of norm at most `B` with mutual inner products at most `ε`. -/
private theorem norm_sum_range_sq_le {v : ℕ → E} {r M : ℕ} (hr : r ≤ M) {B ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ j < r, ‖v j‖ ≤ B) (h : ∀ j k, j ≠ k → j < r → k < r → ‖⟪v j, v k⟫_𝕜‖ ≤ ε) :
    ‖∑ j ∈ range r, v j‖ ^ 2 ≤ M * B ^ 2 + M ^ 2 * ε := by
  have hr' : (r : ℝ) ≤ M := by exact_mod_cast hr
  have hself (x : E) : ‖⟪x, x⟫_𝕜‖ = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  calc ‖∑ j ∈ range r, v j‖ ^ 2
      = ‖∑ j ∈ range r, ∑ k ∈ range r, ⟪v j, v k⟫_𝕜‖ := by
        rw [← hself, sum_inner]
        simp only [inner_sum]
    _ ≤ ∑ j ∈ range r, ∑ k ∈ range r, ((if j = k then B ^ 2 else 0) + ε) := by
        refine norm_sum_le_of_le _ fun j hj ↦ norm_sum_le_of_le _ fun k hk ↦ ?_
        split_ifs with hjk
        · subst hjk
          rw [hself]
          have := hB j (mem_range.1 hj)
          have : ‖v j‖ ^ 2 ≤ B ^ 2 := by gcongr
          linarith
        · simpa using h j k hjk (mem_range.1 hj) (mem_range.1 hk)
    _ = r * B ^ 2 + r ^ 2 * ε := by
        simp only [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
        rw [sum_congr rfl fun j hj ↦ ite_eq_left hj, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ M * B ^ 2 + M ^ 2 * ε := by gcongr

variable (𝕜) in
/-- **Sums of nearly orthogonal vectors.** If `‖v j‖ ≤ B` for `j < n` and `‖⟪v j, v k⟫‖ ≤ ε` for
`j < k < n` with `k < j + M`, where `M > 0`, then
`‖∑ j < n, v j‖ ≤ (n / M + 1) √(M B² + M² ε)`. -/
theorem norm_sum_range_le_of_norm_inner_le {v : ℕ → E} {n M : ℕ} (hM : 0 < M) {B ε : ℝ}
    (hε : 0 ≤ ε) (hB : ∀ j < n, ‖v j‖ ≤ B)
    (h : ∀ j k, j < k → k < n → k < j + M → ‖⟪v j, v k⟫_𝕜‖ ≤ ε) :
    ‖∑ j ∈ range n, v j‖ ≤ (n / M + 1) * √(M * B ^ 2 + M ^ 2 * ε) := by
  set S := √(M * B ^ 2 + M ^ 2 * ε)
  -- The first `m ≤ n` vectors are cut into `q` blocks of at most `M` consecutive indices.
  have key (q : ℕ) : ∀ m ≤ n, m ≤ q * M → ‖∑ j ∈ range m, v j‖ ≤ q * S := by
    induction q with
    | zero => intro m _ hm; simp [Nat.le_zero.1 (by simpa using hm)]
    | succ q ih =>
      intro m hmn hm
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (min_le_left m (q * M))
      set a := min m (q * M)
      have hrM : r ≤ M := by rw [add_mul, one_mul] at hm; omega
      have hblock : ‖∑ j ∈ range r, v (a + j)‖ ≤ S := by
        refine Real.le_sqrt_of_sq_le (norm_sum_range_sq_le (𝕜 := 𝕜) hrM hε
          (fun j hj ↦ hB _ (by omega)) fun j k hjk hj hk ↦ ?_)
        obtain hlt | hlt := hjk.lt_or_gt
        · exact h _ _ (by omega) (by omega) (by omega)
        · rw [norm_inner_symm]
          exact h _ _ (by omega) (by omega) (by omega)
      rw [hr, sum_range_add]
      push_cast
      linarith [norm_add_le (∑ j ∈ range a, v j) (∑ j ∈ range r, v (a + j)),
        ih a (by omega) (min_le_right _ _)]
  refine (key (n / M + 1) n le_rfl (Nat.lt_div_mul_add hM |>.le.trans_eq (by ring))).trans ?_
  push_cast
  gcongr
  exact Nat.cast_div_le

variable (𝕜) in
/-- **Averages of nearly orthogonal vectors tend to `0`.** Let `v i 0, …, v i (N i - 1)` be finite
sequences whose lengths tend to infinity along `l`. If their norms are eventually at most `B` and,
for every lag `k > 0` and every `ε > 0`, eventually `‖⟪v i j, v i (j + k)⟫‖ ≤ ε` for all `j` with
`j + k < N i`, then the averages `(N i)⁻¹ ∑ j < N i, v i j` tend to `0`. -/
theorem tendsto_average_zero_of_norm_inner_le {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {v : ι → ℕ → E} {B : ℝ} (hB : ∀ᶠ i in l, ∀ j < N i, ‖v i j‖ ≤ B)
    (h : ∀ k, 0 < k → ∀ ε > 0, ∀ᶠ i in l, ∀ j, j + k < N i → ‖⟪v i j, v i (j + k)⟫_𝕜‖ ≤ ε) :
    Tendsto (fun i ↦ (N i : 𝕜)⁻¹ • ∑ j ∈ range (N i), v i j) l (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  -- Blocks of length `M` with inner products at most `1 / M` give the bound `2 √((B² + 1) / M)`.
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (B ^ 2 + 1) / δ ^ 2)
  have hM0 : (0 : ℝ) < M := (by positivity : 0 ≤ 4 * (B ^ 2 + 1) / δ ^ 2).trans_lt hM
  have hlag : ∀ᶠ i in l, ∀ k ∈ range M, 0 < k → ∀ j, j + k < N i →
      ‖⟪v i j, v i (j + k)⟫_𝕜‖ ≤ (M : ℝ)⁻¹ :=
    (eventually_all_finset _).2 fun k _ ↦ by
      by_cases hk : 0 < k
      · exact (h k hk _ (by positivity)).mono fun i hi _ ↦ hi
      · exact .of_forall fun i hk' ↦ absurd hk' hk
  filter_upwards [hB, hlag, hN.eventually_ge_atTop M] with i hBi hi hNi
  have hNi' : (M : ℝ) ≤ N i := by exact_mod_cast hNi
  have hN0 : (0 : ℝ) < N i := hM0.trans_le hNi'
  have hS : √(M * B ^ 2 + (M : ℝ) ^ 2 * (M : ℝ)⁻¹) < M * δ / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hM
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    field_simp
    nlinarith
  have hsum := norm_sum_range_le_of_norm_inner_le 𝕜 (v := v i) (Nat.cast_pos.1 hM0)
    (inv_nonneg.2 hM0.le) hBi fun j k hjk hk hkM ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      exact hi (m + 1) (mem_range.2 (by omega)) m.succ_pos j hk
  rw [norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_lt_iff₀ hN0]
  calc _ ≤ _ := hsum
    _ < ((N i : ℝ) / M + 1) * (M * δ / 2) := by gcongr
    _ = (N i + M) / 2 * δ := by field_simp
    _ ≤ N i * δ := by gcongr; linarith

end TauCeti
