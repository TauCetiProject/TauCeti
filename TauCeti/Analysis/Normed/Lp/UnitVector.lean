/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Centred unit vectors of `ℓ¹`

The vector `lp.single p i x` of `ℓᵖ` has the extended norm of `x`; in particular a unit vector
`e_k` of `ℓ¹` has extended norm one. The `ℓ¹` distance between `e_k` and the
uniform distribution `N⁻¹ ∑_{i < N} eᵢ` on the first `N` coordinates is `2 - 2 / N` whenever
`k < N`. Scaling by a real number `c` multiplies this distance by `‖c‖`.

## Main declarations

* `TauCeti.eNorm_lp_single`: the extended norm of `lp.single p i x`.
* `TauCeti.norm_lp_single_sub_smul_sum_lp_single`: the norm of `e_k - N⁻¹ ∑_{i < N} eᵢ`.
* `TauCeti.eNorm_smul_lp_single_sub_smul_sum_lp_single`: the extended norm of a real multiple
  of it.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- The vector of `ℓᵖ` with the single nonzero coordinate `x` has the extended norm of `x`. -/
@[simp]
theorem eNorm_lp_single {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : ι) (x : E i) :
    ‖lp.single p i x‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, lp.norm_single (zero_lt_one.trans_le Fact.out), ofReal_norm]

/-- Centring a unit vector of `ℓ¹` at the uniform distribution on the first `N` coordinates
moves it by `2 - 2 / N`. -/
theorem norm_lp_single_sub_smul_sum_lp_single {N k : ℕ} (hk : k < N) :
    ‖lp.single 1 k (1 : ℝ) - (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ)‖ =
      2 - 2 / N := by
  set w : ℕ → ℝ := fun i => (if i = k then 1 else 0) - (N : ℝ)⁻¹
  have hrepr : lp.single 1 k (1 : ℝ) - (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ) =
      ∑ i ∈ range N, lp.single 1 i (w i) := by
    simp only [w, lp.single_sub, sum_sub_distrib, smul_sum, ← lp.single_smul, smul_eq_mul,
      mul_one]
    congr 1
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun i _ hik => by simp [hik]]
    simp
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 1) (by simp) w (range N)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_of_lt hk
  -- `|δᵢₖ - 1/N| = δᵢₖ + 1/N - 2 δᵢₖ / N` since `δᵢₖ ∈ {0, 1}` and `1/N ≤ 1`.
  have habs (i : ℕ) : |w i| = (if i = k then 1 else 0) + (N : ℝ)⁻¹ -
      2 * ((N : ℝ)⁻¹ * if i = k then 1 else 0) := by
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    simp only [w]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      ring
  rw [hrepr, h]
  simp [habs, sum_sub_distrib, sum_add_distrib, sum_ite_eq', hk]
  field_simp
  ring

/-- A multiple `c • (e_k - N⁻¹ ∑_{i<N} eᵢ)` of a centred unit vector of `ℓ¹` has extended norm
`(2 - 2 / N) ‖c‖ₑ`. -/
theorem eNorm_smul_lp_single_sub_smul_sum_lp_single {N k : ℕ} (hk : k < N) (c : ℝ) :
    ‖c • (lp.single 1 k (1 : ℝ) - (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ))‖ₑ =
      ENNReal.ofReal (2 - 2 / N) * ‖c‖ₑ := by
  rw [eNorm_smul, ← ofReal_norm, ← ofReal_norm, norm_lp_single_sub_smul_sum_lp_single hk,
    mul_comm]

end TauCeti
