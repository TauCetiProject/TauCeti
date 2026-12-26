/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Green

/-!
# The lattice Green function in dimension one

For `m > 0` the Green function of `m - Δ` on `ℤ` is explicit,

`G_m x = r^{|x|} / √(m (4 + m))`, `r = (2 + m - √(m (4 + m))) / 2`,

where `r ∈ (0, 1)` is a root of `r² - (2 + m) r + 1 = 0`. In particular
`G_m 0 = (2π)⁻¹ ∫_{-π}^{π} dp / (2 - 2 cos p + m) = 1 / √(m (4 + m))`, which is
`1 / (μ √(4 + μ²))` for `m = μ²`. It tends to `∞` as `m → 0⁺`.

This is the check in dimension one of the infinite-volume limit of the free lattice field: by
`TauCeti.LatticeFieldTheory.tendsto_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling`
the two-point functions `⟨φ_x φ_y⟩` of the free field with mass term `m` on finite sets `S ⊆ ℤ^d`
converge to `G_m (x - y)` as `S` increases to `ℤ^d`. So this file gives the infinite-volume
two-point function on `ℤ` explicitly, and shows that the variance `⟨φ_0²⟩ = G_m 0` diverges in the
massless limit `m → 0⁺`.
-/

public section

noncomputable section

open Filter Topology Real

namespace TauCeti.Examples.FreeField

variable {m : ℝ}

/-- The decay rate `r = (2 + m - √(m (4 + m))) / 2` of the one-dimensional lattice Green
function. -/
def decayRate (m : ℝ) : ℝ := (2 + m - √(m * (4 + m))) / 2

/-- Unfolding `TauCeti.Examples.FreeField.decayRate`. -/
theorem decayRate_def (m : ℝ) : decayRate m = (2 + m - √(m * (4 + m))) / 2 := (rfl)

private theorem sq_sqrt_mul (hm : 0 < m) : √(m * (4 + m)) ^ 2 = m * (4 + m) :=
  sq_sqrt (by positivity)

/-- The decay rate is a root of `r² - (2 + m) r + 1`. -/
theorem decayRate_sq (hm : 0 < m) : decayRate m ^ 2 = (2 + m) * decayRate m - 1 := by
  rw [decayRate_def]
  linear_combination (1 / 4) * sq_sqrt_mul hm

theorem decayRate_pos (hm : 0 < m) : 0 < decayRate m := by
  have h : √(m * (4 + m)) < 2 + m := (sqrt_lt' (by linarith)).2 (by nlinarith)
  rw [decayRate_def]
  linarith

theorem decayRate_lt_one (hm : 0 < m) : decayRate m < 1 := by
  have h : m < √(m * (4 + m)) := (lt_sqrt hm.le).2 (by nlinarith)
  rw [decayRate_def]
  linarith

/-- The sum of the values of `k ↦ r ^ |k|` at the two neighbours of an integer `k ≠ 0`. -/
private theorem pow_natAbs_add_one_add_pow_natAbs_sub_one (r : ℝ) {k : ℤ} (hk : k ≠ 0) :
    r ^ (k + 1).natAbs + r ^ (k - 1).natAbs = r ^ (k.natAbs - 1) * (r ^ 2 + 1) := by
  wlog h : 0 < k generalizing k
  · have := this (neg_ne_zero.2 hk) (by omega)
    rwa [show (-k + 1).natAbs = (k - 1).natAbs by omega,
      show (-k - 1).natAbs = (k + 1).natAbs by omega, Int.natAbs_neg, add_comm] at this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk)
  rw [show (k + 1).natAbs = n + 2 by omega, show (k - 1).natAbs = n by omega,
    show k.natAbs - 1 = n by omega]
  ring

/-- **The lattice Green function of `ℤ`**: `G_m x = r^{|x|} / √(m (4 + m))` for `m > 0`. -/
theorem latticeGreen_fin_one (hm : 0 < m) (x : Fin 1 → ℤ) :
    latticeGreen m x = decayRate m ^ (x 0).natAbs / √(m * (4 + m)) := by
  set r := decayRate m with hr
  set s := √(m * (4 + m))
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (2 + m) * r - 1 := decayRate_sq hm
  have hrs : 2 * r = 2 + m - s := by rw [hr, decayRate_def]; ring
  refine (congrFun (eq_latticeGreen_of_tendsto_cofinite hm.le (.inl hm)
    (H := fun x : Fin 1 → ℤ ↦ r ^ (x 0).natAbs / s) ?_ fun x ↦ ?_) x).symm
  · -- `|x| → ∞` along the cofinite filter of `ℤ`.
    have habs : Tendsto (fun x : Fin 1 → ℤ ↦ (x 0).natAbs) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      refine Tendsto.cofinite_of_finite_preimage_singleton fun n ↦
        (Set.toFinite {fun _ : Fin 1 ↦ (n : ℤ), fun _ ↦ -(n : ℤ)}).subset fun x hx ↦ ?_
      rcases Int.natAbs_eq_iff.1 (hx : (x 0).natAbs = n) with h | h
      · exact .inl (funext fun i ↦ by rw [Subsingleton.elim i 0, h])
      · exact .inr (funext fun i ↦ by rw [Subsingleton.elim i 0, h])
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (decayRate_pos hm).le
      (decayRate_lt_one hm)).comp habs).div_const s
  · have h0 : x = 0 ↔ x 0 = 0 := by
      simp [funext_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, h0, Nat.cast_one, mul_one]
    rcases eq_or_ne (x 0) 0 with h | h
    · simp only [h, zero_add, zero_sub, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one, pow_zero,
        pow_one, ite_true]
      field_simp
      linear_combination -hrs
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 h)
      rw [← add_div, pow_natAbs_add_one_add_pow_natAbs_sub_one r h, hn, ite_eq_right h,
        Nat.succ_eq_add_one, add_tsub_cancel_right]
      linear_combination (-r ^ n / s) * hr2

/-- In dimension one `G_m 0 = 1 / √(m (4 + m))` for `m > 0`. -/
theorem latticeGreen_fin_one_zero (hm : 0 < m) :
    latticeGreen m (0 : Fin 1 → ℤ) = 1 / √(m * (4 + m)) := by
  simp [latticeGreen_fin_one hm]

/-- In dimension one with mass `μ > 0`, that is `m = μ²`, `G 0 = 1 / (μ √(4 + μ²))`. -/
theorem latticeGreen_fin_one_sq_zero {μ : ℝ} (hμ : 0 < μ) :
    latticeGreen (μ ^ 2) (0 : Fin 1 → ℤ) = 1 / (μ * √(4 + μ ^ 2)) := by
  rw [latticeGreen_fin_one_zero (by positivity), sqrt_mul (sq_nonneg μ), sqrt_sq hμ.le]

/-- In dimension one the Green function at the origin diverges in the massless limit. -/
theorem tendsto_latticeGreen_fin_one_zero :
    Tendsto (fun m : ℝ ↦ latticeGreen m (0 : Fin 1 → ℤ)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun m : ℝ ↦ √(m * (4 + m))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hm : 0 < m := hm
      exact sqrt_pos.2 (by positivity)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [latticeGreen_fin_one_zero hm, Function.comp_apply, one_div]

end TauCeti.Examples.FreeField
