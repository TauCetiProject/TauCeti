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
`1 / (μ √(4 + μ²))` for `m = μ²`. It tends to `∞` as `m → 0`, so in dimension one the free lattice field has no massless
infinite-volume limit.
-/

public section

noncomputable section

open Filter Topology Real

namespace TauCeti.Examples.FreeField

variable {m : ℝ}

/-- The decay rate `r = (2 + m - √(m (4 + m))) / 2` of the one-dimensional lattice Green
function. -/
def decayRate (m : ℝ) : ℝ := (2 + m - √(m * (4 + m))) / 2

private theorem sq_sqrt_mul (hm : 0 < m) : √(m * (4 + m)) ^ 2 = m * (4 + m) :=
  sq_sqrt (by positivity)

/-- The decay rate is a root of `r² - (2 + m) r + 1`. -/
theorem decayRate_sq (hm : 0 < m) : decayRate m ^ 2 = (2 + m) * decayRate m - 1 := by
  rw [decayRate]
  linear_combination (1 / 4) * sq_sqrt_mul hm

theorem decayRate_pos (hm : 0 < m) : 0 < decayRate m := by
  have h : √(m * (4 + m)) < 2 + m := (sqrt_lt' (by linarith)).2 (by nlinarith)
  rw [decayRate]
  linarith

theorem decayRate_lt_one (hm : 0 < m) : decayRate m < 1 := by
  have h : m < √(m * (4 + m)) := (lt_sqrt hm.le).2 (by nlinarith)
  rw [decayRate]
  linarith

/-- **The lattice Green function of `ℤ`**: `G_m x = r^{|x|} / √(m (4 + m))` for `m > 0`. -/
theorem latticeGreen_one (hm : 0 < m) (x : Fin 1 → ℤ) :
    latticeGreen m x = decayRate m ^ (x 0).natAbs / √(m * (4 + m)) := by
  set r := decayRate m with hr
  set s := √(m * (4 + m))
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (2 + m) * r - 1 := decayRate_sq hm
  have hrs : 2 * r = 2 + m - s := by rw [hr, decayRate]; ring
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
    obtain ⟨n, hn | hn⟩ := (x 0).eq_nat_or_neg
    all_goals
      rw [hn]
      rcases n with _ | n
      · simp only [Nat.cast_zero, neg_zero, zero_add, zero_sub, Int.natAbs_zero, Int.natAbs_neg,
          Int.natAbs_one, pow_zero, pow_one, ite_true]
        field_simp
        linear_combination -hrs
    · have h₁ : (((n + 1 : ℕ) : ℤ) + 1).natAbs = n + 2 := by omega
      have h₂ : (((n + 1 : ℕ) : ℤ) - 1).natAbs = n := by omega
      rw [h₁, h₂, Int.natAbs_natCast, ite_eq_right (by omega)]
      field_simp
      linear_combination -r ^ n * hr2
    · have h₁ : (-((n + 1 : ℕ) : ℤ) + 1).natAbs = n := by omega
      have h₂ : (-((n + 1 : ℕ) : ℤ) - 1).natAbs = n + 2 := by omega
      rw [h₁, h₂, Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right (by omega)]
      field_simp
      linear_combination -r ^ n * hr2

/-- In dimension one `G_m 0 = 1 / √(m (4 + m))` for `m > 0`. -/
theorem latticeGreen_one_zero (hm : 0 < m) :
    latticeGreen m (0 : Fin 1 → ℤ) = 1 / √(m * (4 + m)) := by
  simp [latticeGreen_one hm]

/-- In dimension one with mass `μ > 0`, that is `m = μ²`, `G 0 = 1 / (μ √(4 + μ²))`. -/
theorem latticeGreen_one_sq_zero {μ : ℝ} (hμ : 0 < μ) :
    latticeGreen (μ ^ 2) (0 : Fin 1 → ℤ) = 1 / (μ * √(4 + μ ^ 2)) := by
  rw [latticeGreen_one_zero (by positivity), sqrt_mul (sq_nonneg μ), sqrt_sq hμ.le]

/-- In dimension one the Green function at the origin diverges in the massless limit. -/
theorem tendsto_latticeGreen_one_zero :
    Tendsto (fun m : ℝ ↦ latticeGreen m (0 : Fin 1 → ℤ)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun m : ℝ ↦ √(m * (4 + m))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hm : 0 < m := hm
      exact sqrt_pos.2 (by positivity)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [latticeGreen_one_zero hm, Function.comp_apply, one_div]

end TauCeti.Examples.FreeField
