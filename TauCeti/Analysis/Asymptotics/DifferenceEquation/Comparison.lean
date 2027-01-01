/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient

/-!
# Comparing solutions of second-order linear difference equations by their size

Consider the difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

over a normed field, with arbitrary coefficients. The Casoratian
`w n * v (n + 1) - w (n + 1) * v n` of two solutions is multiplied by `g n` at each step
(`TauCeti.casoratian_add_one_of_difference_eq_zero`). Bounds on `‖g n‖` therefore control how two
solutions of given sizes can compare: below a large solution, a relatively small solution is
exponentially small; and two solutions that are both small compared with `‖g n‖` are
proportional.

## Main results

* `TauCeti.isBigO_div_pow_of_tendsto_div`: if `‖g n‖ ≤ γ` for large `n` and `w` is a solution
  with `rⁿ = O(w n)` where `γ < r²`, then every solution `v` with `v / w → 0` satisfies
  `v / w = O((γ / r²)ⁿ)`.
* `TauCeti.casoratian_eq_zero_of_isLittleO_pow`: if `‖g n‖ ≥ γ > 0` for `n ≥ n₁` and the
  Casoratian of two solutions is `o(γⁿ)`, then it vanishes for `n ≥ n₁`.
* `TauCeti.exists_eventuallyEq_const_mul_of_isBigO_pow`: if `‖g n‖ ≥ γ` for large `n`, a solution
  that is `O(rⁿ)` with `r ^ 2 < γ` is, for large `n`, a constant multiple of any eventually nonzero
  solution of the same size.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TauCeti

/-! ### Solutions that are small relative to a large solution -/

/-- **Small solutions are exponentially small.** Let `‖g n‖ ≤ γ` for large `n`, and let `w` and
`v` be solutions of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` with
`rⁿ = O(w n)` and `γ < r ^ 2`. If `v n / w n → 0`, then `v n / w n = O((γ / r²)ⁿ)`.

The Casoratian `w n * v (n + 1) - w (n + 1) * v n` is multiplied by `g n` at each step, so it is
`O(γⁿ)`, and it is `w n * w (n + 1)` times the increment of `v / w`. -/
theorem isBigO_div_pow_of_tendsto_div {𝕜 : Type*} [NormedField 𝕜] {f g w v : ℕ → 𝕜} {γ r : ℝ}
    (hγr : γ < r ^ 2) (hgγ : ∀ᶠ n in atTop, ‖g n‖ ≤ γ)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hv : ∀ᶠ n in atTop, v (n + 2) + f n * v (n + 1) + g n * v n = 0)
    (hrw : (fun n ↦ r ^ n) =O[atTop] w) (hvw : Tendsto (fun n ↦ v n / w n) atTop (𝓝 0)) :
    (fun n ↦ v n / w n) =O[atTop] fun n ↦ (γ / r ^ 2) ^ n := by
  set θ := γ / r ^ 2
  set x : ℕ → 𝕜 := fun n ↦ v n / w n with hx_def
  obtain ⟨c, hc0, hc⟩ := hrw.exists_pos
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hw.and (hv.and (hgγ.and hc.bound)))
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hn₁ n₁ le_rfl).2.2.1
  have hr2 : 0 < r ^ 2 := hγ0.trans_lt hγr
  have hr : 0 < |r| := abs_pos.2 fun h ↦ by simp [h] at hr2
  have hθ0 : 0 ≤ θ := div_nonneg hγ0 hr2.le
  have hθ1 : θ < 1 := (div_lt_one hr2).2 hγr
  -- `|r|ⁿ ≤ c ‖w n‖`, so `w n ≠ 0`
  have hwlow (n : ℕ) (hn : n₁ ≤ n) : |r| ^ n ≤ c * ‖w n‖ := by
    simpa [Real.norm_eq_abs, abs_pow] using (hn₁ n hn).2.2.2
  have hw0 (n : ℕ) (hn : n₁ ≤ n) : w n ≠ 0 :=
    norm_pos_iff.1 (pos_of_mul_pos_right ((pow_pos hr n).trans_le (hwlow n hn)) hc0.le)
  -- the Casoratian is `O(γⁿ)`
  set C : ℕ → 𝕜 := fun n ↦ w n * v (n + 1) - w (n + 1) * v n with hC_def
  have hCle (k : ℕ) : ‖C (n₁ + k)‖ ≤ γ ^ k * ‖C n₁‖ :=
    norm_casoratian_add_le_of_difference_eq_zero (fun n hn ↦ (hn₁ n hn).1)
      (fun n hn ↦ (hn₁ n hn).2.1) (fun n hn ↦ (hn₁ n hn).2.2.1) k
  -- the increments of `x` are geometrically small
  set A := c ^ 2 * ‖C n₁‖ / |r| ^ (2 * n₁ + 1)
  have hΔ (k : ℕ) : ‖x (n₁ + k + 1) - x (n₁ + k)‖ ≤ A * θ ^ k := by
    have hpos₀ : 0 < ‖w (n₁ + k)‖ := norm_pos_iff.2 (hw0 _ (by omega))
    have hpos₁ : 0 < ‖w (n₁ + k + 1)‖ := norm_pos_iff.2 (hw0 _ (by omega))
    have hstep : x (n₁ + k + 1) - x (n₁ + k) = C (n₁ + k) / (w (n₁ + k) * w (n₁ + k + 1)) := by
      simp only [hx_def, hC_def]
      field_simp [norm_pos_iff.1 hpos₀, norm_pos_iff.1 hpos₁]
    rw [hstep, norm_div, norm_mul, div_le_iff₀ (mul_pos hpos₀ hpos₁)]
    calc ‖C (n₁ + k)‖ ≤ γ ^ k * ‖C n₁‖ := hCle k
      _ = A * θ ^ k * (|r| ^ (n₁ + k) * |r| ^ (n₁ + k + 1)) / c ^ 2 := by
        simp only [A, θ, ← sq_abs r, div_pow, ← pow_mul]
        field_simp
        ring
      _ ≤ A * θ ^ k * (c * ‖w (n₁ + k)‖ * (c * ‖w (n₁ + k + 1)‖)) / c ^ 2 := by
        gcongr <;> exact hwlow _ (by omega)
      _ = A * θ ^ k * (‖w (n₁ + k)‖ * ‖w (n₁ + k + 1)‖) := by
        field_simp
  -- since `x → 0`, `x` is bounded by the tail of the geometric series
  have hxle (k : ℕ) : ‖x (k + n₁)‖ ≤ A * θ ^ k / (1 - θ) := by
    simpa using dist_le_of_le_geometric_of_tendsto θ A hθ1 (f := fun k ↦ x (k + n₁))
      (fun k ↦ by
        rw [dist_comm, dist_eq_norm, add_right_comm k 1 n₁, add_comm k n₁]
        exact hΔ k)
      (hvw.comp (tendsto_add_atTop_nat n₁)) k
  refine IsBigO.of_bound (A / (1 - θ) * (θ ^ n₁)⁻¹) ?_
  filter_upwards [eventually_gt_atTop n₁] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  rw [Real.norm_of_nonneg (pow_nonneg hθ0 _), add_comm n₁ k]
  refine (hxle k).trans_eq ?_
  rw [mul_assoc, mul_comm (θ ^ n₁)⁻¹, ← pow_sub_of_lt θ (by omega), Nat.add_sub_cancel]
  ring

/-! ### Small solutions are proportional -/

/-- **A small Casoratian vanishes.** Let `w` and `v` be solutions of
`y (n + 2) + f n * y (n + 1) + g n * y n = 0` for `n ≥ n₁`, where `‖g n‖ ≥ γ > 0`. If the Casoratian
`w n * v (n + 1) - w (n + 1) * v n` is `o(γ ^ n)`, then it is zero for all `n ≥ n₁`: it is
multiplied by `g n` at each step, so otherwise it would be at least of the order `γ ^ n`. -/
theorem casoratian_eq_zero_of_isLittleO_pow {𝕜 : Type*} [NormedField 𝕜] {f g w v : ℕ → 𝕜} {γ : ℝ}
    {n₁ : ℕ} (hγ0 : 0 < γ) (hgγ : ∀ n, n₁ ≤ n → γ ≤ ‖g n‖)
    (hw : ∀ n, n₁ ≤ n → w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hv : ∀ n, n₁ ≤ n → v (n + 2) + f n * v (n + 1) + g n * v n = 0)
    (ho : (fun n ↦ w n * v (n + 1) - w (n + 1) * v n) =o[atTop] fun n ↦ γ ^ n) {n : ℕ}
    (hn : n₁ ≤ n) : w n * v (n + 1) - w (n + 1) * v n = 0 := by
  set C : ℕ → 𝕜 := fun n ↦ w n * v (n + 1) - w (n + 1) * v n
  have hCgrowth (k : ℕ) : γ ^ k * ‖C n‖ ≤ ‖C (n + k)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hCrec : C (n + k + 1) = g (n + k) * C (n + k) :=
        casoratian_add_one_of_difference_eq_zero (hw _ (by omega)) (hv _ (by omega))
      rw [← add_assoc, hCrec, norm_mul, pow_succ, mul_right_comm, mul_comm ‖g _‖]
      exact mul_le_mul ih (hgγ (n + k) (by omega)) hγ0.le (norm_nonneg _)
  by_contra hne
  have hpos : 0 < ‖C n‖ := norm_pos_iff.2 hne
  -- otherwise `γ ^ m = O(C m)`, against `C = o(γ ^ m)`
  have hO : (fun m ↦ γ ^ m) =O[atTop] C := by
    refine IsBigO.of_bound (γ ^ n / ‖C n‖) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Real.norm_of_nonneg (by positivity), pow_add, div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left (hCgrowth k) (by positivity)).trans_eq' (by ring)
  exact isLittleO_irrefl (.of_forall fun m ↦ (pow_pos hγ0 m).ne') (hO.trans_isLittleO ho)

/-- **Small solutions are proportional.** Let `‖g n‖ ≥ γ` for large `n` and let `w₁` and `w` be
solutions of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n`, both `O(r ^ n)` with
`r ^ 2 < γ`. If `w₁` is eventually nonzero, then `w` is eventually a constant multiple of `w₁`.

The Casoratian `w₁ n * w (n + 1) - w₁ (n + 1) * w n` is multiplied by `g n` at each step, so it
is either eventually zero or at least of the order `γ ^ n`; the bound `O((r ^ 2) ^ n)` excludes
the second case. -/
theorem exists_eventuallyEq_const_mul_of_isBigO_pow {𝕜 : Type*} [NormedField 𝕜]
    {f g w₁ w : ℕ → 𝕜} {r γ : ℝ}
    (hrγ : r ^ 2 < γ) (hgγ : ∀ᶠ n in atTop, γ ≤ ‖g n‖)
    (hw₁ : ∀ᶠ n in atTop, w₁ (n + 2) + f n * w₁ (n + 1) + g n * w₁ n = 0)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw₁0 : ∀ᶠ n in atTop, w₁ n ≠ 0) (hw₁r : w₁ =O[atTop] fun n ↦ r ^ n)
    (hwr : w =O[atTop] fun n ↦ r ^ n) :
    ∃ c : 𝕜, w =ᶠ[atTop] fun n ↦ c * w₁ n := by
  set C : ℕ → 𝕜 := fun n ↦ w₁ n * w (n + 1) - w₁ (n + 1) * w n
  have hγ0 : 0 < γ := (sq_nonneg r).trans_lt hrγ
  -- the Casoratian is `o(γ ^ n)`
  have hshift {v : ℕ → 𝕜} (hv : v =O[atTop] fun n ↦ r ^ n) :
      (fun n ↦ v (n + 1)) =O[atTop] fun n ↦ r ^ n :=
    (hv.comp_tendsto (tendsto_add_atTop_nat 1)).trans
      ((isBigO_const_mul_self r _ _).congr_left fun n ↦ by simp [pow_succ, mul_comm])
  have hCo : C =o[atTop] fun n ↦ γ ^ n := by
    have hCO : C =O[atTop] fun n ↦ (r ^ 2) ^ n :=
      ((hw₁r.mul (hshift hwr)).sub ((hshift hw₁r).mul hwr)).congr_right fun n ↦ by ring
    exact hCO.trans_isLittleO (isLittleO_pow_pow_of_lt_left (sq_nonneg r) hrγ)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hw₁.and (hw.and hgγ))
  exact exists_eventuallyEq_const_mul_of_casoratian hw₁0 <| eventually_atTop.2 ⟨n₁, fun n hn ↦
    casoratian_eq_zero_of_isLittleO_pow hγ0 (fun n hn ↦ (hn₁ n hn).2.2) (fun n hn ↦ (hn₁ n hn).1)
      (fun n hn ↦ (hn₁ n hn).2.1) hCo hn⟩

end TauCeti
