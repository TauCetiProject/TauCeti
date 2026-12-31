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
import Mathlib.Tactic.LinearCombination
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
proportional. Two solutions whose Casoratian does not vanish span all solutions, and a solution
that is smaller than one other solution is smaller than every solution not proportional to it.

## Main results

* `TauCeti.isBigO_div_pow_of_tendsto_div`: if `‖g n‖ ≤ γ` for large `n` and `w` is a solution
  with `rⁿ = O(w n)` where `γ < r²`, then every solution `v` with `v / w → 0` satisfies
  `v / w = O((γ / r²)ⁿ)`.
* `TauCeti.exists_eventuallyEq_const_mul_of_isBigO_pow`: if `‖g n‖ ≥ γ` for large `n`, a solution
  that is `O(rⁿ)` with `r ^ 2 < γ` is, for large `n`, a constant multiple of any eventually nonzero
  solution of the same size.
* `TauCeti.exists_eventuallyEq_mul_add_mul_of_casoratian_ne_zero`: every solution is, for large
  `n`, a linear combination of two solutions whose Casoratian does not vanish.
* `TauCeti.isLittleO_of_not_eventuallyEq_const_mul`: if `w₁ = o(w₂)` for two solutions, then
  `w₁ = o(w)` for every solution `w` that is not eventually a constant multiple of `w₁`.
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
  -- beyond `n₁` the Casoratian is multiplied by `g n` with `‖g n‖ ≥ γ`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hw₁.and (hw.and hgγ))
  have hCrec (n : ℕ) (hn : n₁ ≤ n) : C (n + 1) = g n * C n :=
    casoratian_add_one_of_difference_eq_zero (hn₁ n hn).1 (hn₁ n hn).2.1
  have hCgrowth (n : ℕ) (hn : n₁ ≤ n) (k : ℕ) : γ ^ k * ‖C n‖ ≤ ‖C (n + k)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hCrec _ (by omega), norm_mul, pow_succ, mul_right_comm, mul_comm ‖g _‖]
      exact mul_le_mul ih (hn₁ (n + k) (by omega)).2.2 hγ0.le (norm_nonneg _)
  have hCzero (n : ℕ) (hn : n₁ ≤ n) : C n = 0 := by
    by_contra hne
    have hpos : 0 < ‖C n‖ := norm_pos_iff.2 hne
    -- otherwise `γ ^ m = O(C m)`, against `C = o(γ ^ m)`
    have hO : (fun m ↦ γ ^ m) =O[atTop] C := by
      refine IsBigO.of_bound (γ ^ n / ‖C n‖) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Real.norm_of_nonneg (by positivity), pow_add, div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact (mul_le_mul_of_nonneg_left (hCgrowth n hn k) (by positivity)).trans_eq' (by ring)
    exact isLittleO_irrefl (.of_forall fun m ↦ (pow_pos hγ0 m).ne') (hO.trans_isLittleO hCo)
  exact exists_eventuallyEq_const_mul_of_casoratian hw₁0
    (eventually_atTop.2 ⟨n₁, hCzero⟩)

/-! ### All solutions from two solutions -/

/-- Two solutions of `y (n + 2) + f n * y (n + 1) + g n * y n = 0` for `n ≥ n₀` that agree at `n₀`
and `n₀ + 1` agree for all `n ≥ n₀`. -/
private theorem eq_of_difference_eq_zero {R : Type*} [Ring R] {f g w v : ℕ → R} {n₀ : ℕ}
    (hw : ∀ n, n₀ ≤ n → w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hv : ∀ n, n₀ ≤ n → v (n + 2) + f n * v (n + 1) + g n * v n = 0)
    (h₀ : w n₀ = v n₀) (h₁ : w (n₀ + 1) = v (n₀ + 1)) {n : ℕ} (hn : n₀ ≤ n) : w n = v n := by
  suffices h : w n = v n ∧ w (n + 1) = v (n + 1) from h.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h₀, h₁⟩
  | succ n hn ih =>
    refine ⟨ih.2, ?_⟩
    have h := (hw n hn).trans (hv n hn).symm
    rw [ih.1, ih.2] at h
    exact add_right_cancel (add_right_cancel h)

/-- **Two solutions with nonzero Casoratian span all solutions.** Let `w₁`, `w₂` and `w` be
solutions of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n`. If the Casoratian
`w₁ n * w₂ (n + 1) - w₁ (n + 1) * w₂ n` does not vanish for large `n`, then `w` is eventually a
linear combination of `w₁` and `w₂`. -/
theorem exists_eventuallyEq_mul_add_mul_of_casoratian_ne_zero {K : Type*} [Field K]
    {f g w₁ w₂ w : ℕ → K}
    (hw₁ : ∀ᶠ n in atTop, w₁ (n + 2) + f n * w₁ (n + 1) + g n * w₁ n = 0)
    (hw₂ : ∀ᶠ n in atTop, w₂ (n + 2) + f n * w₂ (n + 1) + g n * w₂ n = 0)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hC : ∃ᶠ n in atTop, w₁ n * w₂ (n + 1) - w₁ (n + 1) * w₂ n ≠ 0) :
    ∃ c₁ c₂ : K, w =ᶠ[atTop] fun n ↦ c₁ * w₁ n + c₂ * w₂ n := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hw₁.and (hw₂.and hw))
  obtain ⟨n₀, hC₀, hn₀⟩ := (hC.and_eventually (eventually_ge_atTop n₁)).exists
  set C := w₁ n₀ * w₂ (n₀ + 1) - w₁ (n₀ + 1) * w₂ n₀ with hC_def
  refine ⟨(w n₀ * w₂ (n₀ + 1) - w (n₀ + 1) * w₂ n₀) / C,
    (w₁ n₀ * w (n₀ + 1) - w₁ (n₀ + 1) * w n₀) / C, eventually_atTop.2 ⟨n₀, fun n hn ↦ ?_⟩⟩
  refine eq_of_difference_eq_zero (fun n hn ↦ (hn₁ n (hn₀.trans hn)).2.2)
    (v := fun n ↦ (w n₀ * w₂ (n₀ + 1) - w (n₀ + 1) * w₂ n₀) / C * w₁ n +
      (w₁ n₀ * w (n₀ + 1) - w₁ (n₀ + 1) * w n₀) / C * w₂ n) (fun n hn ↦ ?_) ?_ ?_ hn
  · linear_combination (w n₀ * w₂ (n₀ + 1) - w (n₀ + 1) * w₂ n₀) / C * (hn₁ n (hn₀.trans hn)).1 +
      (w₁ n₀ * w (n₀ + 1) - w₁ (n₀ + 1) * w n₀) / C * (hn₁ n (hn₀.trans hn)).2.1
  · field_simp
    rw [hC_def]
    ring
  · field_simp
    rw [hC_def]
    ring

/-- **A solution of smaller order is recessive.** Let `w₁`, `w₂` and `w` be solutions of
`w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` with `w₁ = o(w₂)`. If `w` is not
eventually a constant multiple of `w₁`, then `w₁ = o(w)`. -/
theorem isLittleO_of_not_eventuallyEq_const_mul {𝕜 : Type*} [NormedField 𝕜] {f g w₁ w₂ w : ℕ → 𝕜}
    (hw₁ : ∀ᶠ n in atTop, w₁ (n + 2) + f n * w₁ (n + 1) + g n * w₁ n = 0)
    (hw₂ : ∀ᶠ n in atTop, w₂ (n + 2) + f n * w₂ (n + 1) + g n * w₂ n = 0)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) (ho : w₁ =o[atTop] w₂)
    (hne : ¬∃ c : 𝕜, w =ᶠ[atTop] fun n ↦ c * w₁ n) : w₁ =o[atTop] w := by
  by_cases hC : ∃ᶠ n in atTop, w₁ n * w₂ (n + 1) - w₁ (n + 1) * w₂ n ≠ 0
  · -- `w = c₁ w₁ + c₂ w₂` with `c₂ ≠ 0`, so `w₂ = O(w)`
    obtain ⟨c₁, c₂, hc⟩ := exists_eventuallyEq_mul_add_mul_of_casoratian_ne_zero hw₁ hw₂ hw hC
    have hc₂ : c₂ ≠ 0 := by
      rintro rfl
      exact hne ⟨c₁, hc.trans (.of_forall fun n ↦ by simp)⟩
    have ho' : (fun n ↦ c₁ * w₁ n) =o[atTop] fun n ↦ c₂ * w₂ n :=
      (ho.const_mul_left c₁).trans_isBigO (isBigO_self_const_mul hc₂ w₂ atTop)
    exact ho.trans_isBigO ((isBigO_self_const_mul hc₂ w₂ atTop).trans
      (ho'.right_isBigO_add.congr' .rfl hc.symm))
  · -- otherwise `w₁` is a multiple of `w₂`, and it vanishes for large `n`
    suffices h : w₁ =ᶠ[atTop] fun _ ↦ 0 from (isLittleO_zero w atTop).congr' h.symm .rfl
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hw₁.and (hw₂.and (not_frequently.1 hC)))
    have hC₀ : w₁ n₀ * w₂ (n₀ + 1) = w₁ (n₀ + 1) * w₂ n₀ :=
      sub_eq_zero.1 (not_not.1 (hn₀ n₀ le_rfl).2.2)
    by_cases h2 : w₂ n₀ = 0 ∧ w₂ (n₀ + 1) = 0
    · have hz : w₂ =ᶠ[atTop] fun _ ↦ 0 := eventually_atTop.2 ⟨n₀, fun n hn ↦
        eq_of_difference_eq_zero (v := 0) (fun n hn ↦ (hn₀ n hn).2.1) (fun n _ ↦ by simp)
          h2.1 h2.2 hn⟩
      exact isLittleO_zero_right_iff.1 (ho.congr' .rfl hz)
    · obtain ⟨c, h₀, h₁⟩ : ∃ c, w₁ n₀ = c * w₂ n₀ ∧ w₁ (n₀ + 1) = c * w₂ (n₀ + 1) := by
        rcases not_and_or.1 h2 with h | h
        · exact ⟨w₁ n₀ / w₂ n₀, by field_simp, by field_simp; linear_combination -hC₀⟩
        · exact ⟨w₁ (n₀ + 1) / w₂ (n₀ + 1), by field_simp; linear_combination hC₀, by field_simp⟩
      have hc : w₁ =ᶠ[atTop] fun n ↦ c * w₂ n := eventually_atTop.2 ⟨n₀, fun n hn ↦
        eq_of_difference_eq_zero (v := fun n ↦ c * w₂ n) (fun n hn ↦ (hn₀ n hn).1)
          (fun n hn ↦ by linear_combination c * (hn₀ n hn).2.1) h₀ h₁ hn⟩
      rcases eq_or_ne c 0 with rfl | hc0
      · simpa using hc
      have hz : ∀ᶠ n in atTop, w₂ n = 0 := by
        by_contra h
        exact isLittleO_irrefl (not_eventually.1 h)
          ((isLittleO_const_mul_left_iff hc0).1 (ho.congr' hc .rfl))
      filter_upwards [hc, hz] with n h h'
      rw [h, h', mul_zero]

end TauCeti
