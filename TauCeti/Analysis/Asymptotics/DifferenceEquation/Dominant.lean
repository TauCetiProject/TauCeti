/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.DifferenceEquation.FormalSolution
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Comparison
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Perturbation
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Dominant solutions of second-order linear difference equations

Consider the difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

whose coefficients have Poincaré expansions `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ` as `n → ∞`.
Let `ρ` be a root of the characteristic equation `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5) of strictly
larger modulus than the other root `g₀ / ρ`, that is `‖g₀‖ < ‖ρ‖ ^ 2`, and let `α` and the
coefficients `aₛ = TauCeti.differenceCoeff fs gs ρ α` be given by DLMF 2.9.6 and 2.9.7. This file
proves that the equation has a solution with the asymptotic expansion

  `w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`

of DLMF 2.9.8. When moreover `g₀ ≠ 0`, the other root `g₀ / ρ` is nonzero, and together with
the recessive solution of `TauCeti.exists_eventually_difference_solution_of_norm_sq_lt` for that
root this gives both solutions of DLMF 2.9.8 when the characteristic roots have distinct moduli.
In that case, unlike the recessive solution, the solution here is not unique even up to eventual
equality: adding a multiple of the recessive solution does not change its expansion. (When
`g₀ = 0` the other root is `0`, the recessive theorem does not apply, and no such claim is made.)

## Main results

* `TauCeti.isBigO_sub_of_isEquivalent_of_norm_sq_gt`: two solutions for large `n` that are both
  asymptotic to `ρⁿ n^α` differ by `O(|ρ|ⁿ n^{Re α - N})` for every `N`.
* `TauCeti.exists_eventually_difference_solution_of_norm_sq_gt`: a solution for large `n` with the
  expansion `ρⁿ n^α ∑ aₛ n⁻ˢ`.
* `TauCeti.exists_difference_solution_of_norm_sq_gt`: if moreover `g` vanishes nowhere, a solution
  for all `n` with that expansion.

## Implementation notes

Let `u` be the truncation of the formal solution after `M` terms, whose residual
`r n = u (n + 2) + f n * u (n + 1) + g n * u n` is `O(|ρ|ⁿ n^{Re α - M - 1})` by
`TauCeti.isBigO_formalDifferenceSolution_residual`. Let `v` be the solution that agrees with `u`
at two consecutive indices `n₀` and `n₀ + 1`, and write `x = v / u`. The differences
`δ n = x (n + 1) - x n` satisfy

  `δ (n + 1) * u (n + 2) = g n * u n * δ n - r n * x (n + 1)`,

and since `‖g n u n‖ ≤ q ‖u (n + 2)‖` with `q < 1` (because `‖g₀‖ < ‖ρ‖²`;
`TauCeti.eventually_norm_mul_norm_le_of_isEquivalent_pow_mul_cpow`) and
`‖r n‖ ≤ B n^{-M-1} ‖u (n + 2)‖`
(`TauCeti.exists_eventually_norm_le_mul_norm_of_isBigO_pow_mul_cpow`), the forcing term
controls `δ` by induction from `n₀`. So `x` tends to a nonzero limit `L` with
`x n - L = O(n^{1 - M})`, and `v / L` is a solution close to `u`
(`TauCeti.exists_difference_solution_near_of_norm_residual_le`). Each order of the expansion needs
its own `M`. The solutions so obtained differ by solutions that are `o(ρⁿ n^α)`, and such a
solution is exponentially smaller than `ρⁿ n^α` by `TauCeti.isBigO_div_pow_of_tendsto_div`: the
Casoratian of two solutions is multiplied by `g n` at each step, so it is `O(γⁿ)`. The orders are
assembled into the expansion by `TauCeti.exists_hasAsymptoticExpansion_of_forall_isBigO_sub`.

## References

* NIST Digital Library of Mathematical Functions, §2.9(i), equations (2.9.1)–(2.9.8),
  <https://dlmf.nist.gov/2.9.i>.
* R. Wong and H. Li, Asymptotic expansions for second-order linear difference equations,
  *J. Comput. Appl. Math.* 41 (1992), 65–94.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TauCeti

/-! ### A solution near an approximate solution -/

/-- **A solution near an approximate solution.** Let `u` vanish nowhere, with
`‖g k‖ ‖u k‖ ≤ q ‖u (k + 2)‖`, and let the residual of `u` be at most `B φ k ‖u (k + 2)‖`, where
`φ ≥ 0` is summable with `θ φ k ≤ φ (k + 1)` and `q < θ`. If `2B / (θ - q) ∑ φ ≤ 1/2`, the
difference equation has a solution `w` with `‖w k - u k‖ ≤ 4B / (θ - q) ‖u k‖ ∑_{j ≥ k} φ j`.

This is `TauCeti.exists_difference_solution_near_of_norm_residual_le` with the increment bound
`D = 2B / (θ - q)` and the norm bound `M = 2`. -/
private theorem exists_solution_of_forward_bounds {f g u : ℕ → ℂ} {φ : ℕ → ℝ} {q θ B : ℝ}
    (hu : ∀ k, u k ≠ 0) (hgu : ∀ k, ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖)
    (hr : ∀ k, ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ B * φ k * ‖u (k + 2)‖)
    (hφ0 : ∀ k, 0 ≤ φ k) (hφθ : ∀ k, θ * φ k ≤ φ (k + 1)) (hφ : Summable φ)
    (hqθ : q < θ) (hB : 0 ≤ B) (hsmall : 2 * B / (θ - q) * ∑' k, φ k ≤ 1 / 2) :
    ∃ w : ℕ → ℂ, (∀ k, w (k + 2) + f k * w (k + 1) + g k * w k = 0) ∧
      ∀ k, ‖w k - u k‖ ≤ 4 * B / (θ - q) * ‖u k‖ * ∑' j, φ (j + k) := by
  set D := 2 * B / (θ - q)
  have hθq : 0 < θ - q := sub_pos.2 hqθ
  have hD : 0 ≤ D := div_nonneg (by positivity) hθq.le
  have hDθ : q * D + B * 2 = D * θ := by
    simp only [D]
    field_simp [hθq.ne']
    ring
  obtain ⟨w, hw, hwu⟩ := exists_difference_solution_near_of_norm_residual_le (M := 2) hu hgu hr
    hφ0 hφ hB hD (by linarith) (by linarith) fun j ↦ by rw [hDθ, mul_assoc]; gcongr; exact hφθ j
  refine ⟨w, hw, fun k ↦ (hwu k).trans ?_⟩
  -- `D / (1 - D ∑ φ) ≤ 2 D`
  have hc : D / (1 - D * ∑' j, φ j) ≤ 4 * B / (θ - q) := by
    rw [div_le_iff₀ (by linarith)]
    calc D = 4 * B / (θ - q) * (1 / 2) := by simp only [D]; ring
      _ ≤ 4 * B / (θ - q) * (1 - D * ∑' j, φ j) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by positivity) hθq.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    (tsum_nonneg fun j ↦ hφ0 _)

/-- Undoing a shift: the hypotheses of `exists_solution_of_forward_bounds`, for the weight
`φ k = k^{-(N + 2)}`, holding for large `k` give a solution for large `n` with
`w n - u n = O(‖u n‖ n^{-N})`. -/
private theorem exists_eventually_solution_near {f g u : ℕ → ℂ} {q θ B : ℝ} {N : ℕ}
    (hqθ : q < θ) (hB : 0 ≤ B)
    (h : ∀ᶠ k : ℕ in atTop, u k ≠ 0 ∧ ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖ ∧
      ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ B * ((k : ℝ) ^ (N + 2))⁻¹ * ‖u (k + 2)‖ ∧
      θ * ((k : ℝ) ^ (N + 2))⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ (N + 2))⁻¹) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      (fun n ↦ w n - u n) =O[atTop] fun n ↦ ‖u n‖ * ((n : ℝ) ^ N)⁻¹ := by
  set φ : ℕ → ℝ := fun k ↦ ((k : ℝ) ^ (N + 2))⁻¹
  have hφs : Summable φ := Real.summable_nat_pow_inv.2 (by omega)
  -- the tails of `φ` are eventually small, and are `O(k^{-N})`
  have hsmall : ∀ᶠ n₀ in atTop, 2 * B / (θ - q) * ∑' j, φ (j + n₀) ≤ 1 / 2 := by
    have h₀ := (tendsto_sum_nat_add φ).const_mul (2 * B / (θ - q))
    rw [mul_zero] at h₀
    exact h₀.eventually (eventually_le_nhds (by norm_num))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  obtain ⟨n₀, hn₀, hsm⟩ := ((eventually_ge_atTop n₁).and hsmall).exists
  have hkj (j : ℕ) := hn₁ (j + n₀) (by omega)
  -- the shifted problem satisfies the hypotheses for every index
  obtain ⟨v, hv, hvu⟩ := exists_solution_of_forward_bounds (f := fun j ↦ f (j + n₀))
    (g := fun j ↦ g (j + n₀)) (u := fun j ↦ u (j + n₀)) (φ := fun j ↦ φ (j + n₀))
    (fun j ↦ (hkj j).1.1)
    (fun j ↦ by simpa only [add_right_comm j n₀] using (hkj j).1.2.1)
    (fun j ↦ by simpa only [add_right_comm j n₀] using (hkj j).1.2.2.1)
    (fun j ↦ by positivity)
    (fun j ↦ by simpa only [add_right_comm j n₀] using (hkj j).1.2.2.2)
    ((summable_nat_add_iff n₀).2 hφs) hqθ hB hsm
  refine ⟨fun k ↦ v (k - n₀), eventually_atTop.2 ⟨n₀, fun k hk ↦ ?_⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [add_right_comm j n₀, Nat.add_sub_cancel] using hv j
  · refine IsBigO.of_bound (4 * B / (θ - q) * ∑' i : ℕ, (((i : ℝ) + 1) ^ 2)⁻¹) ?_
    filter_upwards [eventually_ge_atTop n₀] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hj := hvu j
    simp only [add_assoc] at hj
    simp only [Nat.add_sub_cancel, norm_mul, norm_norm, norm_inv, norm_pow, Real.norm_natCast]
    have hT := tsum_inv_natCast_add_pow_le N (k := j + n₀) (by have := (hkj j).2; omega)
    have hB' : 0 ≤ 4 * B / (θ - q) * ‖u (j + n₀)‖ := by positivity
    calc ‖v j - u (j + n₀)‖ ≤ 4 * B / (θ - q) * ‖u (j + n₀)‖ * ∑' i, φ (i + (j + n₀)) := hj
      _ ≤ 4 * B / (θ - q) * ‖u (j + n₀)‖ *
          ((∑' i : ℕ, (((i : ℝ) + 1) ^ 2)⁻¹) * (((j + n₀ : ℕ) : ℝ) ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_left hT hB'
      _ = 4 * B / (θ - q) * (∑' i : ℕ, (((i : ℝ) + 1) ^ 2)⁻¹) *
          (‖u (j + n₀)‖ * (((j + n₀ : ℕ) : ℝ) ^ N)⁻¹) := by ring

/-! ### Comparisons with a solution equivalent to `ρⁿ n^α` -/

/-- If `u n ∼ ρⁿ n^α` and `g n → g₀` with `‖g₀‖ < q ‖ρ‖²`, then
`‖g k‖ ‖u k‖ ≤ q ‖u (k + 2)‖` for large `k`. The strict inequality forces `ρ ≠ 0`. -/
theorem eventually_norm_mul_norm_le_of_isEquivalent_pow_mul_cpow {E : Type*}
    [SeminormedAddCommGroup E] {g : ℕ → E} {u : ℕ → ℂ} {g₀ : E} {ρ α : ℂ} {q : ℝ}
    (hu : u ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) (hg : Tendsto g atTop (𝓝 g₀))
    (hq : ‖g₀‖ < q * ‖ρ‖ ^ 2) : ∀ᶠ k in atTop, ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖ := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    simp [(norm_nonneg g₀).not_gt] at hq
  have hlim : ‖g₀‖ * 1 * (‖ρ‖ ^ 2)⁻¹ < q := by
    rwa [mul_one, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos (norm_pos_iff.2 hρ) 2)]
  have h := (hg.norm.mul (tendsto_norm_div_of_isEquivalent_pow_mul_cpow hρ hu)).mul
    (tendsto_div_norm_add_of_isEquivalent_pow_mul_cpow hρ hu 2)
  filter_upwards [h.eventually (eventually_lt_nhds hlim), eventually_ge_atTop 1,
    (tendsto_add_atTop_nat 2).eventually
      (hu.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α hρ))]
    with k hk hk1 hu₂
  have hP : 0 < ‖ρ‖ ^ k * (k : ℝ) ^ α.re :=
    mul_pos (pow_pos (norm_pos_iff.2 hρ) k) (Real.rpow_pos_of_pos (by exact_mod_cast hk1) _)
  have hlt : ‖g k‖ * ‖u k‖ / ‖u (k + 2)‖ < q := by
    refine lt_of_eq_of_lt ?_ hk
    field_simp [hP.ne', norm_ne_zero_iff.2 hu₂]
  exact ((div_lt_iff₀ (norm_pos_iff.2 hu₂)).1 hlt).le

/-- If `ρⁿ n^α = O(u n)` and `r k = O(‖ρ‖ᵏ k^{Re α} φ k)` with `φ k ≥ 0` for large `k`, then
`‖r k‖ ≤ B φ k ‖u (k + 2)‖` for some `B ≥ 0` and all large `k`. For `ρ = 0` the bound on `r` makes
it vanish for large `k`. -/
theorem exists_eventually_norm_le_mul_norm_of_isBigO_pow_mul_cpow {E : Type*} [Norm E]
    {u : ℕ → ℂ} {r : ℕ → E} {φ : ℕ → ℝ} {ρ α : ℂ}
    (hu : (fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) =O[atTop] u) (hφ : ∀ᶠ k in atTop, 0 ≤ φ k)
    (hr : r =O[atTop] fun k : ℕ ↦ ‖ρ‖ ^ k * (k : ℝ) ^ α.re * φ k) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ k in atTop, ‖r k‖ ≤ B * φ k * ‖u (k + 2)‖ := by
  obtain ⟨C, hC0, hC⟩ := hr.exists_nonneg
  rcases eq_or_ne ρ 0 with rfl | hρ
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [hC.bound, eventually_ne_atTop 0] with k hk hk0
    simpa [hk0] using hk
  obtain ⟨D, hD0, hD⟩ := hu.exists_nonneg
  refine ⟨C * (((‖ρ‖ ^ 2)⁻¹ + 1) * D), by positivity, ?_⟩
  -- `‖ρ‖ᵏ k^{Re α}` is comparable with the norm of `ρⁿ n^α` at `n = k + 2`.
  have hs := tendsto_div_norm_add_of_isEquivalent_pow_mul_cpow hρ
    (IsEquivalent.refl (u := fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α)) 2
  filter_upwards [hC.bound, hφ, hs.eventually (eventually_le_nhds (lt_add_one _)),
    (tendsto_add_atTop_nat 2).eventually hD.bound,
    (tendsto_add_atTop_nat 2).eventually (eventually_pow_mul_cpow_ne_zero α hρ)]
    with k hk hφk hsk hDk hP
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hφk)] at hk
  have hle : ‖ρ‖ ^ k * (k : ℝ) ^ α.re ≤ ((‖ρ‖ ^ 2)⁻¹ + 1) * (D * ‖u (k + 2)‖) :=
    ((div_le_iff₀ (norm_pos_iff.2 hP)).1 hsk).trans
      (mul_le_mul_of_nonneg_left hDk (by positivity))
  calc ‖r k‖ ≤ C * (‖ρ‖ ^ k * (k : ℝ) ^ α.re * φ k) := hk
    _ ≤ C * (((‖ρ‖ ^ 2)⁻¹ + 1) * (D * ‖u (k + 2)‖) * φ k) := by gcongr
    _ = C * (((‖ρ‖ ^ 2)⁻¹ + 1) * D) * φ k * ‖u (k + 2)‖ := by ring

/-! ### Solutions to a given order -/

/-- **Bounds for the root of larger modulus.** Let `u n ∼ ρⁿ n^α`, let `g n → g₀` with
`‖g₀‖ < ‖ρ‖²`, and let the residual of `u` be `O(|ρ|ⁿ n^{Re α - N - 2})`. Then for some `q < θ`
and `B ≥ 0` the hypotheses of `exists_eventually_solution_near` hold for large `k`. -/
private lemma exists_eventually_forward_bounds {f g u : ℕ → ℂ} {ρ α g₀ : ℂ} {N : ℕ}
    (hu : u ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) (hg : Tendsto g atTop (𝓝 g₀))
    (hgt : ‖g₀‖ < ‖ρ‖ ^ 2)
    (hr : (fun k ↦ u (k + 2) + f k * u (k + 1) + g k * u k) =O[atTop]
      fun k : ℕ ↦ ‖ρ‖ ^ k * (k : ℝ) ^ (α.re - (N + 2))) :
    ∃ q θ B : ℝ, q < θ ∧ 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, u k ≠ 0 ∧
      ‖g k‖ * ‖u k‖ ≤ q * ‖u (k + 2)‖ ∧
      ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ B * ((k : ℝ) ^ (N + 2))⁻¹ * ‖u (k + 2)‖ ∧
      θ * ((k : ℝ) ^ (N + 2))⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ (N + 2))⁻¹ := by
  have hR2 : 0 < ‖ρ‖ ^ 2 := (norm_nonneg _).trans_lt hgt
  have hρ : ρ ≠ 0 := fun h ↦ by simp [h] at hR2
  set q := (2 * ‖g₀‖ + ‖ρ‖ ^ 2) / (3 * ‖ρ‖ ^ 2)
  set θ := (‖g₀‖ + 2 * ‖ρ‖ ^ 2) / (3 * ‖ρ‖ ^ 2)
  have hq : ‖g₀‖ < q * ‖ρ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  -- the residual is `O(|ρ|ᵏ k^{Re α} k^{-(N + 2)})`
  have hr' : (fun k ↦ u (k + 2) + f k * u (k + 1) + g k * u k) =O[atTop]
      fun k : ℕ ↦ ‖ρ‖ ^ k * (k : ℝ) ^ α.re * ((k : ℝ) ^ (N + 2))⁻¹ := by
    refine hr.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_sub (by exact_mod_cast hk), div_eq_mul_inv, mul_assoc]
    norm_cast
  obtain ⟨B, hB, hrB⟩ := exists_eventually_norm_le_mul_norm_of_isBigO_pow_mul_cpow
    hu.symm.isBigO (.of_forall fun k ↦ by positivity) hr'
  have hθ : θ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨q, θ, B, div_lt_div_of_pos_right (by linarith) (by positivity), hB, ?_⟩
  filter_upwards [hu.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α hρ),
    eventually_norm_mul_norm_le_of_isEquivalent_pow_mul_cpow hu hg hq, hrB,
    eventually_mul_inv_pow_le_inv_add_one_pow hθ (N + 2)] with k h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- **A solution to a given order.** For every `N`, there is a solution for large `n` whose
difference from each truncation `ρⁿ n^α ∑_{s < N'} aₛ n⁻ˢ` with `N' ≤ N` is
`O(|ρ|ⁿ n^{Re α - N'})`. -/
private theorem exists_eventually_solution_isBigO_of_norm_sq_gt {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1)
    (hgt : ‖gs 0‖ < ‖ρ‖ ^ 2) (N : ℕ) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      ∀ N' ≤ N, (fun n ↦ w n - formalDifferenceSolution (differenceCoeff fs gs ρ α) ρ α N' n)
        =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N') := by
  set a := differenceCoeff fs gs ρ α
  have hρ₀ := mul_ne_zero_of_norm_sq_ne hρ hgt.ne'
  -- the comparison function `u` is the truncation after `N + 1` terms
  obtain ⟨u, hu_def⟩ : ∃ u, u = formalDifferenceSolution a ρ α (N + 1) := ⟨_, rfl⟩
  have hres := isBigO_formalDifferenceSolution_residual (a := a) (N := N + 1) hρ hα
    (fun s _ ↦ mul_differenceCoeff hρ₀ α s) (by simpa [inv_pow] using hf.isBigO (N + 1 + 1))
    (by simpa [inv_pow] using hg.isBigO (N + 1 + 1))
  rw [← hu_def, Nat.cast_add_one, add_assoc (N : ℝ), one_add_one_eq_two] at hres
  have hequiv := isEquivalent_formalDifferenceSolution (differenceCoeff_zero fs gs ρ α) ρ α
    (Nat.le_add_left 1 N)
  rw [← hu_def] at hequiv
  obtain ⟨q, θ, B, hqθ, hB, hbounds⟩ := exists_eventually_forward_bounds hequiv
    (hg.tendsto_coeff_zero_of_pow tendsto_inv_atTop_nhds_zero_nat) hgt hres
  obtain ⟨w, hw, hwu⟩ := exists_eventually_solution_near hqθ hB hbounds
  refine ⟨w, hw, fun N' hN' ↦ ?_⟩
  -- `‖u n‖ n^{-N} = O(|ρ|ⁿ n^{Re α - N'})`
  have hun : (fun n : ℕ ↦ ‖u n‖ * ((n : ℝ) ^ N)⁻¹) =O[atTop]
      fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N') := by
    have h₁ : (fun n ↦ ‖u n‖) =O[atTop] fun n : ℕ ↦ ‖ρ ^ n * (n : ℂ) ^ α‖ :=
      hequiv.isBigO.norm_left.norm_right
    refine (h₁.mul (isBigO_refl (fun n : ℕ ↦ ((n : ℝ) ^ N)⁻¹) atTop)).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hN'N : (N' : ℝ) ≤ N := by exact_mod_cast hN'
    have hpow : (n : ℝ) ^ α.re * ((n : ℝ) ^ N)⁻¹ ≤ (n : ℝ) ^ (α.re - N') := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    rw [norm_pow_mul_cpow ρ α (by omega), one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hut := isBigO_formalDifferenceSolution_sub a ρ α (hN'.trans N.le_succ)
  rw [← hu_def] at hut
  exact ((hwu.trans hun).add hut).congr_left fun n ↦ by ring

/-! ### The dominant solution -/

/-- **Dominant solutions agree to all orders.** Two solutions for large `n` that are both
asymptotic to `ρⁿ n^α`, where `g n → g₀` with `‖g₀‖ < ‖ρ‖²`, differ by `O(|ρ|ⁿ n^{Re α - N})`
for every `N`: their difference is `o(ρⁿ n^α)`, hence exponentially small by
`TauCeti.isBigO_div_pow_of_tendsto_div`. -/
theorem isBigO_sub_of_isEquivalent_of_norm_sq_gt {f g w w' : ℕ → ℂ} {ρ α g₀ : ℂ}
    (hg : Tendsto g atTop (𝓝 g₀)) (hgt : ‖g₀‖ < ‖ρ‖ ^ 2)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw' : ∀ᶠ n in atTop, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0)
    (hwe : w ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α)
    (hw'e : w' ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) (N : ℕ) :
    (fun n ↦ w' n - w n) =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N) := by
  have hR : 0 < ‖ρ‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
    rw [← h] at hgt
    exact (norm_nonneg _).not_gt (by simpa using hgt)
  -- choose `γ` and `r` with `‖g₀‖ < γ < r² < ‖ρ‖²`
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_between hgt
  obtain ⟨r, hr₁, hr₂⟩ := exists_between ((Real.sqrt_lt' hR).2 hγ₂)
  have hr : 0 < r := (Real.sqrt_nonneg _).trans_lt hr₁
  have hγr : γ < r ^ 2 := (Real.sqrt_lt' hr).1 hr₁
  -- `rⁿ = O(w n)`, and `w' - w` is a solution which is `o(w)`
  have hrw : (fun n ↦ r ^ n) =O[atTop] w :=
    (isLittleO_pow_pow_mul_cpow_of_norm_lt α (by rwa [Real.norm_of_nonneg hr.le])).isBigO.trans
      hwe.symm.isBigO
  have hv : ∀ᶠ n in atTop, (w' (n + 2) - w (n + 2)) + f n * (w' (n + 1) - w (n + 1)) +
      g n * (w' n - w n) = 0 := by
    filter_upwards [hw, hw'] with n h h'
    linear_combination h' - h
  have hvw : (fun n ↦ w' n - w n) =o[atTop] w :=
    ((hw'e.isLittleO.sub hwe.isLittleO).congr_left fun n ↦ by simp).trans_isBigO
      hwe.symm.isBigO
  exact isBigO_norm_pow_mul_rpow_of_isBigO_div_pow (norm_pos_iff.1 hR)
    (div_nonneg ((norm_nonneg _).trans hγ₁.le) (by positivity))
    ((div_lt_one (by positivity)).2 hγr) hwe (isBigO_div_pow_of_tendsto_div hγr
      (hg.norm.eventually (eventually_le_nhds hγ₁)) hw hv hrw hvw.tendsto_div_nhds_zero) N

/-- **The dominant solution of a difference equation, for large `n`** (DLMF 2.9.8). Let
`f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ`, let `ρ` be a root of `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5)
with `‖g₀‖ < ‖ρ‖ ^ 2`, that is, of strictly larger modulus than the other root, and let `α`
satisfy DLMF 2.9.6. Then there is a solution of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for
large `n` with the expansion `w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`, the coefficients `aₛ` being those of
DLMF 2.9.7 (`TauCeti.differenceCoeff`). -/
theorem exists_eventually_difference_solution_of_norm_sq_gt {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1)
    (hgt : ‖gs 0‖ < ‖ρ‖ ^ 2) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ s)
        (differenceCoeff fs gs ρ α) w := by
  have hg₀ := hg.tendsto_coeff_zero_of_pow tendsto_inv_atTop_nhds_zero_nat
  exact exists_hasAsymptoticExpansion_of_forall_isBigO_sub (differenceCoeff_zero fs gs ρ α)
    (exists_eventually_solution_isBigO_of_norm_sq_gt hf hg hρ hα hgt)
    fun w w' hw hw' hwe hw'e ↦ isBigO_sub_of_isEquivalent_of_norm_sq_gt hg₀ hgt hw hw' hwe hw'e

/-- **The dominant solution of a difference equation** (DLMF 2.9.8). Under the hypotheses of
`TauCeti.exists_eventually_difference_solution_of_norm_sq_gt`, if moreover `g` vanishes nowhere,
there is a solution of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for all `n` with the
expansion `w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`. -/
theorem exists_difference_solution_of_norm_sq_gt {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hg0 : ∀ n, g n ≠ 0) (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0)
    (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1) (hgt : ‖gs 0‖ < ‖ρ‖ ^ 2) :
    ∃ w : ℕ → ℂ, (∀ n, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ s)
        (differenceCoeff fs gs ρ α) w := by
  obtain ⟨w, hw, hexp⟩ := exists_eventually_difference_solution_of_norm_sq_gt hf hg hρ hα hgt
  obtain ⟨w', hw', hw'w⟩ := exists_difference_solution_eventuallyEq hg0 hw
  exact ⟨w', hw', hexp.congr' hw'w.symm⟩

end TauCeti
