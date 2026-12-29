/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Coefficients
import TauCeti.Analysis.SpecialFunctions.Airy.Connection
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Oscillatory expansions of the Airy functions

With `ζ = (2/3) z^{3/2}` (principal branch) and the coefficients `u_k`, `v_k` of DLMF 9.7.2
(`TauCeti.airyU`, `TauCeti.airyV`), write

* `P_N = ∑_{k<N} (-1)^k u_{2k} ζ^{-2k}` and `Q_M = ∑_{k<M} (-1)^k u_{2k+1} ζ^{-2k-1}`,

and `P'_N`, `Q'_M` for the same sums with `v` in place of `u`. For every `δ > 0`, `N` and `M`, as
`z → ∞` in the sector `|arg z| ≤ 2π/3 - δ`, which contains the positive axis, where the functions of
`-z` oscillate,

* `Ai(-z) ≈ (√π z^{1/4})⁻¹ (cos(ζ - π/4) P_N + sin(ζ - π/4) Q_M)` (DLMF 9.7.9),
* `Ai'(-z) ≈ (z^{1/4}/√π) (sin(ζ - π/4) P'_N - cos(ζ - π/4) Q'_M)` (DLMF 9.7.10),
* `Bi(-z) ≈ (√π z^{1/4})⁻¹ (-sin(ζ - π/4) P_N + cos(ζ - π/4) Q_M)` (DLMF 9.7.11),
* `Bi'(-z) ≈ (z^{1/4}/√π) (cos(ζ - π/4) P'_N + sin(ζ - π/4) Q'_M)` (DLMF 9.7.12),

and, with `ε = ±1` and `ϑ = ζ - π/4 - ε (i/2) log 2`,

* `Bi(z e^{επi/3}) ≈ √(2/π) e^{επi/6} z^{-1/4} (cos ϑ P_N + sin ϑ Q_M)` (DLMF 9.7.13),
* `Bi'(z e^{επi/3}) ≈ √(2/π) e^{-επi/6} z^{1/4} (-sin ϑ P'_N + cos ϑ Q'_M)` (DLMF 9.7.14).

The error is `O(|z^{∓1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`, with `z^{-1/4}` for the functions
and `z^{1/4}` for the derivatives. The sectors are empty for `δ > 2π/3`, where the statements are
void.

Each left side is a combination of `Ai` or `Ai'` at the two points `z e^{±πi/3}`
(`TauCeti.airyAi_neg_eq_airyAi_rotations` and its companions). There `ζ` takes the values `±iζ`, and
the expansions of `Ai` and `Ai'` in `|arg z| ≤ π - δ` apply. The terms of even and of odd index of
the expansions at the two points then combine to `P_N` and `Q_M`, and the exponentials `e^{∓iζ}` to
the cosine and the sine of a common phase; this step is done once, for all six formulas.

## Main results

* `TauCeti.isBigO_airyAi_neg_sub_osc`, `TauCeti.isBigO_deriv_airyAi_neg_sub_osc`: the expansions
  of `Ai(-z)` and `Ai'(-z)`.
* `TauCeti.isBigO_airyBi_neg_sub_osc`, `TauCeti.isBigO_deriv_airyBi_neg_sub_osc`: the expansions
  of `Bi(-z)` and `Bi'(-z)`.
* `TauCeti.isBigO_airyBi_mul_exp_sub_osc`, `TauCeti.isBigO_deriv_airyBi_mul_exp_sub_osc`: the
  expansions of `Bi(z e^{±πi/3})` and `Bi'(z e^{±πi/3})`.

## References

* *NIST Digital Library of Mathematical Functions*, 9.7.9–9.7.14, <https://dlmf.nist.gov/9.7.ii>.
-/

public section

open Asymptotics Bornology Complex Filter Finset
open scoped Real

namespace TauCeti

/-- The coordinate `ζ = (2/3) z^{3/2}` of the expansions. -/
local notation "ζ[" z "]" => (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)

/-- The even part `∑_{k < N} (-1)^k c_{2k} ζ^{-2k}` of an expansion. -/
local notation "P[" c ", " N ", " z "]" =>
  ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (c (2 * k) : ℂ) / ζ[z] ^ (2 * k)

/-- The odd part `∑_{k < M} (-1)^k c_{2k+1} ζ^{-2k-1}` of an expansion. -/
local notation "Q[" c ", " M ", " z "]" =>
  ∑ k ∈ Finset.range M, (-1 : ℂ) ^ k * (c (2 * k + 1) : ℂ) / ζ[z] ^ (2 * k + 1)

/-- A power of `t ≥ 0` is bounded by the sum of a lower and a higher power. -/
private theorem pow_le_pow_add_pow {t : ℝ} (ht : 0 ≤ t) {p q n : ℕ} (h₁ : min p q ≤ n)
    (h₂ : n ≤ max p q) : t ^ n ≤ t ^ p + t ^ q := by
  have hp := pow_nonneg ht p
  have hq := pow_nonneg ht q
  rcases le_total t 1 with h | h
  · rcases min_le_iff.1 h₁ with h' | h' <;> linarith [pow_le_pow_of_le_one ht h h']
  · rcases le_max_iff.1 h₂ with h' | h' <;> linarith [pow_le_pow_right₀ h h']

/-- An expansion in the powers of `w⁻¹`, with independent truncations of its even and odd parts. -/
private theorem isBigO_sub_even_add_odd {l : Filter ℂ} {w G : ℂ → ℂ} {a : ℕ → ℂ}
    (hG : HasAsymptoticExpansion l (fun k z ↦ (w z ^ k)⁻¹) a G) (N M : ℕ) :
    (fun z ↦ G z - (∑ k ∈ range N, a (2 * k) / w z ^ (2 * k) +
        ∑ k ∈ range M, a (2 * k + 1) / w z ^ (2 * k + 1))) =O[l]
      fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) := by
  -- the powers between the two that bound the error are bounded by their sum
  have hbd (n : ℕ) (h₁ : min (2 * N) (2 * M + 1) ≤ n) (h₂ : n ≤ max (2 * N) (2 * M + 1)) :
      (fun z ↦ (w z ^ n)⁻¹) =O[l]
        fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) := by
    refine IsBigO.of_bound 1 (.of_forall fun z ↦ ?_)
    have e₁ : ‖w z‖ ^ (-(2 * N : ℤ)) = ‖w z‖⁻¹ ^ (2 * N) := by
      rw [zpow_neg, inv_pow, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have e₂ : ‖w z‖ ^ (-(2 * M + 1 : ℤ)) = ‖w z‖⁻¹ ^ (2 * M + 1) := by
      rw [zpow_neg, inv_pow, ← zpow_natCast, Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [one_mul, e₁, e₂, Real.norm_of_nonneg (by positivity), norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_add_pow (by positivity) h₁ h₂
  have hdisj : Disjoint ((range N).image (2 * ·)) ((range M).image (2 * · + 1)) := by
    simp only [disjoint_left, mem_image, not_exists, not_and, forall_exists_index, and_imp]
    omega
  set s := (range N).image (2 * ·) ∪ (range M).image (2 * · + 1)
  have hs (n : ℕ) : n ∈ s ↔ ∃ k, (n = 2 * k ∧ k < N) ∨ (n = 2 * k + 1 ∧ k < M) := by
    simp only [s, mem_union, mem_image, mem_range]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      exacts [⟨k, .inl ⟨rfl, hk⟩⟩, ⟨k, .inr ⟨rfl, hk⟩⟩]
    · rintro ⟨k, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩
      exacts [.inl ⟨k, hk, rfl⟩, .inr ⟨k, hk, rfl⟩]
  have hsub : range (min (2 * N) (2 * M + 1)) ⊆ s := fun n hn ↦ by
    rw [mem_range, lt_min_iff] at hn
    rcases Nat.even_or_odd' n with ⟨k, h | h⟩
    exacts [(hs n).2 ⟨k, .inl ⟨h, by omega⟩⟩, (hs n).2 ⟨k, .inr ⟨h, by omega⟩⟩]
  have hsum : (fun z ↦ ∑ n ∈ s \ range (min (2 * N) (2 * M + 1)), (w z ^ n)⁻¹ • a n) =O[l]
      fun z ↦ ‖w z‖ ^ (-(2 * N : ℤ)) + ‖w z‖ ^ (-(2 * M + 1 : ℤ)) :=
    IsBigO.fun_sum fun n hn ↦ by
      rw [Finset.mem_sdiff, hs, mem_range, not_lt] at hn
      obtain ⟨⟨k, hk⟩, hn⟩ := hn
      simp only [smul_eq_mul, mul_comm _ (a n)]
      exact (hbd n hn (le_max_iff.2 (by omega))).const_mul_left _
  refine (((hG.isBigO _).trans (hbd _ le_rfl min_le_max)).sub hsum).congr_left fun z ↦ ?_
  rw [sub_sub, add_comm, sum_sdiff hsub, sum_union hdisj, sum_image (by intro; simp),
    sum_image (by intro; simp)]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- Rotation by `φ = ±π/3`, along `z → ∞` in the sector `|arg z| ≤ 2π/3 - δ`: the principal
argument is additive, and the rotated point lies in `|arg z| ≤ π - δ`. -/
private theorem eventually_arg_mul_exp {φ δ : ℝ} (hφ : |φ| = π / 3) (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ},
      arg (z * exp (φ * I)) = arg z + φ ∧ |arg (z * exp (φ * I))| ≤ π - δ := by
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ 2 * π / 3 - δ)
  have h : |arg z + φ| ≤ π - δ := (abs_add_le _ _).trans (by linarith)
  have harg : arg (z * exp (φ * I)) = arg z + φ :=
    (arg_mul_exp_mul_I_eq_add_iff hz0).2
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  exact ⟨harg, harg ▸ h⟩

/-- An expansion `G ∼ ∑ (-1)^k c_k ζ^{-k}` in `|arg z| ≤ π - δ` at the rotated point `z e^{iφ}`,
`φ = ±π/3`, where `ζ` is multiplied by `σ = e^{3iφ/2} = ±i`. -/
private theorem isBigO_rotate_sub {φ δ : ℝ} (hφ : |φ| = π / 3) (hδ : 0 < δ) {σ : ℂ}
    (hσ : σ = exp (φ * I * (3 / 2))) {c : ℕ → ℝ} {G : ℂ → ℂ}
    (hG : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) (fun k ↦ (-1) ^ k * (c k : ℂ)) G)
    (N M : ℕ) :
    (fun z ↦ G (z * exp (φ * I)) - (P[c, N, z] + σ * Q[c, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ)) := by
  have hlim : Tendsto (fun z ↦ z * exp (φ * I)) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) :=
    tendsto_inf.2 ⟨(tendsto_mul_right_cobounded (exp_ne_zero _)).mono_left inf_le_left,
      tendsto_principal.2 ((eventually_arg_mul_exp hφ hδ).mono fun _ h ↦ h.2)⟩
  have hσ2 : σ ^ 2 = -1 := by
    rw [hσ, ← exp_natCast_mul]
    rcases eq_or_eq_neg_of_abs_eq hφ with rfl | rfl
    · rw [← exp_pi_mul_I]
      push_cast
      ring_nf
    · rw [← exp_neg_pi_mul_I]
      push_cast
      ring_nf
  have h := (hG.comp_tendsto hlim).smul_scale (ψ := fun k z ↦ (ζ[z] ^ k)⁻¹)
    (κ := fun k ↦ (σ ^ k)⁻¹) fun k ↦ by
      filter_upwards [eventually_arg_mul_exp hφ hδ] with z hz
      rw [mul_exp_mul_I_cpow_of_arg_eq hz.1, ← hσ, mul_left_comm, mul_pow, mul_inv]
  refine (isBigO_sub_even_add_odd h N M).congr_left fun z ↦ ?_
  have he (k : ℕ) : (σ ^ (2 * k))⁻¹ • ((-1) ^ (2 * k) * (c (2 * k) : ℂ)) =
      (-1) ^ k * (c (2 * k) : ℂ) := by
    rw [pow_mul, hσ2, pow_mul, neg_one_sq, one_pow, one_mul, smul_eq_mul, ← inv_pow, inv_neg_one]
  have ho (k : ℕ) : (σ ^ (2 * k + 1))⁻¹ • ((-1) ^ (2 * k + 1) * (c (2 * k + 1) : ℂ)) =
      σ * ((-1) ^ k * (c (2 * k + 1) : ℂ)) := by
    have hinv : σ⁻¹ = -σ := inv_eq_of_mul_eq_one_right (by linear_combination -hσ2)
    rw [pow_succ, pow_mul, hσ2, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, smul_eq_mul,
      mul_inv, ← inv_pow, inv_neg_one, hinv]
    ring
  simp only [Function.comp_apply, he, ho, mul_div_assoc, mul_sum]

private theorem exp_pi_mul_I_div_two : exp (π * I / 2) = I := by
  rw [mul_div_right_comm, exp_pi_div_two_mul_I]

private theorem exp_neg_pi_mul_I_div_two : exp (-(π * I / 2)) = -I := by
  rw [exp_neg, exp_pi_mul_I_div_two, inv_I]

/-- The rotation `e^{πi/3}` in the form `e^{iφ}` with `φ` real. -/
private theorem exp_pi_mul_I_div_three_eq : exp (π * I / 3) = exp ((π / 3 : ℝ) * I) := by
  push_cast
  ring_nf

/-- The rotation `e^{-πi/3}` in the form `e^{iφ}` with `φ` real. -/
private theorem exp_neg_pi_mul_I_div_three_eq :
    exp (-(π * I / 3)) = exp ((-(π / 3) : ℝ) * I) := by
  push_cast
  ring_nf

/-- **The common form of the oscillatory expansions.** Let `F(z e^{±πi/3})` be
`p(z) κ e^{∓iζ} G(z e^{±πi/3})` with constants `κ = κ₁, κ₂`, where `G ∼ ∑ (-1)^k c_k ζ^{-k}`. The
expansion of `α F(z e^{πi/3}) + β F(z e^{-πi/3})` with the phase `ϑ = ζ - τ`, in terms of the
amplitudes `A = α κ₁ e^{-iτ}` and `B = β κ₂ e^{iτ}`. -/
private theorem isBigO_combination_sub {δ : ℝ} (hδ : 0 < δ) {c : ℕ → ℝ} {F G p : ℂ → ℂ}
    (hG : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun k z ↦ (ζ[z] ^ k)⁻¹) (fun k ↦ (-1) ^ k * (c k : ℂ)) G)
    {κ₁ κ₂ : ℂ}
    (h₁ : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ},
      F (z * exp (π * I / 3)) = p z * κ₁ * exp (-(ζ[z] * I)) * G (z * exp (π * I / 3)))
    (h₂ : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ},
      F (z * exp (-(π * I / 3))) = p z * κ₂ * exp (ζ[z] * I) * G (z * exp (-(π * I / 3))))
    {α β τ A B : ℂ} (hA : α * κ₁ = A * exp (τ * I)) (hB : β * κ₂ = B * exp (-(τ * I))) (N M : ℕ) :
    (fun z ↦ α * F (z * exp (π * I / 3)) + β * F (z * exp (-(π * I / 3))) -
        p z * ((A + B) * (cos (ζ[z] - τ) * P[c, N, z] + sin (ζ[z] - τ) * Q[c, M, z]) +
          (B - A) * I * (sin (ζ[z] - τ) * P[c, N, z] - cos (ζ[z] - τ) * Q[c, M, z])))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}] fun z ↦ ‖p z‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  have hφ : |π / 3| = π / 3 := abs_of_pos (by positivity)
  have hI : I = exp ((π / 3 : ℝ) * I * (3 / 2)) := exp_pi_mul_I_div_two.symm.trans <| by
    push_cast
    ring_nf
  have hI' : -I = exp ((-(π / 3) : ℝ) * I * (3 / 2)) := exp_neg_pi_mul_I_div_two.symm.trans <| by
    push_cast
    ring_nf
  have hR₁ := isBigO_rotate_sub hφ hδ hI hG N M
  have hR₂ := isBigO_rotate_sub (by rwa [abs_neg]) hδ hI' hG N M
  rw [← exp_pi_mul_I_div_three_eq] at hR₁
  rw [← exp_neg_pi_mul_I_div_three_eq] at hR₂
  -- `|e^{∓iζ}| ≤ e^{|im ζ|}`
  have hE (s : ℝ) (hs : |s| = 1) (l : Filter ℂ) :
      (fun z ↦ exp (s * (ζ[z] * I))) =O[l] fun z ↦ Real.exp |(ζ[z]).im| :=
    IsBigO.of_bound 1 (.of_forall fun z ↦ by
      rw [one_mul, norm_exp, Real.norm_of_nonneg (Real.exp_nonneg _), re_ofReal_mul, mul_I_re]
      gcongr
      exact (le_abs_self _).trans_eq (by rw [abs_mul, hs, one_mul, abs_neg]))
  have h := ((isBigO_refl p _).norm_right.mul
    (((hE (-1) (by simp) _).const_mul_left (α * κ₁)).mul hR₁ |>.add
      (((hE 1 (by simp) _).const_mul_left (β * κ₂)).mul hR₂)))
  refine h.congr' ?_ (.of_forall fun z ↦ (mul_assoc _ _ _).symm)
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have e₁ : α * κ₁ * exp (-(ζ[z] * I)) = A * (cos (ζ[z] - τ) - sin (ζ[z] - τ) * I) := by
    rw [hA, mul_assoc, ← exp_add, show τ * I + -(ζ[z] * I) = -(ζ[z] - τ) * I by ring, exp_mul_I,
      cos_neg, sin_neg]
    ring
  have e₂ : β * κ₂ * exp (ζ[z] * I) = B * (cos (ζ[z] - τ) + sin (ζ[z] - τ) * I) := by
    rw [hB, mul_assoc, ← exp_add, show -(τ * I) + ζ[z] * I = (ζ[z] - τ) * I by ring, exp_mul_I]
  simp only [ofReal_neg, ofReal_one, neg_one_mul, one_mul]
  rw [hz₁, hz₂]
  linear_combination (-p z * (P[c, N, z] + I * Q[c, M, z])) * e₁ -
    p z * (P[c, N, z] - I * Q[c, M, z]) * e₂ +
      p z * (A + B) * sin (ζ[z] - τ) * Q[c, M, z] * I_sq

/-- The values of `ζ` and of the fourth root at the two points `z e^{±πi/3}`. -/
private theorem eventually_rotations_eq {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}, z ^ (1 / 4 : ℂ) ≠ 0 ∧
      (ζ[z * exp (π * I / 3)] = ζ[z] * I ∧ ζ[z * exp (-(π * I / 3))] = -(ζ[z] * I)) ∧
        (z * exp (π * I / 3)) ^ (1 / 4 : ℂ) = exp (π * I / 12) * z ^ (1 / 4 : ℂ) ∧
        (z * exp (-(π * I / 3))) ^ (1 / 4 : ℂ) = exp (-(π * I / 12)) * z ^ (1 / 4 : ℂ) := by
  have hφ : |π / 3| = π / 3 := abs_of_pos (by positivity)
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    eventually_arg_mul_exp hφ hδ, eventually_arg_mul_exp (φ := -(π / 3)) (by rwa [abs_neg]) hδ]
    with z hz0 hz hz'
  have h (φ : ℝ) (hz : arg (z * exp (φ * I)) = arg z + φ) {s u : ℂ} (hu : φ * I * s = u) :
      (z * exp (φ * I)) ^ s = exp u * z ^ s := by
    rw [mul_exp_mul_I_cpow_of_arg_eq hz, hu]
  rw [exp_pi_mul_I_div_three_eq, exp_neg_pi_mul_I_div_three_eq]
  refine ⟨by simp [cpow_eq_zero_iff, hz0], ⟨?_, ?_⟩, h _ hz.1 ?_, h _ hz'.1 ?_⟩
  · rw [h _ hz.1 (u := π * I / 2) (by push_cast; ring), exp_pi_mul_I_div_two]
    ring
  · rw [h _ hz'.1 (u := -(π * I / 2)) (by push_cast; ring), exp_neg_pi_mul_I_div_two]
    ring
  · push_cast
    ring
  · push_cast
    ring

/-! ### The expansions of combinations of `Ai` and `Ai′` at `z e^{±πi/3}` -/

/-- The case `F = Ai` of the common form. -/
private theorem isBigO_airyAi_combination_sub {δ : ℝ} (hδ : 0 < δ) {α β τ A B : ℂ}
    (hA : α * exp (-(π * I / 12)) = A * exp (τ * I))
    (hB : β * exp (π * I / 12) = B * exp (-(τ * I))) (N M : ℕ) :
    (fun z ↦ α * airyAi (z * exp (π * I / 3)) + β * airyAi (z * exp (-(π * I / 3))) -
        (2 * √π * z ^ (1 / 4 : ℂ))⁻¹ *
          ((A + B) * (cos (ζ[z] - τ) * P[airyU, N, z] + sin (ζ[z] - τ) * Q[airyU, M, z]) +
            (B - A) * I * (sin (ζ[z] - τ) * P[airyU, N, z] - cos (ζ[z] - τ) * Q[airyU, M, z])))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (-(1 / 4) : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := isBigO_combination_sub hδ (hasAsymptoticExpansion_airyAi hδ) (F := airyAi)
    (p := fun z ↦ z ^ (-(1 / 4) : ℂ)) (κ₁ := (2 * √π : ℂ)⁻¹ * exp (-(π * I / 12)))
    (κ₂ := (2 * √π : ℂ)⁻¹ * exp (π * I / 12)) ?_ ?_ (A := (2 * √π : ℂ)⁻¹ * A)
    (B := (2 * √π : ℂ)⁻¹ * B) (τ := τ) (α := α) (β := β)
    (by linear_combination (2 * √π : ℂ)⁻¹ * hA) (by linear_combination (2 * √π : ℂ)⁻¹ * hB) N M
  · refine h.congr_left fun z ↦ ?_
    rw [cpow_neg]
    ring
  · filter_upwards [eventually_rotations_eq hδ] with z ⟨hz, ⟨hζ, _⟩, hq, _⟩
    rw [hζ, hq, exp_neg, exp_neg, cpow_neg]
    generalize airyAi _ = w
    field_simp
  · filter_upwards [eventually_rotations_eq hδ] with z ⟨hz, ⟨_, hζ⟩, _, hq⟩
    rw [hζ, hq, exp_neg (ζ[z] * I), exp_neg (π * I / 12), cpow_neg]
    generalize airyAi _ = w
    field_simp

/-- The case `F = Ai′` of the common form. -/
private theorem isBigO_deriv_airyAi_combination_sub {δ : ℝ} (hδ : 0 < δ) {α β τ A B : ℂ}
    (hA : α * exp (π * I / 12) = -(A * exp (τ * I)))
    (hB : β * exp (-(π * I / 12)) = -(B * exp (-(τ * I)))) (N M : ℕ) :
    (fun z ↦ α * deriv airyAi (z * exp (π * I / 3)) + β * deriv airyAi (z * exp (-(π * I / 3))) -
        z ^ (1 / 4 : ℂ) / (2 * √π) *
          ((A + B) * (cos (ζ[z] - τ) * P[airyV, N, z] + sin (ζ[z] - τ) * Q[airyV, M, z]) +
            (B - A) * I * (sin (ζ[z] - τ) * P[airyV, N, z] - cos (ζ[z] - τ) * Q[airyV, M, z])))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (1 / 4 : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := isBigO_combination_sub hδ (hasAsymptoticExpansion_deriv_airyAi hδ)
    (F := deriv airyAi) (p := fun z ↦ z ^ (1 / 4 : ℂ))
    (κ₁ := -((2 * √π : ℂ)⁻¹ * exp (π * I / 12)))
    (κ₂ := -((2 * √π : ℂ)⁻¹ * exp (-(π * I / 12)))) ?_ ?_ (A := (2 * √π : ℂ)⁻¹ * A)
    (B := (2 * √π : ℂ)⁻¹ * B) (τ := τ) (α := α) (β := β)
    (by linear_combination -(2 * √π : ℂ)⁻¹ * hA) (by linear_combination -(2 * √π : ℂ)⁻¹ * hB) N M
  · refine h.congr_left fun z ↦ ?_
    ring
  · filter_upwards [eventually_rotations_eq hδ] with z ⟨hz, ⟨hζ, _⟩, hq, _⟩
    rw [hζ, hq, exp_neg]
    generalize deriv airyAi _ = w
    field_simp
  · filter_upwards [eventually_rotations_eq hδ] with z ⟨hz, ⟨_, hζ⟩, _, hq⟩
    rw [hζ, hq, exp_neg (ζ[z] * I), exp_neg (π * I / 12)]
    generalize deriv airyAi _ = w
    field_simp

/-- Equal exponents give equal products of exponentials. -/
private theorem exp_mul_exp_eq {a b c d : ℂ} (h : a + b = c + d) :
    exp a * exp b = exp c * exp d := by
  rw [← exp_add, h, exp_add]

/-! ### `Ai`, `Bi` and their derivatives at `-z` -/

/-- **The oscillatory expansion of `Ai`** (DLMF 9.7.9), with independent truncations of the even
and odd sums: with `ζ = (2/3) z^{3/2}`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Ai(-z) = (√π z^{1/4})⁻¹ (cos(ζ - π/4) ∑_{k<N} (-1)^k u_{2k} ζ^{-2k}
+ sin(ζ - π/4) ∑_{k<M} (-1)^k u_{2k+1} ζ^{-2k-1})`
up to `O(|z^{-1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_airyAi_neg_sub_osc {δ : ℝ} (hδ : 0 < δ) (N M : ℕ) :
    (fun z ↦ airyAi (-z) - (√π * z ^ (1 / 4 : ℂ))⁻¹ *
        (cos (ζ[z] - π / 4) * P[airyU, N, z] + sin (ζ[z] - π / 4) * Q[airyU, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (-(1 / 4) : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  refine (isBigO_airyAi_combination_sub hδ (α := exp (π * I / 3)) (β := exp (-(π * I / 3)))
    (τ := π / 4) (A := 1) (B := 1) ?_ ?_ N M).congr_left fun z ↦ ?_
  · rw [one_mul, ← exp_add]
    ring_nf
  · rw [one_mul, ← exp_add]
    ring_nf
  · rw [airyAi_neg_eq_airyAi_rotations]
    ring

/-- **The oscillatory expansion of `Bi`** (DLMF 9.7.11), with independent truncations of the even
and odd sums: with `ζ = (2/3) z^{3/2}`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Bi(-z) = (√π z^{1/4})⁻¹ (-sin(ζ - π/4) ∑_{k<N} (-1)^k u_{2k} ζ^{-2k}
+ cos(ζ - π/4) ∑_{k<M} (-1)^k u_{2k+1} ζ^{-2k-1})`
up to `O(|z^{-1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_airyBi_neg_sub_osc {δ : ℝ} (hδ : 0 < δ) (N M : ℕ) :
    (fun z ↦ airyBi (-z) - (√π * z ^ (1 / 4 : ℂ))⁻¹ *
        (-sin (ζ[z] - π / 4) * P[airyU, N, z] + cos (ζ[z] - π / 4) * Q[airyU, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (-(1 / 4) : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  refine (isBigO_airyAi_combination_sub hδ (α := exp (-(π * I / 6))) (β := exp (π * I / 6))
    (τ := π / 4) (A := -I) (B := I) ?_ ?_ N M).congr_left fun z ↦ ?_
  · rw [← exp_neg_pi_mul_I_div_two]
    exact exp_mul_exp_eq (by ring)
  · nth_rw 3 [← exp_pi_mul_I_div_two]
    exact exp_mul_exp_eq (by ring)
  · rw [airyBi_neg_eq_airyAi_rotations]
    linear_combination (-(√π * z ^ (1 / 4 : ℂ))⁻¹ * (sin (ζ[z] - π / 4) * P[airyU, N, z] -
      cos (ζ[z] - π / 4) * Q[airyU, M, z])) * I_sq

/-- **The oscillatory expansion of `Ai′`** (DLMF 9.7.10), with independent truncations of the even
and odd sums: with `ζ = (2/3) z^{3/2}`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Ai′(-z) = (z^{1/4}/√π) (sin(ζ - π/4) ∑_{k<N} (-1)^k v_{2k} ζ^{-2k}
- cos(ζ - π/4) ∑_{k<M} (-1)^k v_{2k+1} ζ^{-2k-1})`
up to `O(|z^{1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_deriv_airyAi_neg_sub_osc {δ : ℝ} (hδ : 0 < δ) (N M : ℕ) :
    (fun z ↦ deriv airyAi (-z) - z ^ (1 / 4 : ℂ) / √π *
        (sin (ζ[z] - π / 4) * P[airyV, N, z] - cos (ζ[z] - π / 4) * Q[airyV, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (1 / 4 : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  refine (isBigO_deriv_airyAi_combination_sub hδ (α := -exp (2 * π * I / 3))
    (β := -exp (-(2 * π * I / 3))) (τ := π / 4) (A := I) (B := -I) ?_ ?_ N M).congr_left
      fun z ↦ ?_
  · nth_rw 3 [← exp_pi_mul_I_div_two]
    rw [neg_mul, exp_mul_exp_eq (c := π * I / 2) (d := π / 4 * I) (by ring)]
  · rw [← exp_neg_pi_mul_I_div_two, neg_mul,
      exp_mul_exp_eq (c := -(π * I / 2)) (d := -(π / 4 * I)) (by ring)]
  · rw [deriv_airyAi_neg_eq_deriv_airyAi_rotations]
    linear_combination (z ^ (1 / 4 : ℂ) / √π * (sin (ζ[z] - π / 4) * P[airyV, N, z] -
      cos (ζ[z] - π / 4) * Q[airyV, M, z])) * I_sq

/-- **The oscillatory expansion of `Bi′`** (DLMF 9.7.12), with independent truncations of the even
and odd sums: with `ζ = (2/3) z^{3/2}`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Bi′(-z) = (z^{1/4}/√π) (cos(ζ - π/4) ∑_{k<N} (-1)^k v_{2k} ζ^{-2k}
+ sin(ζ - π/4) ∑_{k<M} (-1)^k v_{2k+1} ζ^{-2k-1})`
up to `O(|z^{1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_deriv_airyBi_neg_sub_osc {δ : ℝ} (hδ : 0 < δ) (N M : ℕ) :
    (fun z ↦ deriv airyBi (-z) - z ^ (1 / 4 : ℂ) / √π *
        (cos (ζ[z] - π / 4) * P[airyV, N, z] + sin (ζ[z] - π / 4) * Q[airyV, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (1 / 4 : ℂ)‖ * Real.exp |(ζ[z]).im| *
        (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  refine (isBigO_deriv_airyAi_combination_sub hδ (α := -exp (π * I / 6))
    (β := -exp (-(π * I / 6))) (τ := π / 4) (A := 1) (B := 1) ?_ ?_ N M).congr_left fun z ↦ ?_
  · rw [neg_mul, one_mul, ← exp_add]
    ring_nf
  · rw [neg_mul, one_mul, ← exp_add]
    ring_nf
  · rw [deriv_airyBi_neg_eq_deriv_airyAi_rotations]
    ring

/-! ### `Bi` and `Bi′` at `z e^{±πi/3}` -/

/-- The factors `e^{±iτ}` for the phase shift `τ = π/4 + ε (i/2) log 2`, where `ε = ±1`:
`√2 e^{iτ}` is `e^{πi/4}` or `2 e^{πi/4}`, and `√2 e^{-iτ}` is `2 e^{-πi/4}` or `e^{-πi/4}`. -/
private theorem sqrt_two_mul_exp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    √2 * exp ((π / 4 + ε * (I / 2) * Real.log 2) * I) = (3 - ε) / 2 * exp (π * I / 4) ∧
      √2 * exp (-((π / 4 + ε * (I / 2) * Real.log 2) * I)) =
        (3 + ε) / 2 * exp (-(π * I / 4)) := by
  have hlog : exp (Real.log 2 / 2) = √2 := by
    rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, Real.exp_half, Real.exp_log two_pos]
  have h2 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  have h0 : (√2 : ℂ) ≠ 0 := by rintro h; simp [h] at h2
  have e₁ : (π / 4 + ε * (I / 2) * Real.log 2) * I = π * I / 4 + -ε * (Real.log 2 / 2) := by
    linear_combination ε * Real.log 2 / 2 * I_sq
  rw [e₁, neg_add, exp_add, exp_add]
  rcases hε with rfl | rfl
  · rw [neg_one_mul, neg_neg, exp_neg (_ / 2), hlog]
    constructor
    · field_simp
      ring
    · linear_combination exp (-(π * I / 4)) * h2
  · rw [neg_neg, one_mul, exp_neg (_ / 2), hlog]
    constructor
    · linear_combination exp (π * I / 4) * h2
    · field_simp
      ring

private theorem sqrt_two_div_pi : (√(2 / π) : ℂ) = √2 * (√π : ℂ)⁻¹ := by
  rw [Real.sqrt_div zero_le_two, ofReal_div, div_eq_mul_inv]

/-- **The expansion of `Bi` near the rays `arg z = ±π/3`** (DLMF 9.7.13), with independent
truncations of the even and odd sums: with `ζ = (2/3) z^{3/2}`, `ε = ±1` and
`ϑ = ζ - π/4 - ε (i/2) log 2`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Bi(z e^{επi/3}) = √(2/π) e^{επi/6} z^{-1/4} (cos ϑ ∑_{k<N} (-1)^k u_{2k} ζ^{-2k}
+ sin ϑ ∑_{k<M} (-1)^k u_{2k+1} ζ^{-2k-1})`
up to `O(|z^{-1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_airyBi_mul_exp_sub_osc {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {δ : ℝ} (hδ : 0 < δ)
    (N M : ℕ) :
    (fun z ↦ airyBi (z * exp (ε * (π * I / 3))) -
        √(2 / π) * exp (ε * (π * I / 6)) * z ^ (-(1 / 4) : ℂ) *
          (cos (ζ[z] - π / 4 - ε * (I / 2) * Real.log 2) * P[airyU, N, z] +
            sin (ζ[z] - π / 4 - ε * (I / 2) * Real.log 2) * Q[airyU, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (-(1 / 4) : ℂ)‖ * Real.exp |(ζ[z]).im| *
          (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  obtain ⟨h₁, h₂⟩ := sqrt_two_mul_exp hε
  have hA : exp (π * I / 2) * exp (-(π * I / 12)) = exp (π * I / 6) * exp (π * I / 4) :=
    exp_mul_exp_eq (by ring)
  have hB : exp (-(π * I / 2)) * exp (π * I / 12) = exp (-(π * I / 6)) * exp (-(π * I / 4)) :=
    exp_mul_exp_eq (by ring)
  rw [exp_pi_mul_I_div_two] at hA
  rw [exp_neg_pi_mul_I_div_two] at hB
  rcases hε with rfl | rfl
  · have hB' : exp (-(π * I / 2)) * exp (π * I / 3) * exp (π * I / 12) =
        exp (π * I / 6) * exp (-(π * I / 4)) := by
      rw [← exp_add]
      exact exp_mul_exp_eq (by ring)
    rw [exp_neg_pi_mul_I_div_two] at hB'
    refine (isBigO_airyAi_combination_sub hδ (α := I) (β := -(2 * I * exp (π * I / 3)))
      (τ := π / 4 + 1 * (I / 2) * Real.log 2) (A := √2 * exp (π * I / 6))
      (B := √2 * exp (π * I / 6)) (by linear_combination hA - exp (π * I / 6) * h₁)
      (by linear_combination 2 * hB' - exp (π * I / 6) * h₂) N M).congr_left fun z ↦ ?_
    rw [one_mul (π * I / 3), one_mul (π * I / 6), airyBi_mul_exp_pi_mul_I_div_three,
      sqrt_two_div_pi, sub_sub ζ[z], cpow_neg]
    generalize P[airyU, N, z] = p
    generalize Q[airyU, M, z] = q
    ring
  · have hA' : exp (π * I / 2) * exp (-(π * I / 3)) * exp (-(π * I / 12)) =
        exp (-(π * I / 6)) * exp (π * I / 4) := by
      rw [← exp_add]
      exact exp_mul_exp_eq (by ring)
    rw [exp_pi_mul_I_div_two] at hA'
    refine (isBigO_airyAi_combination_sub hδ (α := 2 * I * exp (-(π * I / 3))) (β := -I)
      (τ := π / 4 + -1 * (I / 2) * Real.log 2) (A := √2 * exp (-(π * I / 6)))
      (B := √2 * exp (-(π * I / 6))) (by linear_combination 2 * hA' - exp (-(π * I / 6)) * h₁)
      (by linear_combination hB - exp (-(π * I / 6)) * h₂) N M).congr_left fun z ↦ ?_
    rw [neg_one_mul (π * I / 3), neg_one_mul (π * I / 6), airyBi_mul_exp_neg_pi_mul_I_div_three,
      sqrt_two_div_pi, sub_sub ζ[z], cpow_neg]
    generalize P[airyU, N, z] = p
    generalize Q[airyU, M, z] = q
    ring

/-- **The expansion of `Bi′` near the rays `arg z = ±π/3`** (DLMF 9.7.14), with independent
truncations of the even and odd sums: with `ζ = (2/3) z^{3/2}`, `ε = ±1` and
`ϑ = ζ - π/4 - ε (i/2) log 2`, as `z → ∞` in `|arg z| ≤ 2π/3 - δ`,
`Bi′(z e^{επi/3}) = √(2/π) e^{-επi/6} z^{1/4} (-sin ϑ ∑_{k<N} (-1)^k v_{2k} ζ^{-2k}
+ cos ϑ ∑_{k<M} (-1)^k v_{2k+1} ζ^{-2k-1})`
up to `O(|z^{1/4}| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1}))`. -/
theorem isBigO_deriv_airyBi_mul_exp_sub_osc {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {δ : ℝ} (hδ : 0 < δ)
    (N M : ℕ) :
    (fun z ↦ deriv airyBi (z * exp (ε * (π * I / 3))) -
        √(2 / π) * exp (-(ε * (π * I / 6))) * z ^ (1 / 4 : ℂ) *
          (-sin (ζ[z] - π / 4 - ε * (I / 2) * Real.log 2) * P[airyV, N, z] +
            cos (ζ[z] - π / 4 - ε * (I / 2) * Real.log 2) * Q[airyV, M, z]))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 2 * π / 3 - δ}]
        fun z ↦ ‖z ^ (1 / 4 : ℂ)‖ * Real.exp |(ζ[z]).im| *
          (‖ζ[z]‖ ^ (-(2 * N : ℤ)) + ‖ζ[z]‖ ^ (-(2 * M + 1 : ℤ))) := by
  obtain ⟨h₁, h₂⟩ := sqrt_two_mul_exp hε
  rcases hε with rfl | rfl
  · have hA : exp (π * I / 12) = exp (-(π * I / 6)) * exp (π * I / 4) := by
      rw [← exp_add]
      ring_nf
    have hB : exp (-(π * I / 3)) * exp (-(π * I / 12)) =
        exp (-(π * I / 6)) * exp (-(π * I / 4)) := exp_mul_exp_eq (by ring)
    refine (isBigO_deriv_airyAi_combination_sub hδ (α := I) (β := -(2 * I * exp (-(π * I / 3))))
      (τ := π / 4 + 1 * (I / 2) * Real.log 2) (A := -(√2 * I * exp (-(π * I / 6))))
      (B := √2 * I * exp (-(π * I / 6)))
      (by linear_combination I * hA - I * exp (-(π * I / 6)) * h₁)
      (by linear_combination -2 * I * hB + I * exp (-(π * I / 6)) * h₂) N M).congr_left
        fun z ↦ ?_
    rw [one_mul (π * I / 3), one_mul (π * I / 6), deriv_airyBi_mul_exp_pi_mul_I_div_three,
      sqrt_two_div_pi, sub_sub ζ[z]]
    generalize P[airyV, N, z] = p
    generalize Q[airyV, M, z] = q
    linear_combination (-√2 * (√π : ℂ)⁻¹ * z ^ (1 / 4 : ℂ) * exp (-(π * I / 6)) *
      (sin (ζ[z] - (π / 4 + 1 * (I / 2) * Real.log 2)) * p -
        cos (ζ[z] - (π / 4 + 1 * (I / 2) * Real.log 2)) * q)) * I_sq
  · have hA : exp (π * I / 3) * exp (π * I / 12) = exp (π * I / 6) * exp (π * I / 4) :=
      exp_mul_exp_eq (by ring)
    have hB : exp (-(π * I / 12)) = exp (π * I / 6) * exp (-(π * I / 4)) := by
      rw [← exp_add]
      ring_nf
    refine (isBigO_deriv_airyAi_combination_sub hδ (α := 2 * I * exp (π * I / 3)) (β := -I)
      (τ := π / 4 + -1 * (I / 2) * Real.log 2) (A := -(√2 * I * exp (π * I / 6)))
      (B := √2 * I * exp (π * I / 6))
      (by linear_combination 2 * I * hA - I * exp (π * I / 6) * h₁)
      (by linear_combination -I * hB + I * exp (π * I / 6) * h₂) N M).congr_left fun z ↦ ?_
    rw [neg_one_mul (π * I / 3), neg_one_mul (π * I / 6), neg_neg (π * I / 6),
      deriv_airyBi_mul_exp_neg_pi_mul_I_div_three, sqrt_two_div_pi, sub_sub ζ[z]]
    generalize P[airyV, N, z] = p
    generalize Q[airyV, M, z] = q
    linear_combination (-√2 * (√π : ℂ)⁻¹ * z ^ (1 / 4 : ℂ) * exp (π * I / 6) *
      (sin (ζ[z] - (π / 4 + -1 * (I / 2) * Real.log 2)) * p -
        cos (ζ[z] - (π / 4 + -1 * (I / 2) * Real.log 2)) * q)) * I_sq

end TauCeti
