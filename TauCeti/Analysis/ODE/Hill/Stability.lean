/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import TauCeti.Analysis.ODE.Hill.Floquet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Bounded and unbounded solutions of Hill's equation

Let `Q : ℝ → ℝ` be continuous and `π`-periodic. This file decides, in terms of the discriminant
`Δ(λ)` (`TauCeti.hillDiscriminant`) and the monodromy matrix `M(λ)` (`TauCeti.hillMonodromy`),
when the solutions of Hill's equation `w'' + (λ + Q(x)) w = 0` are bounded on `ℝ`. The multipliers
of the equation are the roots `ρ`, `1/ρ` of `ρ² - Δ(λ) ρ + 1`. If `Δ(λ)` is real with
`|Δ(λ)| < 2` they are distinct and of modulus one, and the two Floquet solutions are bounded. If
`Δ(λ)` lies outside the real interval `[-2, 2]`, one multiplier has modulus greater than one and
the other less than one, and every nontrivial solution grows exponentially in one direction. If
`Δ(λ) = ±2`, the solutions are bounded exactly when all of them are periodic or antiperiodic,
that is when `M(λ) = ±I`; otherwise some solution grows linearly.

## Main results

* `TauCeti.IsHillSolution.isBounded_range_of_hillDiscriminant_eq_ofReal`: if `Δ(λ)` is real
  with `|Δ(λ)| < 2`, every solution is bounded on `ℝ`;
  `TauCeti.IsHillSolution.isBounded_range_of_norm_hillDiscriminant_lt_two` is the case of real
  `λ`.
* `TauCeti.IsHillSolution.isBounded_range_of_hillMonodromy_eq_smul`: if `M(λ)` is a scalar
  matrix, every solution is bounded on `ℝ`.
* `TauCeti.IsHillSolution.not_isBounded_range`: if `Δ(λ)` is not a real number in `[-2, 2]`,
  every nontrivial solution is unbounded on `ℝ`;
  `TauCeti.IsHillSolution.not_isBounded_range_of_two_lt_norm_hillDiscriminant` is the case
  `|Δ(λ)| > 2`.
* `TauCeti.exists_hillSolution_not_isBounded_range`: if `Δ(λ) = ±2` but `M(λ) ≠ ±I`, some
  solution is unbounded on `ℝ`.
* `TauCeti.forall_hillSolution_isBounded_range_iff`: every solution is bounded on `ℝ` iff
  `Δ(λ)` is real with `|Δ(λ)| < 2`, or `M(λ) = I`, or `M(λ) = -I`.

## References

* J. K. Hale, H. Koçak, *Dynamics and Bifurcations*, §8.6, Lemma 8.22 and Theorem 8.25.
* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, §2.6, p. 68.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Bornology Complex ComplexConjugate Matrix Set
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-- **Bounded solutions.** For a continuous `π`-periodic potential, if the discriminant `Δ(λ)` is
a real number `t` with `|t| < 2`, every solution of Hill's equation is bounded on `ℝ`. -/
theorem IsHillSolution.isBounded_range_of_hillDiscriminant_eq_ofReal (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {t : ℝ} (ht : |t| < 2) (hΔ : hillDiscriminant Q lam = t)
    (hw : IsHillSolution Q lam w) : IsBounded (range w) := by
  obtain ⟨ht₁, ht₂⟩ := abs_lt.1 ht
  -- The characteristic exponent `ν = arccos (t / 2) / π` lies strictly between `0` and `1`.
  set ν := Real.arccos (t / 2) / π
  have hπν : π * ν = Real.arccos (t / 2) := mul_div_cancel₀ _ Real.pi_ne_zero
  have hν₀ : 0 < ν := div_pos (Real.arccos_pos.2 (by linarith)) Real.pi_pos
  have hν₁ : ν < 1 := (div_lt_one Real.pi_pos).2 (Real.arccos_lt_pi.2 (by linarith))
  have hνZ : ∀ n : ℤ, (ν : ℂ) ≠ n := fun n hn ↦ by
    have hn' : ν = n := by exact_mod_cast hn
    have h₀ : (0 : ℝ) < n := hn' ▸ hν₀
    have h₁ : (n : ℝ) < 1 := hn' ▸ hν₁
    norm_cast at h₀ h₁
    omega
  have hc : 2 * Complex.cos (π * ν) = hillDiscriminant Q lam := by
    rw [hΔ, ← ofReal_mul, hπν, ← ofReal_cos, Real.cos_arccos (by linarith) (by linarith)]
    push_cast
    ring
  have hnorm (σ : ℝ) : ‖cexp (π * I * σ)‖ = 1 := by
    rw [show (π : ℂ) * I * σ = (π * σ : ℝ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  obtain ⟨w₁, w₂, hw₁, hw₂, hm₁, hm₂, hW⟩ := exists_hillFloquet_pair hQ hper hνZ hc
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 <|
    Function.isBounded_range_of_forall_add_eq_mul hm₁ (hnorm ν) Real.pi_ne_zero hw₁.continuous
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 <|
    Function.isBounded_range_of_forall_add_eq_mul (ρ := cexp (π * I * -ν)) hm₂
      (by simpa using hnorm (-ν)) Real.pi_ne_zero hw₂.continuous
  obtain ⟨a, b, rfl⟩ := hw₁.exists_eq_smul_add_smul hw₂ hW hw
  refine isBounded_iff_forall_norm_le.2 ⟨‖a‖ * C₁ + ‖b‖ * C₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc ‖(a • w₁ + b • w₂) x‖ ≤ ‖a‖ * ‖w₁ x‖ + ‖b‖ * ‖w₂ x‖ := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_mul] using
          norm_add_le (a * w₁ x) (b * w₂ x)
    _ ≤ ‖a‖ * C₁ + ‖b‖ * C₂ := by
        gcongr
        exacts [hC₁ _ ⟨x, rfl⟩, hC₂ _ ⟨x, rfl⟩]

/-- **Bounded solutions for real `λ`.** For a continuous `π`-periodic potential and real `λ`
with `|Δ(λ)| < 2`, every solution of Hill's equation is bounded on `ℝ`. -/
theorem IsHillSolution.isBounded_range_of_norm_hillDiscriminant_lt_two (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {lam : ℝ} (hΔ : ‖hillDiscriminant Q lam‖ < 2)
    (hw : IsHillSolution Q lam w) : IsBounded (range w) := by
  have he : hillDiscriminant Q lam = ((hillDiscriminant Q lam).re : ℂ) :=
    Complex.ext (by simp) (by simp [hQ])
  rw [he, norm_real, Real.norm_eq_abs] at hΔ
  exact hw.isBounded_range_of_hillDiscriminant_eq_ofReal hQ hper hΔ he

/-- **Coexistence gives bounded solutions.** For a continuous `π`-periodic potential, if the
monodromy matrix is a scalar matrix `s I` (so `s = ±1`, and every solution is periodic or
antiperiodic), every solution of Hill's equation is bounded on `ℝ`. -/
theorem IsHillSolution.isBounded_range_of_hillMonodromy_eq_smul (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {s : ℂ}
    (hM : hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hw : IsHillSolution Q lam w) : IsBounded (range w) := by
  have hs : ‖s‖ ^ 2 = 1 := by
    have h := det_hillMonodromy hQ lam
    rw [hM, det_smul, det_one, Fintype.card_fin, mul_one] at h
    rw [← norm_pow, h, norm_one]
  exact Function.isBounded_range_of_forall_add_eq_mul
    ((forall_hillSolution_add_pi_eq_mul_iff hQ hper s).2 hM w hw)
    ((pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 hs) Real.pi_ne_zero hw.continuous

/-- **Unbounded solutions.** For a continuous `π`-periodic potential, if the discriminant `Δ(λ)`
is not a real number in `[-2, 2]`, every nontrivial solution of Hill's equation is unbounded on
`ℝ`: the multipliers `ρ`, `1/ρ` have moduli other than one, and the solution grows like `|ρ|ⁿ`
along `x + nπ` or along `x - nπ`. -/
theorem IsHillSolution.not_isBounded_range (hQ : Continuous Q) (hper : Function.Periodic Q π)
    (hΔ : ∀ t : ℝ, |t| ≤ 2 → hillDiscriminant Q lam ≠ t) (hw : IsHillSolution Q lam w)
    (hw0 : w ≠ 0) : ¬ IsBounded (range w) := by
  -- The multipliers `ρ = e^{iz}` and `σ = e^{-iz}`, with `2 cos z = Δ(λ)`.
  obtain ⟨z, hz⟩ := Complex.cos_surjective (hillDiscriminant Q lam / 2)
  set ρ := cexp (z * I)
  set σ := cexp (-z * I)
  have hsum : ρ + σ = hillDiscriminant Q lam := by
    rw [← Complex.two_cos, hz]
    ring
  have hprod : ρ * σ = 1 := by simp [ρ, σ, neg_mul, Complex.exp_neg]
  have hρ : ‖ρ‖ ≠ 1 := fun h ↦ by
    have hσ : σ = conj ρ := by rw [← inv_eq_conj h, eq_inv_of_mul_eq_one_right hprod]
    refine hΔ (2 * ρ.re) ?_ (by rw [← hsum, hσ, add_conj])
    rw [abs_mul, abs_two]
    linarith [abs_re_le_norm ρ]
  have hσ : ‖σ‖ ≠ 1 := fun h ↦ hρ (by simpa [h] using congrArg norm hprod)
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  -- `u(x) = w(x + π) - σ w(x)` has multiplier `ρ` and is bounded, so it vanishes.
  have hu : ∀ x, w (x + π + π) - σ * w (x + π) = ρ * (w (x + π) - σ * w x) := fun x ↦ by
    linear_combination hw.add_pi_add_pi hQ hper x - w (x + π) * hsum + w x * hprod
  have hub : IsBounded (range fun x ↦ w (x + π) - σ * w x) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C + ‖σ‖ * C, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc ‖w (x + π) - σ * w x‖ ≤ ‖w (x + π)‖ + ‖σ‖ * ‖w x‖ := by
          simpa only [norm_mul] using norm_sub_le (w (x + π)) (σ * w x)
      _ ≤ C + ‖σ‖ * C := by
          gcongr
          exacts [hC _ ⟨_, rfl⟩, hC _ ⟨_, rfl⟩]
  have hu0 : (fun x ↦ w (x + π) - σ * w x) = 0 := by
    by_contra h
    exact Function.not_isBounded_range_of_forall_add_eq_mul hu hρ h hub
  -- So `w` itself has multiplier `σ`, and it is unbounded.
  exact Function.not_isBounded_range_of_forall_add_eq_mul (c := π)
    (fun x ↦ sub_eq_zero.1 (congrFun hu0 x)) hσ hw0 hb

/-- **Unbounded solutions for `|Δ(λ)| > 2`.** For a continuous `π`-periodic potential, if
`|Δ(λ)| > 2`, every nontrivial solution of Hill's equation is unbounded on `ℝ`. -/
theorem IsHillSolution.not_isBounded_range_of_two_lt_norm_hillDiscriminant (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (hΔ : 2 < ‖hillDiscriminant Q lam‖)
    (hw : IsHillSolution Q lam w) (hw0 : w ≠ 0) : ¬ IsBounded (range w) :=
  hw.not_isBounded_range hQ hper (fun t ht h ↦ by
    rw [h, norm_real, Real.norm_eq_abs] at hΔ
    linarith) hw0

/-- **Linear growth at the band edges.** For a continuous `π`-periodic potential, if
`Δ(λ) = 2s` with `s = ±1` but the monodromy matrix is not `s I`, some solution of Hill's equation
is unbounded on `ℝ`: it satisfies `w(x + π) = s w(x) + c P(x)` with `c ≠ 0` and `P` a nontrivial
solution of multiplier `s`, so it grows linearly along `x + nπ`. -/
theorem exists_hillSolution_not_isBounded_range (hQ : Continuous Q)
    (hper : Function.Periodic Q π) {s : ℂ} (hs : s ^ 2 = 1) (hΔ : hillDiscriminant Q lam = 2 * s)
    (hM : hillMonodromy Q lam ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ w, IsHillSolution Q lam w ∧ ¬ IsBounded (range w) := by
  obtain ⟨P, -, hP0, hPm, hall⟩ :=
    exists_hillSolution_add_pi_eq_mul_add_of_discriminant_eq hQ hper hs hΔ
  obtain ⟨w, hw, hws⟩ : ∃ w, IsHillSolution Q lam w ∧ ¬ ∀ x, w (x + π) = s * w x := by
    by_contra! h
    exact hM ((forall_hillSolution_add_pi_eq_mul_iff hQ hper s).1 h)
  obtain ⟨c, hc⟩ := hall w hw
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hws fun x ↦ by simpa using hc x
  refine ⟨w, hw, fun hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hP0
  have hs1 : ‖s‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 (by rw [← norm_pow, hs, norm_one])
  have hK : 0 < ‖c‖ * ‖P x₀‖ := mul_pos (norm_pos_iff.2 hc0) (norm_pos_iff.2 hx₀)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / (‖c‖ * ‖P x₀‖))
  rw [div_lt_iff₀ hK] at hn
  -- `w(x₀ + (n + 1)π) = sⁿ⁺¹ w(x₀) + (n + 1) sⁿ c P(x₀)` grows linearly in `n`.
  have hit := Function.apply_add_succ_nsmul_eq_pow_mul_add hPm hc n x₀
  have hle : ((n + 1 : ℕ) : ℝ) * (‖c‖ * ‖P x₀‖) ≤ C + C := by
    calc ((n + 1 : ℕ) : ℝ) * (‖c‖ * ‖P x₀‖)
        = ‖w (x₀ + (n + 1) • π) - s ^ (n + 1) * w x₀‖ := by
          rw [hit, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, norm_pow, hs1, one_pow,
            mul_one, Complex.norm_natCast, mul_assoc]
      _ ≤ ‖w (x₀ + (n + 1) • π)‖ + ‖s‖ ^ (n + 1) * ‖w x₀‖ := by
          simpa only [norm_mul, norm_pow] using
            norm_sub_le (w (x₀ + (n + 1) • π)) (s ^ (n + 1) * w x₀)
      _ ≤ C + C := by
          rw [hs1, one_pow, one_mul]
          gcongr
          exacts [hC _ ⟨_, rfl⟩, hC _ ⟨_, rfl⟩]
  push_cast at hle
  linarith

/-- **Stability of Hill's equation.** For a continuous `π`-periodic potential, every solution of
Hill's equation is bounded on `ℝ` iff the discriminant `Δ(λ)` is a real number with
`|Δ(λ)| < 2`, or the monodromy matrix is `I` or `-I` (every solution is periodic, resp.
antiperiodic). -/
theorem forall_hillSolution_isBounded_range_iff (hQ : Continuous Q)
    (hper : Function.Periodic Q π) (lam : ℂ) :
    (∀ w, IsHillSolution Q lam w → IsBounded (range w)) ↔
      (∃ t : ℝ, |t| < 2 ∧ hillDiscriminant Q lam = t) ∨ hillMonodromy Q lam = 1 ∨
        hillMonodromy Q lam = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hn
    obtain ⟨hΔ, hM₁, hM₂⟩ := hn
    by_cases hout : ∀ t : ℝ, |t| ≤ 2 → hillDiscriminant Q lam ≠ t
    · refine (isHillSolution_hillWI Q lam).not_isBounded_range hQ hper hout (fun h0 ↦ ?_)
        (h _ (isHillSolution_hillWI Q lam))
      simpa [hillWI_zero hQ] using congrFun h0 0
    push Not at hout
    obtain ⟨t, ht, hΔt⟩ := hout
    -- `Δ(λ) = t` with `|t| = 2`, so `Δ(λ) = 2s` with `s = ±1` and `M(λ) ≠ s I`.
    obtain ⟨s, hs, hΔs, hMs⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ hillDiscriminant Q lam = 2 * s ∧
        hillMonodromy Q lam ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rcases (abs_eq (zero_le_two : (0 : ℝ) ≤ 2)).1 ((ht.lt_or_eq).resolve_left
        (fun h ↦ hΔ t h hΔt)) with rfl | rfl
      · exact ⟨1, by norm_num, by rw [hΔt]; push_cast; ring, by rwa [one_smul]⟩
      · exact ⟨-1, by norm_num, by rw [hΔt]; push_cast; ring, by rwa [neg_one_smul]⟩
    obtain ⟨w, hw, hwb⟩ := exists_hillSolution_not_isBounded_range hQ hper hs hΔs hMs
    exact hwb (h w hw)
  · rintro (⟨t, ht, hΔ⟩ | hM | hM) w hw
    · exact hw.isBounded_range_of_hillDiscriminant_eq_ofReal hQ hper ht hΔ
    · exact hw.isBounded_range_of_hillMonodromy_eq_smul hQ hper (s := 1) (by rw [hM, one_smul])
    · exact hw.isBounded_range_of_hillMonodromy_eq_smul hQ hper (s := -1)
        (by rw [hM, neg_one_smul])

end TauCeti
