/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions

import TauCeti.Analysis.SpecialFunctions.Gaussian.Laplace.Integral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences

/-!
# Growth of Weber's parabolic cylinder function on the positive half-line

For `t ≥ 0`, Weber's function `U(a, t)` is `O((1 + t)ⁿ e^{−t²/4})`, with an exponent `n` and a
constant that are locally uniform in the complex parameter `a`.

For `Re a > −½` the bound, with `n = 0`, follows from the Laplace form DLMF 12.5.1. The recurrence
DLMF 12.8.1 extends it to all `a`, each step to the left costing one power of `1 + t`.

## Main results

* `TauCeti.exists_norm_parabolicCylinderU_ofReal_le`: the bound for `U(a, t)`, `t ≥ 0`, locally
  uniform in `a`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  12.5.1, and [§12.8(i)](https://dlmf.nist.gov/12.8.i), 12.8.1.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- The bound of `TauCeti.exists_norm_parabolicCylinderU_ofReal_le` where the Laplace form
converges; here no power of `1 + t` is needed. -/
private theorem exists_norm_parabolicCylinderU_ofReal_le_of_re {a₀ : ℂ} (ha₀ : -1 / 2 < a₀.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ∀ t : ℝ, 0 ≤ t →
      ‖parabolicCylinderU a t‖ ≤ C * Real.exp (-t ^ 2 / 4) := by
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_between (show 0 < a₀.re + 1 / 2 by linarith)
  set σ₂ := a₀.re + 1 with hσ₂
  set J : ℝ → ℝ := fun σ => ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / 2) * u ^ 2 - 0 * u)
  have hΓ : ∀ᶠ a in 𝓝 a₀, ‖(Gamma (1 / 2 + a))⁻¹‖ < ‖(Gamma (1 / 2 + a₀))⁻¹‖ + 1 := by
    have hc : Continuous fun a : ℂ => ‖(Gamma (1 / 2 + a))⁻¹‖ :=
      (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  have hre : ∀ᶠ a in 𝓝 a₀, a.re + 1 / 2 ∈ Ioo σ₁ σ₂ := by
    have hc : Continuous fun a : ℂ => a.re + 1 / 2 := by fun_prop
    exact hc.continuousAt.eventually_mem (Ioo_mem_nhds hσ₁' (by rw [hσ₂]; linarith))
  have hJ (σ : ℝ) : 0 ≤ J σ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) => by
    positivity
  refine ⟨(‖(Gamma (1 / 2 + a₀))⁻¹‖ + 1) * (J σ₁ + J σ₂),
    mul_nonneg (by positivity) (add_nonneg (hJ _) (hJ _)), ?_⟩
  filter_upwards [hΓ, hre] with a hΓa hrea t ht
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  have hmono {σ : ℝ} (hσ : 0 < σ) :
      ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-(1 / 2 : ℂ).re * u ^ 2 - (t : ℂ).re * u) ≤
        J σ := by
    refine setIntegral_mono_on
      (integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (by linarith) _)
      (integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi (by norm_num) (by linarith) _)
      measurableSet_Ioi fun u (hu : 0 < u) => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := mul_nonneg ht hu.le
    norm_num
    linarith
  have hL := norm_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_le_add (b := 1 / 2)
    (s := a + 1 / 2) hb hσ₁ (by simpa using hrea.1.le) (by simpa using hrea.2.le) (t : ℂ)
  have hU : parabolicCylinderU a t = cexp (-(t : ℂ) ^ 2 / 4) * ((Gamma (1 / 2 + a))⁻¹ *
      ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2) * (u : ℂ) ^ 2 - t * u)) := by
    rw [parabolicCylinderU_eq_integral (by linarith [hrea.1]), div_eq_mul_inv, mul_assoc]
    congr 3 with u
    ring_nf
  have hE : ‖cexp (-(t : ℂ) ^ 2 / 4)‖ = Real.exp (-t ^ 2 / 4) := by
    rw [show -(t : ℂ) ^ 2 / 4 = -(1 / 4) * (t : ℂ) ^ 2 by ring, norm_cexp_neg_mul_sq,
      show (1 / 4 : ℂ).re = 1 / 4 by norm_num]
    ring_nf
  rw [hU, norm_mul, hE, norm_mul, mul_comm]
  gcongr
  exact hL.trans (add_le_add (hmono hσ₁) (hmono (by rw [hσ₂]; linarith)))

/-- **Growth of `U` on the positive half-line, locally uniformly in the parameter**: near every
`a₀` there are `C` and `n` with `‖U(a, t)‖ ≤ C (1 + t)ⁿ e^{−t²/4}` for all `t ≥ 0`. -/
theorem exists_norm_parabolicCylinderU_ofReal_le (a₀ : ℂ) :
    ∃ (C : ℝ) (n : ℕ), ∀ᶠ a in 𝓝 a₀, ∀ t : ℝ, 0 ≤ t →
      ‖parabolicCylinderU a t‖ ≤ C * (1 + t) ^ n * Real.exp (-t ^ 2 / 4) := by
  -- Induction on the number of steps of the recurrence that reach the half-plane `−½ < Re a`.
  have key (n : ℕ) : ∀ a₀ : ℂ, -1 / 2 - (n : ℝ) < a₀.re →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ∀ t : ℝ, 0 ≤ t →
        ‖parabolicCylinderU a t‖ ≤ C * (1 + t) ^ n * Real.exp (-t ^ 2 / 4) := by
    induction n with
    | zero => simpa using fun a₀ => exists_norm_parabolicCylinderU_ofReal_le_of_re (a₀ := a₀)
    | succ n ih =>
      intro a₀ ha₀
      push_cast at ha₀
      obtain ⟨C₁, hC₁, h₁⟩ := ih (a₀ + 1) (by simp; linarith)
      obtain ⟨C₂, hC₂, h₂⟩ := ih (a₀ + 2) (by simp; linarith)
      have hc (c : ℂ) : Tendsto (fun a : ℂ => a + c) (𝓝 a₀) (𝓝 (a₀ + c)) :=
        (continuous_add_const c).tendsto a₀
      have hn : ∀ᶠ a in 𝓝 a₀, ‖a + 3 / 2‖ < ‖a₀ + 3 / 2‖ + 1 :=
        (by fun_prop : Continuous fun a : ℂ => ‖a + 3 / 2‖).continuousAt.eventually_lt
          continuousAt_const (lt_add_one _)
      refine ⟨C₁ + (‖a₀ + 3 / 2‖ + 1) * C₂, by positivity, ?_⟩
      filter_upwards [(hc 1).eventually h₁, (hc 2).eventually h₂, hn] with a ha₁ ha₂ hna t ht
      set E := (1 + t) ^ n * Real.exp (-t ^ 2 / 4)
      calc ‖parabolicCylinderU a t‖
          ≤ t * ‖parabolicCylinderU (a + 1) t‖ +
              ‖a + 3 / 2‖ * ‖parabolicCylinderU (a + 2) t‖ := by
            rw [parabolicCylinderU_eq_add_two]
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht]
        _ ≤ (1 + t) * (C₁ * E) + (‖a₀ + 3 / 2‖ + 1) * (C₂ * E) := by
            have h₁ : ‖parabolicCylinderU (a + 1) t‖ ≤ C₁ * E := by
              simpa only [E, mul_assoc] using ha₁ t ht
            have h₂ : ‖parabolicCylinderU (a + 2) t‖ ≤ C₂ * E := by
              simpa only [E, mul_assoc] using ha₂ t ht
            gcongr
            linarith
        _ ≤ (1 + t) * (C₁ * E) + (1 + t) * ((‖a₀ + 3 / 2‖ + 1) * (C₂ * E)) := by
            exact add_le_add_right
              (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ht)) _
        _ = _ := by simp only [E]; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a₀.re)
  obtain ⟨C, -, hC⟩ := key n a₀ (by linarith)
  exact ⟨C, n, hC⟩

end TauCeti
