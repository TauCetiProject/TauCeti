/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.BetaTransform
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Values
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Barnes' integral of the Ferrers function

For `Re σ > −1`, `Re μ > −1` and every complex `ν` (DLMF 14.17.5),

`∫₀¹ x^σ (1 − x²)^{μ/2} ferrersP ν (−μ) x dx =
  Γ(σ/2 + 1/2) Γ(σ/2 + 1) / (2^{μ+1} Γ(σ/2 − ν/2 + μ/2 + 1) Γ(σ/2 + ν/2 + μ/2 + 3/2))`.

The quadratic transformation DLMF 15.8.18 writes the Ferrers function on `(0, 1)` as a power of
`1 − x²` times a regularized Gauss function `𝐅` of `1 − x²`. The substitution `u = 1 − x²` then
turns the integral into the fractional integral of `𝐅` at the unit argument
(`Complex.integral_regularizedGaussHypergeometric_mul_cpow_mul_one_sub_cpow`).

## Main results

* `Complex.ferrersP_eq_mul_regularizedGaussHypergeometric_one_sub_sq`: the quadratic form of
  `ferrersP ν μ` on `(0, 1)`, for all `ν` and `μ`.
* `Complex.integral_cpow_mul_ferrersP`: DLMF 14.17.5.

## References

* NIST *Digital Library of Mathematical Functions*, 14.17.5 and 15.8.18,
  <https://dlmf.nist.gov/14.17.E5>.

The proof is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Legendre/Integrals/FerrersBarnes.lean`.
-/

public section

open Set

namespace Complex

/-- The case of `ferrersP_eq_mul_regularizedGaussHypergeometric_one_sub_sq` in which `Γ(1 - μ)` is
finite. -/
private theorem ferrersP_eq_one_sub_sq_aux (ν : ℂ) {μ : ℂ} (hμ : ∀ k : ℕ, 1 - μ ≠ -k) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ferrersP ν μ x = 2 ^ μ * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric ((ν + 1 - μ) / 2) ((-ν - μ) / 2) (1 - μ)
        (1 - (x : ℂ) ^ 2) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  have hsub : (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have hz : 1 - (x : ℂ) ∈ slitPlane := hsub ▸ ofReal_mem_slitPlane.2 (sub_pos.2 hx₁)
  have hq := ordinaryHypergeometric_four_mul_mul_one_sub (a := (ν + 1 - μ) / 2)
    (b := (-ν - μ) / 2) (fun k hk => hμ k (by linear_combination hk)) (x := (1 - x) / 2)
    (by nlinarith) (by linarith)
  rw [show (ν + 1 - μ) / 2 + (-ν - μ) / 2 + 1 / 2 = 1 - μ by ring, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero, show 4 * (((1 - x) / 2 : ℝ) : ℂ) * (1 - ((1 - x) / 2 : ℝ)) =
      1 - (x : ℂ) ^ 2 by push_cast; ring] at hq
  have hn₁ : ‖1 - (x : ℂ) ^ 2‖ < 1 := by
    rw [show 1 - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hn₂ : ‖(((1 - x) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (by linarith)]
    linarith
  rw [← gaussHypergeometric_eq_ordinaryHypergeometric _ _ hμ hn₁,
    ← gaussHypergeometric_eq_ordinaryHypergeometric _ _ hμ hn₂, gaussHypergeometric_def,
    gaussHypergeometric_def] at hq
  rw [ferrersP_eq_mul_regularizedGaussHypergeometric ν μ hz,
    one_sub_sq_cpow hz (by exact_mod_cast ofReal_mem_slitPlane.2 (by linarith : 0 < 1 + x)),
    mul_left_cancel₀ (Gamma_ne_zero hμ) hq]
  push_cast
  ring

/-- **A quadratic form of the Ferrers function** (DLMF 14.3.1 with 15.8.18). For `0 < x < 1` and
all complex `ν`, `μ`,
`ferrersP ν μ x = 2^μ (1 − x²)^{−μ/2} 𝐅((ν + 1 − μ)/2, (−ν − μ)/2; 1 − μ; 1 − x²)`. -/
theorem ferrersP_eq_mul_regularizedGaussHypergeometric_one_sub_sq (ν μ : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ferrersP ν μ x = 2 ^ μ * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric ((ν + 1 - μ) / 2) ((-ν - μ) / 2) (1 - μ)
        (1 - (x : ℂ) ^ 2) := by
  -- Both sides are continuous in `μ`, and the poles of `Γ(1 - μ)` are countably many.
  have hdense : Dense {μ : ℂ | ∀ k : ℕ, 1 - μ ≠ -k} := by
    convert (countable_range fun k : ℕ => (1 + k : ℂ)).dense_compl ℝ using 1
    ext μ
    simp only [mem_ofPred_eq, mem_compl_iff, mem_range, not_exists]
    exact forall_congr' fun k => not_congr
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have h₁ : 1 - (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≠ 0)
  have hx' : (x : ℂ) ≠ 1 := by exact_mod_cast hx.2.ne
  refine congrFun (Continuous.ext_on hdense (differentiable_ferrersP_order ν hx').continuous
    (g := fun μ => 2 ^ μ * (1 - (x : ℂ) ^ 2) ^ (-μ / 2) * regularizedGaussHypergeometric
      ((ν + 1 - μ) / 2) ((-ν - μ) / 2) (1 - μ) (1 - (x : ℂ) ^ 2)) ?_
    fun μ hμ => ferrersP_eq_one_sub_sq_aux ν hμ hx) μ
  refine (Continuous.mul ?_ ?_).mul (Differentiable.regularizedGaussHypergeometric
    (by fun_prop) (by fun_prop) (by fun_prop) _).continuous
  · exact continuous_id.const_cpow (.inl two_ne_zero)
  · exact Continuous.const_cpow (by fun_prop) (.inl h₁)

/-- The substitution `u = 1 - x²` in the Beta-weighted integral of the Gauss function. -/
private theorem integral_cpow_mul_one_sub_sq_cpow_mul (σ μ : ℂ) (g : ℂ → ℂ) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ σ * (1 - (x : ℂ) ^ 2) ^ μ * g (1 - (x : ℂ) ^ 2) =
      1 / 2 * ∫ u in (0 : ℝ)..1, g u * (u : ℂ) ^ μ * (1 - (u : ℂ)) ^ ((σ - 1) / 2) := by
  let f (y : ℝ) : ℂ := g y * (y : ℂ) ^ μ * (1 - (y : ℂ)) ^ ((σ - 1) / 2)
  have hsq := TauCeti.intervalIntegral.integral_two_mul_smul_comp_sq le_rfl zero_le_one
    fun y => f (1 - y)
  rw [zero_pow two_ne_zero, one_pow, intervalIntegral.integral_comp_sub_left f 1, sub_self,
    sub_zero] at hsq
  rw [← hsq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
  have hp : (x : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ ((σ - 1) / 2) = (x : ℂ) ^ σ := by
    rw [ofReal_mul_ofReal_sq_cpow hx.1, show 2 * ((σ - 1) / 2) + 1 = σ by ring]
  simp only [f, real_smul, ← hp]
  push_cast
  rw [sub_sub_cancel]
  ring

/-- **Barnes' integral of the Ferrers function** (DLMF 14.17.5). For `Re σ > −1`, `Re μ > −1` and
every `ν`, `∫₀¹ x^σ (1 − x²)^{μ/2} ferrersP ν (−μ) x dx` is
`Γ(σ/2 + 1/2) Γ(σ/2 + 1) / (2^{μ+1} Γ(σ/2 − ν/2 + μ/2 + 1) Γ(σ/2 + ν/2 + μ/2 + 3/2))`. -/
theorem integral_cpow_mul_ferrersP (ν : ℂ) {μ σ : ℂ} (hσ : -1 < σ.re) (hμ : -1 < μ.re) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ σ * ((1 - x ^ 2 : ℝ) : ℂ) ^ (μ / 2) * ferrersP ν (-μ) x =
      Gamma (σ / 2 + 1 / 2) * Gamma (σ / 2 + 1) * (2 ^ (μ + 1))⁻¹ *
        (Gamma (σ / 2 - ν / 2 + μ / 2 + 1))⁻¹ * (Gamma (σ / 2 + ν / 2 + μ / 2 + 3 / 2))⁻¹ := by
  have hp : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ σ * ((1 - x ^ 2 : ℝ) : ℂ) ^ (μ / 2) * ferrersP ν (-μ) x =
      2 ^ (-μ) * ∫ x in (0 : ℝ)..1, (x : ℂ) ^ σ * (1 - (x : ℂ) ^ 2) ^ μ *
        regularizedGaussHypergeometric ((ν + 1 + μ) / 2) ((-ν + μ) / 2) (μ + 1)
          (1 - (x : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    have hx₀ : 1 - (x : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≠ 0)
    have hpow := cpow_add (μ / 2) (μ / 2) hx₀
    rw [add_halves] at hpow
    simp only [ferrersP_eq_mul_regularizedGaussHypergeometric_one_sub_sq ν (-μ) hx, neg_neg,
      sub_neg_eq_add, add_comm 1 μ, hpow]
    push_cast
    ring
  have hF := integral_regularizedGaussHypergeometric_mul_cpow_mul_one_sub_cpow
    (a := (ν + 1 + μ) / 2) (b := (-ν + μ) / 2) (c := μ + 1 + (σ / 2 + 1 / 2)) (d := μ + 1)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
  rw [show μ + 1 + (σ / 2 + 1 / 2) - (μ + 1) = σ / 2 + 1 / 2 by ring,
    show μ + 1 + (σ / 2 + 1 / 2) - (ν + 1 + μ) / 2 - (-ν + μ) / 2 = σ / 2 + 1 by ring,
    show μ + 1 + (σ / 2 + 1 / 2) - (ν + 1 + μ) / 2 = σ / 2 - ν / 2 + μ / 2 + 1 by ring,
    show μ + 1 + (σ / 2 + 1 / 2) - (-ν + μ) / 2 = σ / 2 + ν / 2 + μ / 2 + 3 / 2 by ring,
    add_sub_cancel_right, show σ / 2 + 1 / 2 - 1 = (σ - 1) / 2 by ring] at hF
  rw [hp, integral_cpow_mul_one_sub_sq_cpow_mul, hF, cpow_neg, cpow_add _ _ two_ne_zero, cpow_one]
  ring

end Complex
