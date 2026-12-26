/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.CentralTripleZero

/-!
# Goldfeld's degree-four completion

For `d : ℕ`, a scale `M : ℝ` and functions `Ψ G : ℂ → ℂ`, Goldfeld's completion is the
pointwise product

`F(s) = d^(s - 1) M^s Γ(s)² Ψ(s) G(s)`.

In Goldfeld's effective lower bound for the class number of an imaginary quadratic field of
discriminant `-d`, in Oesterlé's form, `Ψ` is a fixed auxiliary Dirichlet series and `G` an
Euler product depending on the field; the product `Ψ G` is typically `L(E, s) L(E ⊗ χ, s)` for
an elliptic curve `E` and the quadratic character `χ` of the field. The expression is only
required to agree with an entire function on a right half-plane, and that entire function,
symmetric under `s ↦ 2 - s` and with a zero of order at least three at `s = 1`, is the input of
the analytic argument. Its vertical line integrals against `(s - 1)⁻³` vanish
(`TauCeti.integral_goldfeldCompletion_div_sub_one_pow_three_eq_zero`).

## Main definitions

* `TauCeti.goldfeldCompletion d M Ψ G`: the function `s ↦ d^(s - 1) M^s Γ(s)² Ψ(s) G(s)`.

## Main results

* `TauCeti.goldfeldCompletion_one`, `TauCeti.goldfeldCompletion_two`: the values `M Ψ(1) G(1)`
  and `d M² Ψ(2) G(2)` at `s = 1` and `s = 2`.
* `TauCeti.goldfeldCompletion_congr`: the completion at `s` depends only on `Ψ(s) G(s)`.
* `TauCeti.goldfeldCompletion_eq_mul_div`: with `Ψ G = L L_χ` and `M = √(N N_χ)/(4π² d)` the
  completion is `Λ(s) Λ_χ(s) / d`, where `Λ(s) = N^(s/2) (2π)^(-s) Γ(s) L(s)` and likewise for
  `L_χ`.
* `TauCeti.analyticOrderAt_goldfeldCompletion`: for `d > 0` and `M ≠ 0` the completion has the
  same order at `1` as `Ψ G`.
* `TauCeti.integral_goldfeldCompletion_div_sub_one_pow_three_eq_zero`: Oesterlé's identity: if an
  entire, even, suitably bounded `F` with a zero of order at least three at `1` agrees with the
  completion on `Re s > 3/2`, then `∫ F(σ + iy) / (σ + iy - 1)³ dy = 0` for the completion on
  every line `Re s = σ > 3/2`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3, condition C3, p. 314, identity
  (3.1.1), p. 314, and §4.2, p. 320.
* D. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and
  Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 624–663.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

/-- **Goldfeld's degree-four completion** `s ↦ d^(s - 1) M^s Γ(s)² Ψ(s) G(s)`, centred at
`s = 1`. It is a pointwise expression on all of `ℂ`; the entire continuation that Goldfeld's
method uses is separate data agreeing with it on a right half-plane. -/
def goldfeldCompletion (d : ℕ) (M : ℝ) (Ψ G : ℂ → ℂ) : ℂ → ℂ :=
  fun s ↦ (d : ℂ) ^ (s - 1) * (M : ℂ) ^ s * Gamma s ^ 2 * Ψ s * G s

variable {d : ℕ} {M : ℝ} {Ψ G : ℂ → ℂ}

/-- The defining formula of Goldfeld's completion. -/
theorem goldfeldCompletion_apply (d : ℕ) (M : ℝ) (Ψ G : ℂ → ℂ) (s : ℂ) :
    goldfeldCompletion d M Ψ G s =
      (d : ℂ) ^ (s - 1) * (M : ℂ) ^ s * Gamma s ^ 2 * Ψ s * G s := by
  rfl

/-- At the centre `s = 1` the completion is `M Ψ(1) G(1)`, also for `d = 0`. -/
@[simp]
theorem goldfeldCompletion_one : goldfeldCompletion d M Ψ G 1 = M * Ψ 1 * G 1 := by
  simp [goldfeldCompletion_apply]

/-- At `s = 2` the completion is `d M² Ψ(2) G(2)`. -/
@[simp]
theorem goldfeldCompletion_two : goldfeldCompletion d M Ψ G 2 = d * M ^ 2 * Ψ 2 * G 2 := by
  have h : (2 : ℂ) - 1 = 1 := by norm_num
  simp [goldfeldCompletion_apply, h]

/-- The completion at `s` depends on `Ψ` and `G` only through the product `Ψ(s) G(s)`. -/
theorem goldfeldCompletion_congr {Ψ' G' : ℂ → ℂ} {s : ℂ} (h : Ψ s * G s = Ψ' s * G' s) :
    goldfeldCompletion d M Ψ G s = goldfeldCompletion d M Ψ' G' s := by
  simp only [goldfeldCompletion_apply, mul_assoc, h]

/-- **The completion as a product of completed `L`-functions.** If `Ψ(s) G(s) = L(s) L_χ(s)`
and `M = √(N N_χ) / (4π² d)` with `N, N_χ ≥ 0`, then the completion at `s` is
`Λ(s) Λ_χ(s) / d`, where `Λ(s) = N^(s/2) (2π)^(-s) Γ(s) L(s)` and
`Λ_χ(s) = N_χ^(s/2) (2π)^(-s) Γ(s) L_χ(s)`. The factor `1 / d` is part of the identity. -/
theorem goldfeldCompletion_eq_mul_div {N Nχ : ℝ} (hN : 0 ≤ N) (hNχ : 0 ≤ Nχ)
    {L Lχ : ℂ → ℂ} {s : ℂ} (h : Ψ s * G s = L s * Lχ s) :
    goldfeldCompletion d (√(N * Nχ) / (4 * π ^ 2 * d)) Ψ G s =
      (N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s * L s *
        ((Nχ : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s * Lχ s) / d := by
  rw [goldfeldCompletion_congr (Ψ' := L) (G' := Lχ) h, goldfeldCompletion_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [zero_cpow hs]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdπ : ((2 * π : ℝ) : ℂ) ^ s ≠ 0 := by
    simp [cpow_eq_zero_iff, Real.pi_ne_zero]
  have hds : (d : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hd']
  -- Split `M^s` into `(N N_χ)^(s/2) (2π)^(-s) (2π)^(-s) d^(-s)`.
  have hM : (((√(N * Nχ) / (4 * π ^ 2 * d) : ℝ)) : ℂ) ^ s =
      (N : ℂ) ^ (s / 2) * (Nχ : ℂ) ^ (s / 2) /
        (((2 * π : ℝ) : ℂ) ^ s * ((2 * π : ℝ) : ℂ) ^ s * (d : ℂ) ^ s) := by
    have hmul (a b : ℝ) (ha : 0 ≤ a) (z : ℂ) :
        ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
      rw [ofReal_mul, ofReal_mul_cpow ha]
    have hsqrt : ((√(N * Nχ) : ℝ) : ℂ) ^ s = (N : ℂ) ^ (s / 2) * (Nχ : ℂ) ^ (s / 2) := by
      have hs2 : ((1 / 2 : ℝ) : ℂ) * s = s / 2 := by push_cast; ring
      rw [Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg (mul_nonneg hN hNχ), hs2, hmul _ _ hN]
    have h4 : √(N * Nχ) / (4 * π ^ 2 * d) = √(N * Nχ) / ((2 * π) * (2 * π) * d) := by ring
    rw [h4]
    simp (disch := positivity) only [ofReal_div, div_cpow_ofReal_nonneg, hsqrt, hmul,
      ofReal_natCast]
  rw [hM, cpow_sub _ _ hd', cpow_one, cpow_neg]
  push_cast at hdπ ⊢
  field_simp

/-- For `d > 0` and `M ≠ 0` the factor `d^(s - 1) M^s Γ(s)²` is analytic at `1`, with value
`M ≠ 0` there. -/
private theorem analyticAt_gammaFactor (hd : 0 < d) (hM : M ≠ 0) :
    AnalyticAt ℂ (fun s : ℂ ↦ (d : ℂ) ^ (s - 1) * (M : ℂ) ^ s * Gamma s ^ 2) 1 := by
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (d : ℂ) ^ (s - 1) * (M : ℂ) ^ s) := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
    exact ((differentiable_id.sub_const 1).const_cpow (.inl hd')).mul
      (differentiable_id.const_cpow (.inl hM'))
  have hGamma : AnalyticAt ℂ Gamma 1 := Complex.analyticAt_Gamma fun n hn ↦ by
    have := congrArg Complex.re hn
    simp at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  exact (hpow.analyticAt 1).mul (hGamma.pow 2)

/-- **The order at the centre.** For `d > 0` and `M ≠ 0` the completion has the same order of
vanishing at `1` as `Ψ G` (possibly `⊤`, and `0` when `Ψ G` is not analytic at `1`): the
remaining factor `d^(s - 1) M^s Γ(s)²` is analytic and nonzero at `1`. -/
theorem analyticOrderAt_goldfeldCompletion (hd : 0 < d) (hM : M ≠ 0) :
    analyticOrderAt (goldfeldCompletion d M Ψ G) 1 = analyticOrderAt (Ψ * G) 1 := by
  have heq : goldfeldCompletion d M Ψ G =
      fun s : ℂ ↦ (d : ℂ) ^ (s - 1) * (M : ℂ) ^ s * Gamma s ^ 2 * (Ψ * G) s := by
    funext s
    simp only [goldfeldCompletion_apply, Pi.mul_apply, mul_assoc]
  rw [heq, (analyticAt_gammaFactor hd hM).analyticOrderAt_fun_mul_of_ne_zero
    (by simpa using hM)]

/-- **Oesterlé's identity `J = 0`.** Let `F` be entire, with `F(2 - s) = F(s)`, with a zero of
order at least three at `s = 1`, bounded on the part `|Im s| ≥ 1` of the closed strip between the
lines `Re s = 1` and `Re s = σ`, and agreeing with Goldfeld's completion on `Re s > 3/2`. Then
for `σ > 3/2` the vertical integral of the completion against `(s - 1)⁻³` vanishes:
`∫_ℝ F_{d,M,Ψ,G}(σ + iy) / (σ + iy - 1)³ dy = 0`. -/
theorem integral_goldfeldCompletion_div_sub_one_pow_three_eq_zero {F : ℂ → ℂ} {σ : ℝ}
    (hσ : 3 / 2 < σ) (hF : Differentiable ℂ F)
    (hFG : ∀ s : ℂ, 3 / 2 < s.re → F s = goldfeldCompletion d M Ψ G s)
    (hrefl : ∀ s, F (2 - s) = F s) (horder : 3 ≤ analyticOrderAt F 1)
    (hbdd : ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Set.uIcc 1 σ → 1 ≤ |s.im| → ‖F s‖ ≤ C) :
    ∫ y : ℝ, goldfeldCompletion d M Ψ G (σ + y * I) / (σ + y * I - 1) ^ 3 = 0 := by
  rw [← Contour.integral_vertical_div_sub_one_pow_three_eq_zero hF hrefl horder σ hbdd]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hFG _ (by simpa using hσ)]

end TauCeti
