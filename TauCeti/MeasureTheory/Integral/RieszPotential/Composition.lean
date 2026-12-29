/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Fourier
import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The composition formula for Riesz kernels

Let `E` be a real inner product space of finite dimension `n`. For `α, β > 0` with `α + β < n`,
the Riesz kernels compose by convolution to the Riesz kernel of order `α + β`:

`∫ ‖x - y‖ ^ (α - n) ‖y‖ ^ (β - n) dy = A(n, α + β) / (A(n, α) A(n, β)) ‖x‖ ^ (α + β - n)`,

with Landkof's constant `A(n, α) = π ^ (α - n/2) Γ((n - α)/2) / Γ(α/2)`
(`TauCeti.rieszPotentialConst`). Equivalently, the normalized kernels `A(n, α) ‖x‖ ^ (α - n)`,
whose Fourier transforms are `‖ξ‖ ^ (-α)` (`TauCeti.integral_rpow_smul_eq_integral_fourier`),
form a convolution semigroup in `α`. For potentials, the Riesz potential of order `α` of the
Riesz potential of order `β` of `f` is a constant times the Riesz potential of order `α + β`
of `f`. Taking `α = β`, it is the identity that writes the mutual energy of two measures for the
kernel of order `2α` through the potentials of order `α`.

## The argument

Landkof proves the formula by analytic continuation in `α`. Here every kernel is instead written
as an average of heat kernels `K_τ(z) = (4πτ) ^ (-n/2) exp(-‖z‖² / (4τ))`
(`TauCeti.heatKernel`): Euler's integral in the inverted variable gives

`∫₀^∞ τ ^ (α/2 - 1) K_τ(z) dτ = Γ(α/2) A(n, α) (2π) ^ (-α) ‖z‖ ^ (α - n)`

(`TauCeti.lintegral_rpow_mul_heatKernel`). By Tonelli's theorem the convolution of two such
averages is a double average of `K_τ ⋆ K_σ = K_{τ+σ}` (the semigroup law of the heat kernel), and
the beta convolution `∫∫ τ ^ (a - 1) σ ^ (b - 1) g(τ + σ) = Β(a, b) ∫ w ^ (a + b - 1) g(w)`
collapses it to the average of order `α + β`. The Gamma factors cancel against `Β(α/2, β/2)`.
Everything is computed in `ℝ≥0∞`, so no integrability needs to be checked, and the Bochner form
follows.

## Main declarations

* `TauCeti.lintegral_rpow_mul_heatKernel`: the Riesz kernel as an average of heat kernels.
* `TauCeti.lintegral_enorm_sub_rpow_mul_enorm_rpow`: the composition formula as a lower integral.
* `TauCeti.integral_rpow_mul_rpow`: the composition formula as a Bochner integral.
* `TauCeti.lintegral_enorm_sub_rpow_mul_enorm_sub_rpow`: the composition formula with the two
  kernels centred at arbitrary points.
* `TauCeti.rieszPotential_rieszPotential`: the composition of Riesz potentials,
  `I_α (I_β f) = A(n, α + β) / (A(n, α) A(n, β)) I_{α+β} f`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §1, (1.1.3), p. 45.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §1.
-/

public section

noncomputable section

open MeasureTheory Set Module Real
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant `(4π) ^ (-n/2) Γ((n - α)/2) 4 ^ ((n - α)/2)` of the heat-kernel average of the
Riesz kernel is `Γ(α/2) A(n, α) (2π) ^ (-α)`. -/
private theorem heatKernel_average_const {n : ℕ} {α : ℝ} (hα : 0 < α) :
    (4 * π) ^ (-((n : ℝ) / 2)) * Gamma (((n : ℝ) - α) / 2) * (1 / 4) ^ (-(((n : ℝ) - α) / 2)) =
      Gamma (α / 2) * rieszPotentialConst n α / (2 * π) ^ α := by
  have hΓ : Gamma (α / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  -- Write the powers of `4` and `1 / 4` as powers of `2`.
  have h4 : ∀ x : ℝ, (4 : ℝ) ^ x = 2 ^ (2 * x) := fun x ↦ by
    rw [rpow_mul two_pos.le]
    norm_num
  have h14 : ∀ x : ℝ, (1 / 4 : ℝ) ^ x = 2 ^ (-(2 * x)) := fun x ↦ by
    rw [one_div, inv_rpow (by norm_num), h4, rpow_neg two_pos.le]
  have h₁ : (4 * π) ^ (-((n : ℝ) / 2)) * (1 / 4) ^ (-(((n : ℝ) - α) / 2)) =
      2 ^ (-α) * π ^ (-((n : ℝ) / 2)) := by
    rw [mul_rpow (by norm_num) pi_pos.le, h4, h14, mul_right_comm, ← rpow_add two_pos]
    congr 2
    ring
  have h₂ : π ^ (α - (n : ℝ) / 2) / (2 * π) ^ α = 2 ^ (-α) * π ^ (-((n : ℝ) / 2)) := by
    rw [mul_rpow two_pos.le pi_pos.le, rpow_sub pi_pos, rpow_neg two_pos.le, rpow_neg pi_pos.le]
    field_simp
  calc _ = Gamma (((n : ℝ) - α) / 2) *
        ((4 * π) ^ (-((n : ℝ) / 2)) * (1 / 4) ^ (-(((n : ℝ) - α) / 2))) := by ring
    _ = Gamma (((n : ℝ) - α) / 2) * (π ^ (α - (n : ℝ) / 2) / (2 * π) ^ α) := by rw [h₁, h₂]
    _ = _ := by
      rw [rieszPotentialConst_def]
      field_simp

/-- **The Riesz kernel as an average of heat kernels.** For `0 < α < n` and every `z`,

`∫₀^∞ τ ^ (α/2 - 1) K_τ(z) dτ = Γ(α/2) A(n, α) (2π) ^ (-α) ‖z‖ ^ (α - n)`,

where `K_τ` is the heat kernel `TauCeti.heatKernel`, `n = finrank ℝ E` and `A(n, α)` is
`TauCeti.rieszPotentialConst`. Both sides are `∞` at `z = 0`. In operator language, the operator
`Γ(α/2)⁻¹ ∫₀^∞ τ ^ (α/2 - 1) e^{τΔ} dτ`, the fractional power `(-Δ) ^ (-α/2)` of the Laplacian, is
convolution with `A(n, α) (2π) ^ (-α) ‖z‖ ^ (α - n)`. -/
theorem lintegral_rpow_mul_heatKernel {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E) (z : E) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (α / 2 - 1) * heatKernel τ z) =
      ENNReal.ofReal (Gamma (α / 2) * rieszPotentialConst (finrank ℝ E) α / (2 * π) ^ α) *
        ‖z‖ₑ ^ (α - finrank ℝ E) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  set a : ℝ := (n - α) / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (α / 2 - 1) * heatKernel τ z) =
      ENNReal.ofReal ((4 * π) ^ (-(n / 2))) *
        ENNReal.ofReal (τ ^ (-(a + 1)) * exp (-(‖z‖ ^ 2 / 4 / τ))) := by
    intro τ (hτ : 0 < τ)
    rw [heatKernel_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : τ ^ (α / 2 - 1) * τ ^ (-n / 2) = τ ^ (-(a + 1)) := by
      rw [← rpow_add hτ, ha_def]
      ring_nf
    have h2 : -‖z‖ ^ 2 / (4 * τ) = -(‖z‖ ^ 2 / 4 / τ) := by
      rw [div_div, neg_div]
    rw [mul_rpow (by positivity) hτ.le, ← hn, h2, ← h1, neg_div]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_exp_neg_div_Ioi ha]
  have hz : ENNReal.ofReal (‖z‖ ^ 2 / 4) ^ (-a) =
      ENNReal.ofReal ((1 / 4) ^ (-a)) * ‖z‖ₑ ^ (α - n) := by
    have hsq : ENNReal.ofReal (‖z‖ ^ 2 / 4) = ENNReal.ofReal (1 / 4) * ‖z‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z),
        ← ENNReal.ofReal_mul (by norm_num), one_div_mul_eq_div]
    rw [hsq, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by finiteness),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.rpow_mul]
    congr 2
    rw [ha_def]
    ring
  rw [hz, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Gamma_pos_of_pos ha).le)]
  congr 2
  exact heatKernel_average_const hα

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The constants of the heat-kernel averages of three Riesz kernels and the beta integral
combine to the constant of the composition formula. -/
private theorem composition_const {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαn : α < n) (hβn : β < n) :
    Gamma (α / 2) * rieszPotentialConst n α / (2 * π) ^ α *
        (Gamma (β / 2) * rieszPotentialConst n β / (2 * π) ^ β) *
        (rieszPotentialConst n (α + β) / (rieszPotentialConst n α * rieszPotentialConst n β)) =
      ProbabilityTheory.beta (α / 2) (β / 2) *
        (Gamma ((α + β) / 2) * rieszPotentialConst n (α + β) / (2 * π) ^ (α + β)) := by
  have hAα := (rieszPotentialConst_pos hα hαn).ne'
  have hAβ := (rieszPotentialConst_pos hβ hβn).ne'
  have hΓ : Gamma ((α + β) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  rw [ProbabilityTheory.beta, ← add_div, rpow_add (by positivity)]
  field_simp

/-- **Heat-kernel averages compose.** Writing two kernels as averages
`∫₀^∞ τ ^ (a - 1) K_τ dτ` and `∫₀^∞ σ ^ (b - 1) K_σ dσ` of heat kernels, their convolution is
`Β(a, b) ∫₀^∞ w ^ (a + b - 1) K_w dw`: Tonelli's theorem, the semigroup law `K_τ ⋆ K_σ = K_{τ+σ}`
and the beta convolution of the two powers. -/
private theorem lintegral_mul_lintegral_rpow_mul_heatKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : E) :
    ∫⁻ y, (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1) * heatKernel τ (x - y))) *
        ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (b - 1) * heatKernel σ y) =
      ENNReal.ofReal (ProbabilityTheory.beta a b) *
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a + b - 1) * heatKernel w x) := by
  set G : E → ℝ → ℝ → ℝ≥0∞ := fun y τ σ ↦
    ENNReal.ofReal (τ ^ (a - 1) * heatKernel τ (x - y)) *
      ENNReal.ofReal (σ ^ (b - 1) * heatKernel σ y) with hG
  have hGm : Measurable fun p : (E × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2 := by
    simp only [hG, heatKernel_apply]
    fun_prop
  -- For fixed `τ, σ > 0`, the space integral is the semigroup law.
  have hspace : ∀ τ ∈ Ioi (0 : ℝ), ∀ σ ∈ Ioi (0 : ℝ), ∫⁻ y, G y τ σ =
      ENNReal.ofReal (τ ^ (a - 1)) * ENNReal.ofReal (σ ^ (b - 1)) *
        ENNReal.ofReal (heatKernel (τ + σ) x) := by
    intro τ (hτ : 0 < τ) σ (hσ : 0 < σ)
    rw [add_comm τ σ, ← lintegral_heatKernel_mul_heatKernel_sub hσ hτ x,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun y ↦ ?_
    simp only [hG]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  have hmτ : ∀ y : E, Measurable fun τ : ℝ ↦
      ENNReal.ofReal (τ ^ (a - 1) * heatKernel τ (x - y)) := fun y ↦ by
    simp only [heatKernel_apply]
    fun_prop
  have hmσ : ∀ y : E, Measurable fun σ : ℝ ↦ ENNReal.ofReal (σ ^ (b - 1) * heatKernel σ y) :=
    fun y ↦ by
      simp only [heatKernel_apply]
      fun_prop
  calc _ = ∫⁻ y, ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ), G y τ σ :=
        lintegral_congr fun y ↦
          (lintegral_lintegral_mul (hmτ y).aemeasurable (hmσ y).aemeasurable).symm
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ y, ∫⁻ σ in Ioi (0 : ℝ), G y τ σ :=
        lintegral_lintegral_swap hGm.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ), ∫⁻ y, G y τ σ :=
        lintegral_congr fun τ ↦ lintegral_lintegral_swap
          (hGm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1)) *
          ENNReal.ofReal (σ ^ (b - 1)) * ENNReal.ofReal (heatKernel (τ + σ) x) :=
        setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦
          setLIntegral_congr_fun measurableSet_Ioi (hspace τ hτ)
    _ = _ := by
        rw [lintegral_rpow_mul_rpow_mul_add ha hb (g := fun w ↦ ENNReal.ofReal (heatKernel w x))
          (by simp only [heatKernel_apply]; fun_prop)]
        refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]

/-- **The composition formula for Riesz kernels**, as a lower integral ([L, (1.1.3)], p. 45):
for `α, β > 0` with `α + β < n` and every `x`,

`∫ ‖x - y‖ ^ (α - n) ‖y‖ ^ (β - n) dy = A(n, α + β) / (A(n, α) A(n, β)) ‖x‖ ^ (α + β - n)`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. Both sides are `∞` at
`x = 0`. -/
theorem lintegral_enorm_sub_rpow_mul_enorm_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) (x : E) :
    ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖y‖ₑ ^ (β - finrank ℝ E) =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β)) *
        ‖x‖ₑ ^ (α + β - finrank ℝ E) := by
  set n := finrank ℝ E
  have hαn : α < n := by linarith
  have hβn : β < n := by linarith
  set c : ℝ → ℝ := fun γ ↦ Gamma (γ / 2) * rieszPotentialConst n γ / (2 * π) ^ γ
  have hcpos : ∀ γ : ℝ, 0 < γ → γ < n → 0 < c γ := fun γ hγ hγn ↦
    div_pos (mul_pos (Gamma_pos_of_pos (by linarith)) (rieszPotentialConst_pos hγ hγn))
      (by positivity)
  -- Write both kernels, and then their convolution, as heat-kernel averages.
  have key : ENNReal.ofReal (c α) * ENNReal.ofReal (c β) *
      ∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (β - n) =
        ENNReal.ofReal (ProbabilityTheory.beta (α / 2) (β / 2)) *
          (ENNReal.ofReal (c (α + β)) * ‖x‖ₑ ^ (α + β - n)) := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    calc _ = ∫⁻ y, (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (α / 2 - 1) * heatKernel τ (x - y))) *
            ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (β / 2 - 1) * heatKernel σ y) := by
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_rpow_mul_heatKernel hα hαn, lintegral_rpow_mul_heatKernel hβ hβn]
          ring
      _ = _ := by
          rw [lintegral_mul_lintegral_rpow_mul_heatKernel (half_pos hα) (half_pos hβ), ← add_div,
            lintegral_rpow_mul_heatKernel (add_pos hα hβ) hαβ]
  -- Cancel the constants of the first two averages.
  have hD0 : ENNReal.ofReal (c α) * ENNReal.ofReal (c β) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (hcpos α hα hαn)).ne'
      (ENNReal.ofReal_pos.2 (hcpos β hβ hβn)).ne'
  refine (ENNReal.mul_right_inj hD0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 ?_
  rw [key, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (ProbabilityTheory.beta_pos (half_pos hα) (half_pos hβ)).le,
    ← ENNReal.ofReal_mul (hcpos α hα hαn).le,
    ← ENNReal.ofReal_mul (mul_pos (hcpos α hα hαn) (hcpos β hβ hβn)).le]
  congr 2
  exact (composition_const hα hβ hαn hβn).symm

/-- **The composition formula for Riesz kernels with two centres**: for `α, β > 0` with
`α + β < n` and all `x, y`,

`∫ ‖z - x‖ ^ (α - n) ‖z - y‖ ^ (β - n) dz = A(n, α + β) / (A(n, α) A(n, β)) ‖x - y‖ ^ (α + β - n)`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. This is the form in
which the formula enters double integrals against measures, such as mutual energies. Both sides
are `∞` when `x = y`. -/
theorem lintegral_enorm_sub_rpow_mul_enorm_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) (x y : E) :
    ∫⁻ z, ‖z - x‖ₑ ^ (α - finrank ℝ E) * ‖z - y‖ₑ ^ (β - finrank ℝ E) =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β)) *
        ‖x - y‖ₑ ^ (α + β - finrank ℝ E) := by
  -- Translate by `y` to centre the second kernel at the origin.
  rw [← lintegral_enorm_sub_rpow_mul_enorm_rpow hα hβ hαβ (x - y),
    ← lintegral_add_right_eq_self
      (fun z ↦ ‖z - x‖ₑ ^ (α - finrank ℝ E) * ‖z - y‖ₑ ^ (β - finrank ℝ E)) y]
  refine lintegral_congr fun w ↦ ?_
  rw [add_sub_cancel_right, ← eNorm_neg (w + y - x), neg_sub, sub_add_eq_sub_sub_swap]

/-- **The composition formula for Riesz kernels** ([L, (1.1.3)], p. 45): for `α, β > 0` with
`α + β < n` and every `x`,

`∫ ‖x - y‖ ^ (α - n) ‖y‖ ^ (β - n) dy = A(n, α + β) / (A(n, α) A(n, β)) ‖x‖ ^ (α + β - n)`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. At `x = 0` both sides
vanish: the integrand is not integrable, and `0 ^ (α + β - n) = 0` on the right. -/
theorem integral_rpow_mul_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) (x : E) :
    ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) * ‖y‖ ^ (β - finrank ℝ E) =
      rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β) *
        ‖x‖ ^ (α + β - finrank ℝ E) := by
  set n := finrank ℝ E with hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [← hn]; exact_mod_cast (add_pos hα hβ).trans hαβ)
  set C : ℝ := rieszPotentialConst n (α + β) /
    (rieszPotentialConst n α * rieszPotentialConst n β) with hC
  have hCpos : 0 < C := div_pos (rieszPotentialConst_pos (add_pos hα hβ) hαβ)
    (mul_pos (rieszPotentialConst_pos hα (by linarith)) (rieszPotentialConst_pos hβ (by linarith)))
  have hae : (fun y : E ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n) * ‖y‖ ^ (β - n))) =ᵐ[volume]
      fun y ↦ ‖x - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (β - n) := by
    filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume 0] with y hyx hy0
    rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)),
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy0)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ by positivity) (by fun_prop),
    lintegral_congr_ae hae, lintegral_enorm_sub_rpow_mul_enorm_rpow hα hβ hαβ x, ← hC]
  have hp : α + β - n < 0 := sub_neg.2 hαβ
  rcases eq_or_ne x 0 with rfl | hx
  · rw [eNorm_zero, ENNReal.zero_rpow_of_neg hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne',
      ENNReal.toReal_top, norm_zero, zero_rpow hp.ne, mul_zero]
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCpos.le, ENNReal.toReal_ofReal (by positivity)]

/-- **The composition of Riesz potentials** ([L, (1.1.3)], p. 45): for `α, β > 0` with
`α + β < n`, the Riesz potential of order `α`, with respect to Lebesgue measure, of the Riesz
potential `I_β f` of order `β` with respect to an s-finite measure `μ` is
`A(n, α + β) / (A(n, α) A(n, β))` times `I_{α+β} f`, where `n = finrank ℝ E` and `A(n, α)` is
`TauCeti.rieszPotentialConst`. For `f = 1` this expresses the potential of order `α + β` of a
measure through the potential of order `β`. -/
theorem rieszPotential_rieszPotential {F : Type*} [ENorm F] {μ : Measure E} [SFinite μ]
    {f : E → F} (hf : AEMeasurable (fun z ↦ ‖f z‖ₑ) μ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) (x : E) :
    rieszPotential volume α (rieszPotential μ β f) x =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β)) *
        rieszPotential μ (α + β) f x := by
  set n := finrank ℝ E with hn
  set C : ℝ := rieszPotentialConst n (α + β) /
    (rieszPotentialConst n α * rieszPotentialConst n β)
  have hm : Measurable fun p : E × E ↦ ‖x - p.1‖ₑ ^ (α - n) * ‖p.1 - p.2‖ₑ ^ (β - n) := by
    fun_prop
  simp only [rieszPotential_def, eNorm_eq_self, ← hn]
  calc ∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ∫⁻ z, ‖y - z‖ₑ ^ (β - n) * ‖f z‖ₑ ∂μ
      = ∫⁻ y, ∫⁻ z, ‖x - y‖ₑ ^ (α - n) * ‖y - z‖ₑ ^ (β - n) * ‖f z‖ₑ ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        have h : AEMeasurable (fun z ↦ ‖y - z‖ₑ ^ (β - n) * ‖f z‖ₑ) μ := by fun_prop
        rw [← lintegral_const_mul'' _ h]
        simp only [mul_assoc]
    _ = ∫⁻ z, (∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ‖y - z‖ₑ ^ (β - n) * ‖f z‖ₑ) ∂μ :=
        lintegral_lintegral_swap (hm.aemeasurable.mul hf.comp_snd)
    _ = ∫⁻ z, ENNReal.ofReal C * ‖x - z‖ₑ ^ (α + β - n) * ‖f z‖ₑ ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        have h : Measurable fun y ↦ ‖x - y‖ₑ ^ (α - n) * ‖y - z‖ₑ ^ (β - n) := by fun_prop
        -- Translate by `z` to centre the second kernel at the origin.
        have ht : ∫⁻ y, ‖x - y‖ₑ ^ (α - n) * ‖y - z‖ₑ ^ (β - n) =
            ∫⁻ y, ‖x - z - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (β - n) := by
          rw [← lintegral_sub_right_eq_self (fun y ↦ ‖x - z - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (β - n)) z]
          simp only [sub_sub_sub_cancel_right]
        rw [lintegral_mul_const _ h, ht, lintegral_enorm_sub_rpow_mul_enorm_rpow hα hβ hαβ (x - z)]
    _ = _ := by
        have h : AEMeasurable (fun z ↦ ‖x - z‖ₑ ^ (α + β - n) * ‖f z‖ₑ) μ := by fun_prop
        rw [← lintegral_const_mul'' _ h]
        simp only [mul_assoc]

end TauCeti
