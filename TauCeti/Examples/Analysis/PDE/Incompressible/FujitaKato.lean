/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato

/-!
# Scale invariance of the Fujita–Kato smallness conditions

If `u` solves the Navier–Stokes equations, so does `u_λ(t, x) = λ u(λ² t, λ x)` for every `λ > 0`.
Its initial datum is `λ u₀(λ ·)`. This file checks that the smallness conditions of the Fujita–Kato
theorems in `TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato` are invariant under
`u₀ ↦ λ u₀(λ ·)` when `E` has dimension three.

On `L²(E; E)` with `d = finrank ℝ E`, the datum `λ u₀(λ ·)` is `λ ^ (1 - d/2)` times the normalized
dilation of `u₀` by `λ⁻¹` (`MeasureTheory.Measure.coeFn_rpow_smul_dilateLp_inv`). Since normalized
dilations scale `|·|_{\dot H^s}` by a power,
`|λ u₀(λ ·)|_{\dot H^s} = λ ^ (s + 1 - d/2) |u₀|_{\dot H^s}`
(`TauCeti.eHomogeneousSobolevNorm_rpow_smul_dilateLp`, in
`TauCeti.Analysis.Sobolev.Homogeneous.Basic`). In dimension three:

* `|u₀|_{\dot H^{1/2}}` and `‖u₀‖_{L³}` are unchanged
  (`eHomogeneousSobolevNorm_half_rpow_smul_dilateLp`, `eLpNorm_three_smul_comp_smul`), so the
  conditions `|u₀|_{\dot H^{1/2}} ≤ c ν` and `‖u₀‖₃ ≤ c ν` are dimensionally consistent;
* `|u₀|_{\dot H^1}`, the `L²` norm of `∇u₀`, is multiplied by `λ ^ (1/2)`
  (`eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`), and `‖u₀‖₂` by `λ ^ (-1/2)`;
* hence the existence time `c ν³ / ‖∇u₀‖₂⁴` for data in `H¹` becomes `T / λ²`:
  `(T / λ²) |λ u₀(λ ·)|⁴_{\dot H^1} = T |u₀|⁴_{\dot H^1}`
  (`ofReal_div_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp_pow_four`), and the condition
  `‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²` for global solutions is unchanged
  (`enorm_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`).
-/

public section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {l : ℝ}

variable (hE : finrank ℝ E = 3)
include hE

/-- **The critical seminorm is scale-invariant.** In dimension three,
`|λ u₀(λ ·)|_{\dot H^{1/2}} = |u₀|_{\dot H^{1/2}}`. -/
theorem eHomogeneousSobolevNorm_half_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
        (1 / 2) =
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
        (1 / 2) := by
  rw [eHomogeneousSobolevNorm_rpow_smul_dilateLp hl, hE]
  norm_num

/-- **The gradient norm scales by `λ ^ (1/2)`.** In dimension three,
`|λ u₀(λ ·)|_{\dot H^1} = λ ^ (1/2) |u₀|_{\dot H^1}`. -/
theorem eHomogeneousSobolevNorm_one_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀)) 1 =
      ENNReal.ofReal (l ^ (1 / 2 : ℝ)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 := by
  rw [eHomogeneousSobolevNorm_rpow_smul_dilateLp hl, hE]
  norm_num

/-- **The critical Lebesgue norm is scale-invariant.** In dimension three,
`‖λ u₀(λ ·)‖_{L³} = ‖u₀‖_{L³}` for every function `u₀`. -/
theorem eLpNorm_three_smul_comp_smul (hl : 0 < l) (u₀ : E → E) :
    eLpNorm (fun x ↦ l • u₀ (l • x)) 3 volume = eLpNorm u₀ 3 volume := by
  have h := Measure.eLpNorm_rpow_neg_smul_comp_inv_smul volume u₀ (inv_pos.2 hl) 1 3
  simp only [Real.rpow_neg_one, inv_inv, hE, ENNReal.toReal_ofNat] at h
  rw [h]
  norm_num

/-- **The existence time for data in `H¹` scales like `λ⁻²`.** In dimension three,
`(T / λ²) |λ u₀(λ ·)|⁴_{\dot H^1} = T |u₀|⁴_{\dot H^1}`, so the condition
`T |u₀|⁴_{\dot H^1} ≤ c ν³` of
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le` holds for `(T, u₀)`
exactly when it holds for `(T / λ², λ u₀(λ ·))`. -/
theorem ofReal_div_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp_pow_four (hl : 0 < l)
    (T : ℝ) (u₀ : Lp E 2 (volume : Measure E)) :
    ENNReal.ofReal (T / l ^ 2) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
        1 ^ 4 =
      ENNReal.ofReal T * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 ^ 4 := by
  have hpow : (l ^ (1 / 2 : ℝ)) ^ 4 = l ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  rw [eHomogeneousSobolevNorm_one_rpow_smul_dilateLp hE hl, mul_pow, ← mul_assoc,
    ← ENNReal.ofReal_pow (by positivity), hpow, ← ENNReal.ofReal_mul' (by positivity),
    div_mul_cancel₀ _ (by positivity)]

/-- **The smallness condition for global solutions with data in `H¹` is scale-invariant.** In
dimension three, `‖λ u₀(λ ·)‖₂ |λ u₀(λ ·)|_{\dot H^1} = ‖u₀‖₂ |u₀|_{\dot H^1}`, so the condition
`‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²` of
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le` is unchanged. -/
theorem enorm_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    ‖l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀‖ₑ *
        Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
          1 =
      ‖u₀‖ₑ * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 := by
  rw [eHomogeneousSobolevNorm_one_rpow_smul_dilateLp hE hl, eNorm_smul,
    LinearIsometryEquiv.eNorm_map, mul_mul_mul_comm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  norm_num [Real.abs_rpow_of_nonneg hl.le, abs_of_pos hl, ← Real.rpow_add hl, hE]

end TauCeti
