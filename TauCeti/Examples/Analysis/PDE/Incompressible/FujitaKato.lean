/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Scale invariance of the Fujita–Kato smallness conditions

If `u` solves the Navier–Stokes equations, so does `u_λ(t, x) = λ u(λ² t, λ x)` for every `λ > 0`.
Its initial datum is `λ u₀(λ ·)`. This file checks that the smallness conditions of the Fujita–Kato
theorems in `TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato` are invariant under
`u₀ ↦ λ u₀(λ ·)` when `E` has dimension three.

On `L²(E; E)` with `d = finrank ℝ E`, the datum `λ u₀(λ ·)` is `λ ^ (1 - d/2)` times the normalized
dilation of `u₀` by `λ⁻¹` (`ae_eq_rpow_smul_dilateLp`). Since normalized dilations scale
`|·|_{\dot H^s}` by a power, `|λ u₀(λ ·)|_{\dot H^s} = λ ^ (s + 1 - d/2) |u₀|_{\dot H^s}`
(`eHomogeneousSobolevNorm_rpow_smul_dilateLp`). In dimension three:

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

/-- `λ ^ (1 - d/2)` times the normalized dilation of `u₀` by `λ⁻¹` is the field `λ u₀(λ ·)`. -/
theorem ae_eq_rpow_smul_dilateLp (hl : 0 < l) (u₀ : Lp E 2 (volume : Measure E)) :
    ⇑(l ^ (1 - (finrank ℝ E : ℝ) / 2) •
        Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀) =ᵐ[volume] fun x ↦ l • u₀ (l • x) := by
  filter_upwards [Lp.coeFn_smul (l ^ (1 - (finrank ℝ E : ℝ) / 2))
      (Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀),
    Measure.coeFn_dilateLp (𝕜 := ℝ) (inv_pos.2 hl) u₀] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_smul, inv_inv, ENNReal.toReal_ofNat, Real.inv_rpow hl.le,
    ← Real.rpow_neg hl.le, neg_neg, ← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]

/-- The complexification of `c • D u₀`, for the normalized dilation `D` of `L²`, is `c • D` of the
complexification of `u₀`. -/
private theorem compLpₗᵢ_smul_dilateLp (hl : 0 < l) (c : ℝ) (u₀ : Lp E 2 (volume : Measure E)) :
    (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (c • Measure.dilateLp volume ℝ 2 l hl u₀) =
      (c : ℂ) • Measure.dilateLp volume ℝ 2 l hl
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) := by
  have hL (f : Lp E 2 (volume : Measure E)) :
      (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume f =
        (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp f :=
    DFunLike.congr_fun
      (LinearIsometry.toContinuousLinearMap_compLpₗᵢ 2 volume (WithLp.complexificationOfRealₗᵢ E)) f
  rw [map_smul, hL, hL, ContinuousLinearMap.compLp_dilateLp, Complex.coe_smul]
  -- The two sides now differ only in the instance path of the real scalar action on `L²` of the
  -- complexified fields: `map_smul` produces the real structure and `Complex.coe_smul` the
  -- restriction of the complex one. They agree by definition.
  rfl

/-- **Scaling of the homogeneous seminorms of a datum.** In dimension `d`,
`|λ u₀(λ ·)|_{\dot H^s} = λ ^ (s + 1 - d/2) |u₀|_{\dot H^s}` for every real `s`. -/
theorem eHomogeneousSobolevNorm_rpow_smul_dilateLp (hl : 0 < l) (u₀ : Lp E 2 (volume : Measure E))
    (s : ℝ) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀)) s =
      ENNReal.ofReal (l ^ (s + 1 - (finrank ℝ E : ℝ) / 2)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) s := by
  rw [compLpₗᵢ_smul_dilateLp, Lp.eHomogeneousSobolevNorm_smul,
    Lp.eHomogeneousSobolevNorm_dilateLp, ← mul_assoc, ← ofReal_norm,
    Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, neg_neg, ← Real.rpow_add hl]
  ring_nf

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
  have hprod : l ^ (1 - ((3 : ℕ) : ℝ) / 2) * l ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hl]
    norm_num
  rw [eHomogeneousSobolevNorm_one_rpow_smul_dilateLp hE hl, eNorm_smul,
    LinearIsometryEquiv.eNorm_map, Real.eNorm_of_nonneg (by positivity), hE, mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (by positivity), hprod, ENNReal.ofReal_one, one_mul]

end TauCeti
