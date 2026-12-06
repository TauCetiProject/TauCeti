/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.RieszThorin
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Complexify

/-!
# The Riesz–Thorin theorem for real operators on `ℝⁿ`-valued Lebesgue spaces

Let `S₀ : L²(μ; ℝⁿ) → L²(ν; ℝᵐ)` and `S₁ : Lʳ(μ; ℝⁿ) → Lˢ(ν; ℝᵐ)` be bounded real-linear
operators that agree on common elements, with norms at most `M₀` and `M₁`. For `0 < θ < 1` put

`1 / p = (1 - θ) / 2 + θ / r` and `1 / q = (1 - θ) / 2 + θ / s`,

which are finite exponents.

This file proves that `‖S₀ f‖_q ≤ M₀ ^ (1 - θ) (2 M₁) ^ θ ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`
(`TauCeti.eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm`).

The Riesz–Thorin theorem (`TauCeti.CompatibleCouple.lebesgueMap`) is a statement about complex
scalars; for real operators it holds in general only up to a factor `2`. The factor appears here
only at the endpoint `(r, s)`, raised to the power `θ`: at the endpoint `(2, 2)` the passage to
complex scalars loses nothing. So the constant tends to `M₀` as `θ → 0`, which is what perturbation
arguments around a Hilbert space estimate need, such as Meyers' estimate for elliptic equations
with exponents near `2`.

## The argument

A real operator `S` on `ℝⁿ`-valued functions extends to the complex-linear operator
`S_ℂ (f + i g) = S f + i S g` on `ℂⁿ`-valued functions (`ContinuousLinearMap.complexifyLp`). The
extension has norm at most `2 ‖S‖` on every Lebesgue space, and at most `‖S‖` on `L²`. The complex
Riesz–Thorin theorem interpolates the two extensions, and on real functions the interpolated
operator is `S₀`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.4 and the remarks following its proof on real scalars.
-/

public section

noncomputable section

open MeasureTheory Set EuclideanSpace ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Interpolation -/

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [SigmaFinite ν] {r s p q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- **The Riesz–Thorin theorem for real operators with an `L²` endpoint.** Let
`S₀ : L²(μ; ℝⁿ) → L²(ν; ℝᵐ)` and `S₁ : Lʳ(μ; ℝⁿ) → Lˢ(ν; ℝᵐ)` be bounded real-linear operators
with `‖S₀‖ ≤ M₀` and `‖S₁‖ ≤ M₁` that agree almost everywhere on functions agreeing almost
everywhere. For `0 < θ < 1`, `1 / p = (1 - θ) / 2 + θ / r` and `1 / q = (1 - θ) / 2 + θ / s`,
every `f ∈ L²(μ; ℝⁿ) ∩ Lᵖ(μ; ℝⁿ)` satisfies

`‖S₀ f‖_q ≤ M₀ ^ (1 - θ) (2 M₁) ^ θ ‖f‖_p`.

The factor `2` is the price of real scalars at the endpoint `(r, s)`; there is none at `(2, 2)`. -/
theorem eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm
    (S₀ : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (S₁ : Lp (EuclideanSpace ℝ ι) r μ →L[ℝ] Lp (EuclideanSpace ℝ κ) s ν)
    (h : ∀ (f₀ : Lp (EuclideanSpace ℝ ι) 2 μ) (f₁ : Lp (EuclideanSpace ℝ ι) r μ),
      ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(S₀ f₀) =ᵐ[ν] ⇑(S₁ f₁))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * r⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    {M₀ M₁ : ℝ≥0} (hM₀ : ‖S₀‖ ≤ M₀) (hM₁ : ‖S₁‖ ≤ M₁) (f : Lp (EuclideanSpace ℝ ι) 2 μ)
    (hf : MemLp f p μ) :
    eLpNorm (S₀ f) q ν ≤ (M₀ ^ (1 - θ) * (2 * M₁) ^ θ : ℝ≥0) * eLpNorm f p μ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have hp_top : p ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hp).1 h).1
  have hq_top : q ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hq).1 h).1
  have hT := complexifyLp_ae_eq (μ := μ) (ν := ν) (a := 2) (b := 2) (a' := r) (b' := s) S₀ S₁ h
  -- `f`, read as a complex function in `Lᵖ`.
  have hfp : MemLp (fun x => ofRealCLM (ι := ι) (f x)) p μ := (ofRealCLM (ι := ι)).comp_memLp' hf
  set F : Lp (EuclideanSpace ℂ ι) p μ := hfp.toLp _
  have hF : ⇑F =ᵐ[μ] ⇑(ofRealCLM.compLpL 2 μ f) :=
    hfp.coeFn_toLp.trans (ofRealCLM.coeFn_compLpL f).symm
  -- The interpolated operator maps `F` to `S₀ f`, read as a complex function.
  set T := CompatibleCouple.lebesgueMap S₀.complexifyLp S₁.complexifyLp hT hθ hp hp_top hq hq_top
  have hTF : ⇑(T F) =ᵐ[ν] fun x => ofRealCLM (S₀ f x) := by
    filter_upwards [CompatibleCouple.coeFn_lebesgueMap_of_ae_eq_fst _ _ hT hθ hp hp_top hq hq_top
      hF, ofRealCLM.coeFn_compLpL (S₀ f)] with x h₁ h₂
    rw [h₁, complexifyLp_ofRealCLM_compLpL, h₂]
  have hnorm : ‖T F‖ ≤ M₀ ^ (1 - θ) * (2 * M₁) ^ θ * ‖F‖ :=
    CompatibleCouple.norm_lebesgueMap_le _ _ hT hθ hp hp_top hq hq_top M₀.coe_nonneg
      (by positivity)
      (fun G => (norm_complexifyLp_apply_le_of_two S₀ G).trans
        (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg _)))
      (fun G => (norm_complexifyLp_apply_le S₁ G).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM₁ zero_le_two) (norm_nonneg _))) F
  have hS : eLpNorm (S₀ f) q ν = ‖T F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hTF, eLpNorm_ofRealCLM_comp (Lp.aestronglyMeasurable _)]
  have hf' : eLpNorm f p μ = ‖F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hfp.coeFn_toLp,
      eLpNorm_ofRealCLM_comp (Lp.aestronglyMeasurable _)]
  rw [hS, hf', ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hnorm.trans_eq ?_)
  rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_ofNat]

end TauCeti
