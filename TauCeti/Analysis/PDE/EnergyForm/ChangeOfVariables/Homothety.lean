/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Homothety

/-!
# Weak solutions under homotheties

Let `T z = ε z + p`, `ε > 0`, map an open set `U ⊆ ℝⁿ` onto `V`. If `u ∈ H¹(V)` is a weak solution
of

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f - ∂ᵢGⁱ` in `V`,

then `u ∘ T ∈ H¹(U)` is a weak solution of the equation with the coefficients `a ∘ T`, `ε (b ∘ T)`
and `ε² (c ∘ T)`, and with the data `ε² (f ∘ T)` and `ε (G ∘ T)`
(`TauCeti.PDE.energyFormH1_w1pCompL_smul_add_const_eq`).

The general change of variables of `TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables` multiplies
all coefficients and data by powers of `ε` that depend on the dimension. Here the common factor
`εⁿ⁻²` is divided out, so that the principal coefficient keeps its ellipticity constants. This is
the form in which an estimate on one domain gives estimates on all its dilates and translates, with
every term scaling like `u`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {U V : Opens (EuclideanSpace ℝ ι)}

/-- **Weak solutions under a homothety.** Let the homothety `T z = ε z + p`, `ε > 0`, map `U` onto
`V`, and let `u ∈ H¹(V)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f - ∂ᵢGⁱ` in `V`,
tested against `H¹₀(V)`. Then `u ∘ T ∈ H¹(U)` is a weak solution of
`-∂ᵢ((aⁱʲ ∘ T) ∂ⱼv) + ε (bⁱ ∘ T) ∂ᵢv + ε² (c ∘ T) v = ε² (f ∘ T) - ∂ᵢ(ε (Gⁱ ∘ T))` in `U`, tested
against `H¹₀(U)`. -/
theorem energyFormH1_w1pCompL_smul_add_const_eq {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ ι}
    (hUV : (fun z => ε • z + p) '' U = V) {k : ℕ} {L c₀ : ℝ}
    (hT : Wkp.IsChangeOfVariables (k + 1) U V (fun z => ε • z + p) L c₀)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {u : W1p mu V 2}
    (hu : ∀ w : W1p0 mu V 2, energyFormH1 a b c u (w : W1p mu V 2) =
      ∫ y in V, ⟪G y, W1p.gradient (w : W1p mu V 2) y⟫_ℝ ∂mu +
        ∫ y in V, f y * W1p.value (w : W1p mu V 2) y ∂mu)
    (φ : W1p0 mu U 2) :
    energyFormH1 (fun z => a (ε • z + p)) (fun z => ε • b (ε • z + p))
        (fun z => ε ^ 2 * c (ε • z + p)) (hT.w1pCompL ENNReal.ofNat_ne_top u) (φ : W1p mu U 2) =
      ∫ z in U, ⟪ε • G (ε • z + p), W1p.gradient (φ : W1p mu U 2) z⟫_ℝ ∂mu +
        ∫ z in U, ε ^ 2 * f (ε • z + p) * W1p.value (φ : W1p mu U 2) z ∂mu := by
  classical
  obtain ⟨hS, hST, hTS⟩ := Wkp.IsChangeOfVariables.smul_add_const_inv (k := 1) hε hUV
  have h := energyFormH1_compL_eq_setIntegral_add_setIntegral_inner hT.differentiableOn hT.injOn
    hT.mapsTo hT.norm_fderiv_le hT.pos hT.le_abs_det hS.differentiableOn hS.mapsTo
    hS.norm_fderiv_le hS.pos hS.le_abs_det hST hTS (a := a) (b := b) (c := c)
    (fun w => (hu w).trans (add_comm _ _)) φ
  rw [energyFormH1_pullbackPrincipal_pullbackDrift_pullbackDensity_smul_add_const hε p a b c] at h
  -- Divide by the common factor `ε ^ (n - 2)`.
  have hJ : ε ^ Fintype.card ι * (ε⁻¹ * ε⁻¹) ≠ 0 := by positivity
  refine mul_left_cancel₀ hJ (h.trans ?_)
  rw [mul_add, ← integral_const_mul, ← integral_const_mul, add_comm]
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun z => ?_)
  · simp only [pullbackDrift_smul_add_const hε p G z, real_inner_smul_left]
    field_simp
  · simp only [pullbackDensity_apply, abs_det_fderiv_smul_add_const hε, finrank_euclideanSpace]
    field_simp

end PDE

end TauCeti
