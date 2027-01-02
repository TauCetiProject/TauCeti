/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Divergence with zero boundary values

The divergence of a vector of zero-boundary Sobolev functions has integral zero on
sets of finite measure. It also commutes with extension by zero to a larger open set.
These properties let us solve the divergence equation by adding solutions supported
on the patches of a cover.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.W1p0

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω U : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Divergence restricted to Sobolev fields with zero boundary values. -/
def divergenceL : (ι → W1p0 μ Ω p) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  W1p.divergenceL ∘L ContinuousLinearMap.piMap (fun _ : ι ↦ (W1p0 μ Ω p).subtypeL)

-- Keep the restricted operator visible to the simp rules for extension and integration.
/-- The divergence of a zero-boundary field is that of its underlying Sobolev field. -/
theorem divergenceL_apply (v : ι → W1p0 μ Ω p) :
    divergenceL v = W1p.divergenceL (fun i ↦ (v i : W1p μ Ω p)) := (rfl)

/-- On a set of finite measure, the divergence of every zero-boundary velocity
has integral zero. -/
@[simp]
theorem setIntegral_divergenceL_eq_zero (hμ : μ Ω ≠ ⊤)
    (v : ι → W1p0 μ Ω p) : ∫ x in Ω, divergenceL v x ∂μ = 0 := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  have : p.conjExponent.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have h := W1p.setIntegral_sum_gradient_mul_value_eq_neg
    (W1p.const 1 : W1p μ Ω p.conjExponent) v
  rw [W1p.gradient_const] at h
  rw [divergenceL_apply]
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [W1p.coeFn_divergenceL (fun i ↦ (v i : W1p μ Ω p)),
      W1p.value_const_ae (mu := μ) (Omega := Ω) (p := p.conjExponent) 1] with x hx h1
    rw [hx, h1, mul_one]
  · rw [neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ ι) p.conjExponent (μ.restrict Ω)] with x hx
    simp only [hx, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Extending a zero-boundary field by zero produces no boundary contribution to
its divergence. -/
@[simp]
theorem divergenceL_extendByZeroL (h : U ≤ Ω) (v : ι → W1p0 μ U p) :
    divergenceL (fun i ↦ extendByZeroL h (v i)) =
      extendByZeroLpₗᵢ ℝ μ U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (divergenceL v) := by
  simp only [divergenceL_apply, W1p.divergenceL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply Lp.ext
  refine (W1p.coeFn_directionalGradientL _ _).trans ?_
  rw [gradient_extendByZeroL]
  exact (coeFn_extendByZeroLpₗᵢ_comp ℝ _ _ (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i))
    (map_zero _) (W1p.coeFn_directionalGradientL _ (v i : W1p μ U p))).symm

end TauCeti.W1p0
