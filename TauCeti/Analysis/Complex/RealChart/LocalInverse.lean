/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local inverses of holomorphic maps in real coordinates

A map `f : ℂ → ℂ` with derivative `f' ≠ 0` at a point has a local right inverse there, whose
derivative is division by `f'`. This file reads the inverse in the real coordinates `ℝ × ℝ` of the
plane (`TauCeti.Complex.exists_localInverse_realChart`). It applies to the parametrisations of
cylindrical ends by exponential maps, which are not injective.
-/

public section

open Filter Topology

namespace TauCeti.Complex

/-- **A local inverse of a holomorphic map in real coordinates.** Let `f` have the strict derivative
`f' ≠ 0` at the point with real coordinates `w`. Near `realChart f w` the map `realChart f` has a
right inverse `ψ` taking the value `w` at `realChart f w`. It is differentiable there, and its
derivative `L` divides lengths by `|f'|`. -/
theorem exists_localInverse_realChart {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasStrictDerivAt f f' (Complex.equivRealProdCLM.symm w)) (hf' : f' ≠ 0) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (realChart f w) = w ∧
      (∀ᶠ y in 𝓝 (realChart f w), realChart f (ψ y) = y) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ L (realChart f w) ∧
        ∀ e, ‖Complex.equivRealProdCLM.symm (L e)‖ =
          ‖f'‖⁻¹ * ‖Complex.equivRealProdCLM.symm e‖ := by
  set c := Complex.equivRealProdCLM
  have hfw : c.symm (realChart f w) = f (c.symm w) := equivRealProdCLM_symm_realChart f w
  refine ⟨realChart (hf.localInverse f f' _ hf'), ?_, ?_, _,
    hasFDerivAt_realChart (f' := f'⁻¹) (hfw ▸ (hf.to_localInverse hf').hasDerivAt), fun e ↦ ?_⟩
  · rw [realChart_apply, hfw, HasStrictDerivAt.localInverse,
      HasStrictFDerivAt.localInverse_apply_image, ContinuousLinearEquiv.apply_symm_apply]
  · have h : ∀ᶠ z in 𝓝 (c.symm (realChart f w)), f (hf.localInverse f f' _ hf' z) = z := by
      rw [hfw]
      exact (hf.hasStrictFDerivAt_equiv hf').eventually_right_inverse
    filter_upwards [c.symm.continuous.continuousAt.eventually h] with y hy
    rw [realChart_apply, equivRealProdCLM_symm_realChart, hy,
      ContinuousLinearEquiv.apply_symm_apply]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_inv, mul_comm, c]

end TauCeti.Complex
