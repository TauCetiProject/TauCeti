/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.Prod.LocallyIntegrable

/-!
# Weak derivatives of integrals with a parameter

Weak differentiation commutes with integration over a parameter. Let `f` and `f'` take values in a
Banach space. If almost every slice `f (·, y)` has the weak directional derivative `f' (·, y)` on an
open set `Ω`, and `f` and `f'` are integrable on `K × Y` for every compact `K ⊆ Ω`, then
`x ↦ ∫ y, f (x, y)` has the weak derivative `x ↦ ∫ y, f' (x, y)` on `Ω`. No regularity
in the parameter is needed: testing against a smooth compactly supported function and Fubini's
theorem reduce the claim to the slices.

## Main declarations

* `TauCeti.hasWeakLineDerivOn_integral_prod_left`: differentiation under the integral sign for weak
  directional derivatives.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Y] {μ : Measure E} [SFinite μ] {ν : Measure Y} [SFinite ν]
  {Ω : Opens E} {f f' : E × Y → F} {v : E}

/-- **Weak differentiation under the integral sign.** Let `f` and `f'` take values in a Banach
space. If for almost every `y` the slice `f (·, y)` has the weak derivative `f' (·, y)` in the
direction `v` on `Ω`, and `f` and `f'` are integrable on `K × Y` for every compact `K ⊆ Ω`, then
`x ↦ ∫ y, f (x, y)` has the weak derivative `x ↦ ∫ y, f' (x, y)` in the direction `v` on `Ω`. -/
theorem hasWeakLineDerivOn_integral_prod_left
    (hf : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f ((μ.restrict K).prod ν))
    (hf' : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f' ((μ.restrict K).prod ν))
    (h : ∀ᵐ y ∂ν, HasWeakLineDerivOn μ Ω (fun x => f (x, y)) (fun x => f' (x, y)) v) :
    HasWeakLineDerivOn μ Ω (fun x => ∫ y, f (x, y) ∂ν) (fun x => ∫ y, f' (x, y) ∂ν) v := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    locallyIntegrableOn_integral_prod_left Ω.isOpen.isLocallyClosed hf,
    locallyIntegrableOn_integral_prod_left Ω.isOpen.isLocallyClosed hf', fun φ => ?_⟩
  have hd : (fun x => lineDeriv ℝ (φ : E → ℝ) x v) = fun x => fderiv ℝ (φ : E → ℝ) x v :=
    funext fun x => (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hsupp : tsupport (fun x => fderiv ℝ (φ : E → ℝ) x v) ⊆ tsupport (φ : E → ℝ) :=
    tsupport_fderiv_apply_subset ℝ v
  rw [integral_smul_integral_prod_left hf' φ.continuous φ.hasCompactSupport φ.tsupport_subset,
    ← integral_neg]
  have key := integral_smul_integral_prod_left hf (φ := fun x => fderiv ℝ (φ : E → ℝ) x v)
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (φ.hasCompactSupport.fderiv_apply ℝ v) (hsupp.trans φ.tsupport_subset)
  simp only [congrFun hd]
  rw [key]
  refine integral_congr_ae (h.mono fun y hy => ?_)
  simpa only [congrFun hd] using hy.integral_lineDeriv_smul_eq_neg_integral_smul φ

end TauCeti
