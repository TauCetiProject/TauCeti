/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak derivatives of integrals with a parameter

Weak differentiation commutes with integration over a parameter. If almost every slice `f (·, y)`
has the weak directional derivative `f' (·, y)` on an open set `Ω`, and `f` and `f'` are integrable
on `K × Y` for every compact `K ⊆ Ω`, then `x ↦ ∫ y, f (x, y)` has the weak derivative
`x ↦ ∫ y, f' (x, y)` on `Ω`. No regularity in the parameter is needed: testing against a smooth
compactly supported function and Fubini's theorem reduce the claim to the slices.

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

omit [BorelSpace E] [CompleteSpace F] [SFinite μ] in
/-- The integral of `f` over the parameter is locally integrable. -/
private theorem locallyIntegrableOn_integral_prod_left
    (hf : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f ((μ.restrict K).prod ν)) :
    LocallyIntegrableOn (fun x => ∫ y, f (x, y) ∂ν) Ω μ :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hK hKc =>
    (hf K hK hKc).integral_prod_left

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Fubini's theorem against a continuous weight with compact support in `Ω`. -/
private theorem integral_smul_integral_prod_left
    (hf : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f ((μ.restrict K).prod ν)) {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, φ x • ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, φ x • f (x, y) ∂μ ∂ν := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hint : Integrable (fun z : E × Y => φ z.1 • f z) ((μ.restrict (tsupport φ)).prod ν) :=
    (hf _ hφΩ hφc).bdd_smul C (hφ.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun z => hC z.1)
  have hset (g : E → F) : ∫ x in tsupport φ, φ x • g x ∂μ = ∫ x, φ x • g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  calc ∫ x, φ x • ∫ y, f (x, y) ∂ν ∂μ
      = ∫ x in tsupport φ, ∫ y, φ x • f (x, y) ∂ν ∂μ := by
        rw [← hset]
        simp only [integral_smul]
    _ = ∫ y, ∫ x in tsupport φ, φ x • f (x, y) ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ y, ∫ x, φ x • f (x, y) ∂μ ∂ν := by simp only [hset]

/-- **Weak differentiation under the integral sign.** If for almost every `y` the slice `f (·, y)`
has the weak derivative `f' (·, y)` in the direction `v` on `Ω`, and `f` and `f'` are integrable on
`K × Y` for every compact `K ⊆ Ω`, then `x ↦ ∫ y, f (x, y)` has the weak derivative
`x ↦ ∫ y, f' (x, y)` in the direction `v` on `Ω`. -/
theorem hasWeakLineDerivOn_integral_prod_left
    (hf : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f ((μ.restrict K).prod ν))
    (hf' : ∀ K ⊆ (Ω : Set E), IsCompact K → Integrable f' ((μ.restrict K).prod ν))
    (h : ∀ᵐ y ∂ν, HasWeakLineDerivOn μ Ω (fun x => f (x, y)) (fun x => f' (x, y)) v) :
    HasWeakLineDerivOn μ Ω (fun x => ∫ y, f (x, y) ∂ν) (fun x => ∫ y, f' (x, y) ∂ν) v := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    locallyIntegrableOn_integral_prod_left hf, locallyIntegrableOn_integral_prod_left hf',
    fun φ => ?_⟩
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
