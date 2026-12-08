/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv

/-!
# Finite dimension at the support-restricted infinity endpoint

The support-restricted space `TauCeti.linftySigma 𝕜 (StrongDual 𝕜 X) μ` is finite-dimensional
exactly when `L¹(μ; X)` is. In particular, scalar `L∞` with σ-finite support and scalar `L¹`
are finite-dimensional simultaneously, over arbitrary measures. This transfers the question
of infinite dimension at the infinity endpoint to a finite Lebesgue exponent, where
finite-measure indicators can detect it.

The argument uses the two norming directions of the integral pairing from
`TauCeti.MeasureTheory.Function.Lp.BochnerDual`, specifically
`TauCeti.isometry_bochnerDualMap_comp_subtypeL_linftySigma` and
`TauCeti.norm_le_of_linftySigma_pairing_bound`. Neither a Radon–Nikodým property for the fibre
nor σ-finiteness of the measure is needed.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 X : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The support-restricted `L∞` space of dual-valued functions is finite-dimensional exactly
when the primal `L¹` space is, on an arbitrary measure space. -/
theorem finiteDimensional_linftySigma_strongDual_iff :
    FiniteDimensional 𝕜 (linftySigma 𝕜 (StrongDual 𝕜 X) μ) ↔
      FiniteDimensional 𝕜 (Lp X 1 μ) := by
  let T : (linftySigma 𝕜 (StrongDual 𝕜 X) μ) →L[𝕜] StrongDual 𝕜 (Lp X 1 μ) :=
    (bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL
  have hT : Function.Injective T :=
    isometry_bochnerDualMap_comp_subtypeL_linftySigma.injective
  have hflip : Function.Injective T.flip := by
    apply (injective_iff_map_eq_zero _).2
    intro f hf
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg f)
    apply norm_le_of_linftySigma_pairing_bound (𝕜 := 𝕜) f (le_refl 0)
    intro g
    have h := DFunLike.congr_fun hf g
    have hz : bochnerDualMap 𝕜 X μ 1 ∞ (g : Lp (StrongDual 𝕜 X) ∞ μ) f = 0 := by
      simpa only [ContinuousLinearMap.flip_apply, T, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, zero_apply] using h
    rw [hz, norm_zero, zero_mul]
  constructor
  · intro h
    have := h
    exact FiniteDimensional.of_injective
      (V₂ := StrongDual 𝕜 (linftySigma 𝕜 (StrongDual 𝕜 X) μ)) T.flip.toLinearMap hflip
  · intro h
    let := h
    exact FiniteDimensional.of_injective T.toLinearMap hT

/-- Scalar `L∞` with σ-finite support and scalar `L¹` are finite-dimensional simultaneously.
The support restriction makes this valid even for measures with purely infinite parts. -/
theorem finiteDimensional_linftySigma_iff :
    FiniteDimensional 𝕜 (linftySigma 𝕜 𝕜 μ) ↔ FiniteDimensional 𝕜 (Lp 𝕜 1 μ) := by
  let e₀ := (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).toContinuousLinearEquiv
  let e := e₀.compLpL ∞ μ
  have he : (linftySigma 𝕜 𝕜 μ).map e.toLinearEquiv.toLinearMap =
      linftySigma 𝕜 (StrongDual 𝕜 𝕜) μ := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, e,
        ContinuousLinearEquiv.compLpL_apply, ContinuousLinearMap.compLpL_apply]
      exact ContinuousLinearMap.compLp_mem_linftySigma e₀.toContinuousLinearMap hf
    · intro g hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      simp only [SetLike.mem_coe, e, ContinuousLinearEquiv.symm_compLpL,
        ContinuousLinearEquiv.compLpL_apply, ContinuousLinearMap.compLpL_apply]
      exact ContinuousLinearMap.compLp_mem_linftySigma e₀.symm.toContinuousLinearMap hg
  let e' := e.toLinearEquiv.ofSubmodules (linftySigma 𝕜 𝕜 μ)
    (linftySigma 𝕜 (StrongDual 𝕜 𝕜) μ) he
  rw [← finiteDimensional_linftySigma_strongDual_iff (X := 𝕜)]
  exact ⟨fun h => by let := h; exact e'.finiteDimensional,
    fun h => by let := h; exact e'.symm.finiteDimensional⟩

end TauCeti
