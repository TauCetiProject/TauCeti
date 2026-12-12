/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.BochnerDual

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
`TauCeti.injective_flip_bochnerDualMap_comp_subtypeL_linftySigma` (a consequence of
`TauCeti.norm_le_of_linftySigma_pairing_bound`). Neither a Radon–Nikodým property for the fibre
nor σ-finiteness of the measure is needed.

The scalar statement follows by transporting the dual-valued one along Mathlib's identification
`ContinuousLinearMap.toSpanSingletonLIE` of the scalar field with its dual, lifted to `L∞` by
`ContinuousLinearEquiv.compLpL`. Postcomposition with it carries the support-restricted spaces
onto each other (`ContinuousLinearEquiv.map_compLpL_linftySigma`, which rests on
`ContinuousLinearMap.compLp_mem_linftySigma`).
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
  let T := (bochnerDualMap 𝕜 X μ 1 ∞).comp (linftySigma 𝕜 (StrongDual 𝕜 X) μ).subtypeL
  constructor
  · intro h
    exact FiniteDimensional.of_injective
      (V₂ := StrongDual 𝕜 (linftySigma 𝕜 (StrongDual 𝕜 X) μ)) T.flip.toLinearMap
      injective_flip_bochnerDualMap_comp_subtypeL_linftySigma
  · intro h
    exact FiniteDimensional.of_injective T.toLinearMap
      isometry_bochnerDualMap_comp_subtypeL_linftySigma.injective

/-- Scalar `L∞` with σ-finite support and scalar `L¹` are finite-dimensional simultaneously.
The support restriction makes this valid even for measures with purely infinite parts. -/
theorem finiteDimensional_linftySigma_iff :
    FiniteDimensional 𝕜 (linftySigma 𝕜 𝕜 μ) ↔ FiniteDimensional 𝕜 (Lp 𝕜 1 μ) := by
  let e := (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).toContinuousLinearEquiv
  rw [← finiteDimensional_linftySigma_strongDual_iff (X := 𝕜)]
  exact Module.Finite.equiv_iff ((e.compLpL ∞ μ).toLinearEquiv.ofSubmodules _ _
    (e.map_compLpL_linftySigma μ))

end TauCeti
