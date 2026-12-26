/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Compactness of complexified operators

With the `L²` product norm on the complexifications, a complexified operator acts on real
and imaginary parts by the block sum of two copies of the original operator.
-/

public section

/-- Complexification with the `L²` product norm preserves compactness. -/
theorem IsCompactOperator.complexifyL2 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) : IsCompactOperator T.complexifyL2 := by
  convert ((hT.withLpProdMap (p := 2) hT).comp_clm
    (WithLp.complexificationEquivProd X).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (WithLp.complexificationEquivProd Y).symm.toContinuousLinearEquiv.toContinuousLinearMap using 1
  funext z
  apply WithLp.ofLp_injective 2
  simp [ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply]
