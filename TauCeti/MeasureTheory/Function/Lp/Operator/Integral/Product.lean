/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2

/-!
# Tensor products of square-integrable kernels

For kernels `K ∈ L²(μ ⊗ ν)` and `L ∈ L²(ξ ⊗ η)`, the product kernel
`((x, z), (y, w)) ↦ K (x, y) * L (z, w)` lies in `L²((μ ⊗ ξ) ⊗ (ν ⊗ η))`. Its integral operator is
the completed tensor product of the two integral operators. In particular its operator norm, not
just its Hilbert–Schmidt norm, is the product of the operator norms of the factors. The product
kernel itself, `MeasureTheory.Lp.prodKernel`, is defined with the other `Lᵖ` products.

## Main results

* `TauCeti.integralOperatorL2_prodKernel`: its operator is the completed tensor product of the
  factor operators under the `L²` product isometries.
* `TauCeti.norm_integralOperatorL2_prodKernel`: its operator norm is the product of the factor
  operator norms.

## Provenance

This is the product estimate used for the averaged Bessel pairing in
`New.BesselSystem.enorm_integral_pairKernel_cut_le` in
`grh/src/New/Spanning/Bessel/OpenCellPairing.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The code is adapted from TauCetiProject/TauCeti#50819 by sqrt-of-2.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Lp UniformSpace
open scoped InnerProductSpace TensorProduct

variable {𝕜 α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]
  {μ : Measure α} {ν : Measure β} {ξ : Measure γ} {η : Measure δ}

namespace TauCeti

variable [RCLike 𝕜] [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] [SigmaFinite η]

/-- The matrix element of the product operator between product vectors factors. -/
private theorem inner_prodMul_integralOperatorL2_prodKernel
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η))
    (a : Lp 𝕜 2 μ) (b : Lp 𝕜 2 ξ) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    ⟪prodMul a b, integralOperatorL2 _ _ (prodKernel K L) (prodMul u v)⟫_𝕜 =
      ⟪a, integralOperatorL2 μ ν K u⟫_𝕜 * ⟪b, integralOperatorL2 ξ η L v⟫_𝕜 := by
  simp only [inner_integralOperatorL2, star_prodMul, prodMul_prodMul_eq_prodKernel]
  rw [prodKernel_eq_compMeasurePreserving, prodKernel_eq_compMeasurePreserving]
  -- `compMeasurePreservingₗᵢ 𝕜 _ h x` is `compMeasurePreserving _ h x` by definition; Mathlib has
  -- no `apply` lemma for this linear isometry.
  exact ((compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 _
    (measurePreserving_prodProdProdComm μ ξ ν η)).inner_map_map _ _).trans (inner_prodMul _ _ _ _)

/-- Under the canonical `L²` product isometries, the operator of a product kernel is the
completed tensor product of the two integral operators. -/
theorem integralOperatorL2_prodKernel (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernel K L) =
      (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ)) : _ →L[𝕜] _).comp
        ((TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L)).comp
          (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η)).symm : _ →L[𝕜] _)) := by
  -- Write `e`, `d` for the product isometries on the input and output sides.
  set e := completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η) with he
  set d := completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ) with hd
  have heq : (d.symm : _ →L[𝕜] _).comp
      ((integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernel K L)).comp (e : _ →L[𝕜] _)) =
        TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L) := by
    refine TensorProduct.eq_mapLCompletion_iff.mpr fun u v ↦ ?_
    refine TensorProduct.ext_iff_completion_inner_tmul_left.mpr fun a b ↦ ?_
    -- Move `d.symm` across the inner product and evaluate `d` and `e` on elementary tensors.
    simpa only [hd, LinearIsometryEquiv.toContinuousLinearEquiv_symm, he,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, completedTensorProdEquiv_coe,
      tensorProdMul_tmul, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
      ← LinearIsometryEquiv.inner_map_eq_flip, Completion.inner_coe, TensorProduct.inner_tmul] using
      inner_prodMul_integralOperatorL2_prodKernel K L a b u v
  ext1 f
  simpa using congrArg d (DFunLike.congr_fun heq (e.symm f))

/-- The product operator sends a product input to the product of the two outputs. -/
@[simp] theorem integralOperatorL2_prodKernel_prodMul
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    integralOperatorL2 _ _ (prodKernel K L) (prodMul u v) =
      prodMul (integralOperatorL2 μ ν K u) (integralOperatorL2 ξ η L v) := by
  rw [integralOperatorL2_prodKernel]
  simp

/-- Product kernels multiply the operator norms of their factors. -/
@[simp] theorem norm_integralOperatorL2_prodKernel
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ‖integralOperatorL2 _ _ (prodKernel K L)‖ =
      ‖integralOperatorL2 μ ν K‖ * ‖integralOperatorL2 ξ η L‖ := by
  rw [integralOperatorL2_prodKernel, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, TensorProduct.norm_mapLCompletion]

end TauCeti
