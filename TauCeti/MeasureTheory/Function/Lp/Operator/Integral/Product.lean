/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.MeasureTheory.Measure.Prod

/-!
# Tensor products of square-integrable kernels

For kernels `K ∈ L²(μ ⊗ ν)` and `L ∈ L²(ξ ⊗ η)`, the product kernel
`((x, z), (y, w)) ↦ K (x, y) * L (z, w)` lies in `L²((μ ⊗ ξ) ⊗ (ν ⊗ η))`. Its integral operator is
the completed tensor product of the two integral operators. In particular its operator norm, not
just its Hilbert–Schmidt norm, is the product of the operator norms of the factors.

## Main results

* `MeasureTheory.Lp.prodKernel`: the product kernel in `Lᵖ`, with `coeFn_prodKernel`,
  `prodMul_prodMul_eq_prodKernel` and, for `p = 2`, `norm_prodKernel`.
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

namespace MeasureTheory.Lp

section NonUnitalNormedRing

variable [NonUnitalNormedRing 𝕜] {p : ENNReal}

/-- The product kernel `((x, z), (y, w)) ↦ K (x, y) * L (z, w)` on `(μ ⊗ ξ) ⊗ (ν ⊗ η)`, with the
outputs and the inputs of the two kernels regrouped. -/
def prodKernel [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 p (μ.prod ν)) (L : Lp 𝕜 p (ξ.prod η)) : Lp 𝕜 p ((μ.prod ξ).prod (ν.prod η)) :=
  compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L)

/-- The product kernel is `prodMul K L` regrouped by `Equiv.prodProdProdComm`. -/
theorem prodKernel_eq_compMeasurePreserving [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 p (μ.prod ν)) (L : Lp 𝕜 p (ξ.prod η)) :
    prodKernel K L =
      compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L) :=
  -- This is the definition of `prodKernel`.
  (rfl)

/-- The product kernel is represented almost everywhere by the product of the two kernels. -/
theorem coeFn_prodKernel [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 p (μ.prod ν)) (L : Lp 𝕜 p (ξ.prod η)) :
    ⇑(prodKernel K L) =ᵐ[(μ.prod ξ).prod (ν.prod η)]
      fun z ↦ K (z.1.1, z.2.1) * L (z.1.2, z.2.2) := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  rw [prodKernel_eq_compMeasurePreserving]
  exact (coeFn_compMeasurePreserving (prodMul K L) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (coeFn_prodMul K L))

end NonUnitalNormedRing

/-- A product of two product vectors is the product kernel of the regrouped products. -/
theorem prodMul_prodMul_eq_prodKernel [NonUnitalNormedCommRing 𝕜] {p : ENNReal}
    [SFinite ν] [SFinite ξ] [SFinite η]
    (a : Lp 𝕜 p μ) (b : Lp 𝕜 p ξ) (c : Lp 𝕜 p ν) (d : Lp 𝕜 p η) :
    prodMul (prodMul a b) (prodMul c d) = prodKernel (prodMul a c) (prodMul b d) := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  apply Lp.ext
  filter_upwards [coeFn_prodMul (prodMul a b) (prodMul c d),
    coeFn_prodKernel (prodMul a c) (prodMul b d),
    (Measure.quasiMeasurePreserving_fst (ν := ν.prod η)).ae_eq_comp (coeFn_prodMul a b),
    (Measure.quasiMeasurePreserving_snd (μ := μ.prod ξ)).ae_eq_comp (coeFn_prodMul c d),
    h.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_fst (ν := ξ.prod η)).ae_eq_comp (coeFn_prodMul a c)),
    h.quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).ae_eq_comp (coeFn_prodMul b d))] with
    z h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply, Equiv.prodProdProdComm_apply] at h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_mul_mul_comm]

/-- The `L²` norm of the product kernel is the product of the norms of the two kernels. -/
@[simp] theorem norm_prodKernel [RCLike 𝕜] [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) : ‖prodKernel K L‖ = ‖K‖ * ‖L‖ := by
  rw [prodKernel_eq_compMeasurePreserving, norm_compMeasurePreserving, norm_prodMul]

end MeasureTheory.Lp

namespace TauCeti

variable [RCLike 𝕜] [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] [SigmaFinite η]

/-- The matrix element of the product operator between product vectors factors. -/
private theorem inner_prodMul_integralOperatorL2_prodKernel
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η))
    (a : Lp 𝕜 2 μ) (b : Lp 𝕜 2 ξ) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    ⟪prodMul a b, integralOperatorL2 _ _ (prodKernel K L) (prodMul u v)⟫_𝕜 =
      ⟪a, integralOperatorL2 μ ν K u⟫_𝕜 * ⟪b, integralOperatorL2 ξ η L v⟫_𝕜 := by
  let P := compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 _
    (measurePreserving_prodProdProdComm μ ξ ν η)
  simp only [inner_integralOperatorL2, star_prodMul, prodMul_prodMul_eq_prodKernel]
  exact (P.inner_map_map _ _).trans (inner_prodMul _ _ _ _)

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
