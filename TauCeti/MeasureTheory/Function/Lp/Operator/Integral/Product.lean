/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Tensor products of square-integrable kernels

The operator of a product kernel is the Hilbert tensor product of its factor operators.
In particular its operator norm, not just its Hilbert–Schmidt norm, is multiplicative.
This is the product-estimate step used for the averaged Bessel pairing in
`New.BesselSystem.enorm_integral_pairKernel_cut_le` of
[lsernau/grh-lean][open-cell-pairing].

[open-cell-pairing]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/OpenCellPairing.lean
-/

public noncomputable section

open MeasureTheory MeasureTheory.Lp UniformSpace
open scoped InnerProductSpace TensorProduct

variable {𝕜 α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]
  {μ : Measure α} {ν : Measure β} {ξ : Measure γ} {η : Measure δ}

namespace MeasureTheory.Lp

section Kernel

variable [NonUnitalNormedRing 𝕜] [SFinite ν] [SFinite ξ] [SFinite η]

/-- The product kernel, regrouped into a pair of outputs and a pair of inputs. -/
def prodKernelL2
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) : Lp 𝕜 2 ((μ.prod ξ).prod (ν.prod η)) :=
  compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L)

/-- The product kernel is represented almost everywhere by the product of the two kernels. -/
theorem coeFn_prodKernelL2
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ⇑(prodKernelL2 K L) =ᵐ[(μ.prod ξ).prod (ν.prod η)]
      fun p ↦ K (p.1.1, p.2.1) * L (p.1.2, p.2.2) := by
  have h := measurePreserving_prodProdProdComm μ ξ ν η
  simpa only [prodKernelL2, Function.comp_def, Equiv.prodProdProdComm_apply] using
    (coeFn_compMeasurePreserving (prodMul K L) h).trans
      (h.quasiMeasurePreserving.ae_eq_comp (coeFn_prodMul K L))

end Kernel

/-- The `L²` norm of a product kernel is the product of the `L²` norms of its factors. -/
@[simp] theorem norm_prodKernelL2 [NormedDivisionRing 𝕜] [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ‖prodKernelL2 K L‖ = ‖K‖ * ‖L‖ := by
  rw [prodKernelL2, norm_compMeasurePreserving, Lp.norm_def, eLpNorm_congr_ae (coeFn_prodMul K L)]
  have h : eLpNorm (fun z ↦ K z.1 * L z.2) 2 ((μ.prod ν).prod (ξ.prod η)) =
      eLpNorm K 2 (μ.prod ν) * eLpNorm L 2 (ξ.prod η) := by
    simpa only [smul_eq_mul] using
      TauCeti.eLpNorm_prod_smul (p := 2) (Lp.aestronglyMeasurable K) (Lp.aestronglyMeasurable L)
  rw [h, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def]

/-- The product kernel of two separated kernels is the product of the regrouped factors. -/
@[simp] theorem prodKernelL2_prodMul_prodMul [NonUnitalNormedCommRing 𝕜]
    [SFinite ν] [SFinite ξ] [SFinite η]
    (a : Lp 𝕜 2 μ) (c : Lp 𝕜 2 ν) (b : Lp 𝕜 2 ξ) (d : Lp 𝕜 2 η) :
    prodKernelL2 (prodMul a c) (prodMul b d) = prodMul (prodMul a b) (prodMul c d) := by
  apply Lp.ext
  have h := (measurePreserving_prodProdProdComm μ ξ ν η).quasiMeasurePreserving
  have hac := (Measure.quasiMeasurePreserving_fst (ν := ξ.prod η)).comp h
  have hbd := (Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).comp h
  filter_upwards [coeFn_prodKernelL2 (prodMul a c) (prodMul b d),
    hac.ae_eq_comp (coeFn_prodMul a c), hbd.ae_eq_comp (coeFn_prodMul b d),
    coeFn_prodMul (prodMul a b) (prodMul c d),
    (Measure.quasiMeasurePreserving_fst (ν := ν.prod η)).ae_eq_comp (coeFn_prodMul a b),
    (Measure.quasiMeasurePreserving_snd (μ := μ.prod ξ)).ae_eq_comp (coeFn_prodMul c d)] with
    p hp h₁ h₂ hprod h₃ h₄
  simp only [Function.comp_apply, Equiv.prodProdProdComm_apply] at h₁ h₂ h₃ h₄
  rw [hp, h₁, h₂, hprod, h₃, h₄, mul_mul_mul_comm]

end MeasureTheory.Lp

namespace TauCeti

variable [RCLike 𝕜]

/-- The matrix element of the product operator between elementary tensors factors. -/
private theorem inner_prodMul_integralOperatorL2_prodKernelL2
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η))
    (a : Lp 𝕜 2 μ) (b : Lp 𝕜 2 ξ) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    ⟪prodMul a b, integralOperatorL2 _ _ (prodKernelL2 K L) (prodMul u v)⟫_𝕜 =
      ⟪a, integralOperatorL2 μ ν K u⟫_𝕜 * ⟪b, integralOperatorL2 ξ η L v⟫_𝕜 := by
  have hstar := star_prodMul_of_ae_commute u v (ae_of_all _ fun _ ↦ Commute.all _ _)
  rw [inner_integralOperatorL2, hstar, ← prodKernelL2_prodMul_prodMul,
    inner_integralOperatorL2, inner_integralOperatorL2, prodKernelL2, prodKernelL2]
  have h := measurePreserving_prodProdProdComm μ ξ ν η
  simpa only [compMeasurePreservingₗᵢ_apply] using
    ((compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 _ h).inner_map_map _ _).trans
      (inner_prodMul _ _ _ _)

variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] [SigmaFinite η]

/-- Under the canonical `L²` product isometries, the operator of a product kernel is the
completed tensor product of the two integral operators. -/
theorem integralOperatorL2_prodKernelL2 (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernelL2 K L) =
      (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ)) : _ →L[𝕜] _).comp
        ((TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L)).comp
          (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η)).symm : _ →L[𝕜] _)) := by
  set e := completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η) with he
  set d := completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ) with hd
  set T := integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernelL2 K L)
  set U := TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L)
  have heq : (d.symm : _ →L[𝕜] _).comp (T.comp (e : _ →L[𝕜] _)) = U := by
    refine TensorProduct.eq_mapLCompletion_iff.mpr fun u v ↦ ?_
    apply TensorProduct.ext_iff_completion_inner_tmul_left.mpr
    intro a b
    have hinner : ⟪d (↑(a ⊗ₜ[𝕜] b)), T (e (↑(u ⊗ₜ[𝕜] v)))⟫_𝕜 =
        ⟪a, integralOperatorL2 μ ν K u⟫_𝕜 * ⟪b, integralOperatorL2 ξ η L v⟫_𝕜 := by
      rw [hd, he, completedTensorProdEquiv_coe_tmul, completedTensorProdEquiv_coe_tmul]
      exact inner_prodMul_integralOperatorL2_prodKernelL2 K L a b u v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ← LinearIsometryEquiv.inner_map_eq_flip,
      UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
    exact hinner
  ext1 f
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] using congrArg d (DFunLike.congr_fun heq (e.symm f))

/-- The product operator sends a product input to the product of the two outputs. -/
@[simp] theorem integralOperatorL2_prodKernelL2_prodMul
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    integralOperatorL2 _ _ (prodKernelL2 K L) (prodMul u v) =
      prodMul (integralOperatorL2 μ ν K u) (integralOperatorL2 ξ η L v) := by
  rw [integralOperatorL2_prodKernelL2]
  simp

/-- Product kernels multiply the operator norms of their factors. Iterating this formula
supplies the product of the local norm bounds for any finite list of kernels. -/
@[simp] theorem norm_integralOperatorL2_prodKernelL2
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ‖integralOperatorL2 _ _ (prodKernelL2 K L)‖ =
      ‖integralOperatorL2 μ ν K‖ * ‖integralOperatorL2 ξ η L‖ := by
  rw [integralOperatorL2_prodKernelL2, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, TensorProduct.norm_mapLCompletion]

end TauCeti
