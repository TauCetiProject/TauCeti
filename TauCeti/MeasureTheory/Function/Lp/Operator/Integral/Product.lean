/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.MeasureTheory.Measure.Prod.Shuffle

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

variable [NonUnitalNormedRing 𝕜]

/-- The product kernel, regrouped into a pair of outputs and a pair of inputs. -/
def prodKernelL2 [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) : Lp 𝕜 2 ((μ.prod ξ).prod (ν.prod η)) :=
  compMeasurePreserving _ (measurePreserving_prodProdProdComm μ ξ ν η) (prodMul K L)

/-- The product kernel is represented almost everywhere by the product of the two kernels. -/
theorem coeFn_prodKernelL2 [SFinite ν] [SFinite ξ] [SFinite η]
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ⇑(prodKernelL2 K L) =ᵐ[(μ.prod ξ).prod (ν.prod η)]
      fun p ↦ K (p.1.1, p.2.1) * L (p.1.2, p.2.2) := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  exact (coeFn_compMeasurePreserving (prodMul K L) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (coeFn_prodMul K L))

end MeasureTheory.Lp

namespace TauCeti

variable [RCLike 𝕜] [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] [SigmaFinite η]

/-- The matrix element of the product operator between elementary tensors factors. -/
private theorem inner_prodMul_integralOperatorL2_prodKernelL2
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η))
    (a : Lp 𝕜 2 μ) (b : Lp 𝕜 2 ξ) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    ⟪prodMul a b, integralOperatorL2 _ _ (prodKernelL2 K L) (prodMul u v)⟫_𝕜 =
      ⟪a, integralOperatorL2 μ ν K u⟫_𝕜 * ⟪b, integralOperatorL2 ξ η L v⟫_𝕜 := by
  let h := measurePreserving_prodProdProdComm μ ξ ν η
  let P := compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 _ h
  have hreorder : prodMul (prodMul a b) (star (prodMul u v)) =
      prodKernelL2 (prodMul a (star u)) (prodMul b (star v)) := by
    apply Lp.ext
    have hu := (Lp.coeFn_star (prodMul u v)).trans ((coeFn_prodMul u v).fun_comp star)
    have hleft := (Measure.quasiMeasurePreserving_fst (ν := ν.prod η)).ae_eq_comp
      (coeFn_prodMul a b)
    have hright := (Measure.quasiMeasurePreserving_snd (μ := μ.prod ξ)).ae_eq_comp hu
    have hu' := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq_comp (Lp.coeFn_star u)
    have hv' := (Measure.quasiMeasurePreserving_snd (μ := ξ)).ae_eq_comp (Lp.coeFn_star v)
    have ha := (Measure.quasiMeasurePreserving_fst (ν := ξ.prod η)).ae_eq_comp
      ((coeFn_prodMul a (star u)).trans (Filter.EventuallyEq.rfl.mul hu'))
    have hb := (Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).ae_eq_comp
      ((coeFn_prodMul b (star v)).trans (Filter.EventuallyEq.rfl.mul hv'))
    filter_upwards [coeFn_prodMul (prodMul a b) (star (prodMul u v)), hleft, hright,
      coeFn_prodKernelL2 (prodMul a (star u)) (prodMul b (star v)),
      h.quasiMeasurePreserving.ae_eq_comp ha, h.quasiMeasurePreserving.ae_eq_comp hb] with
      p hp hl hr hprod hpa hpb
    simp only [Pi.mul_apply, Pi.star_apply, Function.comp_apply, Equiv.prodProdProdComm_apply]
      at hl hr hpa hpb
    rw [hp, hl, hr, hprod, hpa, hpb, star_mul]
    ac_rfl
  simp only [inner_integralOperatorL2, hreorder]
  exact (P.inner_map_map _ _).trans (inner_prodMul _ _ _ _)

/-- Under the canonical `L²` product isometries, the operator of a product kernel is the
completed tensor product of the two integral operators. -/
theorem integralOperatorL2_prodKernelL2 (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernelL2 K L) =
      (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ)) : _ →L[𝕜] _).comp
        ((TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L)).comp
          (↑(completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η)).symm : _ →L[𝕜] _)) := by
  let e := completedTensorProdEquiv (𝕜 := 𝕜) (μ := ν) (ν := η)
  let d := completedTensorProdEquiv (𝕜 := 𝕜) (μ := μ) (ν := ξ)
  let T := integralOperatorL2 (μ.prod ξ) (ν.prod η) (prodKernelL2 K L)
  let U := TensorProduct.mapLCompletion (integralOperatorL2 μ ν K) (integralOperatorL2 ξ η L)
  have heq : (d.symm : _ →L[𝕜] _).comp (T.comp (e : _ →L[𝕜] _)) = U := by
    refine TensorProduct.eq_mapLCompletion_iff.mpr fun u v ↦ ?_
    apply TensorProduct.ext_iff_completion_inner_tmul_left.mpr
    intro a b
    simpa [e, d, T, ← LinearIsometryEquiv.inner_map_eq_flip, TensorProduct.inner_tmul] using
      inner_prodMul_integralOperatorL2_prodKernelL2 K L a b u v
  ext1 f
  have hf := DFunLike.congr_fun heq (e.symm f)
  simpa [e, d, T, U] using congrArg d hf

/-- The product operator sends a product input to the product of the two outputs. -/
@[simp] theorem integralOperatorL2_prodKernelL2_prodMul
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) (u : Lp 𝕜 2 ν) (v : Lp 𝕜 2 η) :
    integralOperatorL2 _ _ (prodKernelL2 K L) (prodMul u v) =
      prodMul (integralOperatorL2 μ ν K u) (integralOperatorL2 ξ η L v) := by
  rw [integralOperatorL2_prodKernelL2]
  simp

/-- Product kernels multiply the operator norms of their factors. Iterating this formula
supplies the product of the local norm bounds for any finite list of kernels. -/
theorem norm_integralOperatorL2_prodKernelL2
    (K : Lp 𝕜 2 (μ.prod ν)) (L : Lp 𝕜 2 (ξ.prod η)) :
    ‖integralOperatorL2 _ _ (prodKernelL2 K L)‖ =
      ‖integralOperatorL2 μ ν K‖ * ‖integralOperatorL2 ξ η L‖ := by
  rw [integralOperatorL2_prodKernelL2, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, TensorProduct.norm_mapLCompletion]

end TauCeti
