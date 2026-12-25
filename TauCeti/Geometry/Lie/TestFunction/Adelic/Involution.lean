/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.FiniteConvolution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Involution

/-!
# The involution of adelic test functions

The involution of `C_c^∞(G) ⊗ C_c^∞(Gf)` is the conjugate-linear map `F ↦ F^*` with
`F^* p = conj (F p⁻¹)`. It reverses convolution products when the archimedean measure is left
invariant and the volumes of the finite Haar measure are real, in particular for the Haar measures
on compact open sets that come from a measure on `Gf`. For unimodular groups `F^*` is the test
function that acts by the adjoint of `F` in unitary representations.

## Main definitions

* `TauCeti.AdelicTestFunction.involution I G Gf`.

## Main results

* `TauCeti.AdelicTestFunction.toFunction_involution`: `F^* p = conj (F p⁻¹)`.
* `TauCeti.AdelicTestFunction.involution_involution`: `F^** = F`.
* `TauCeti.AdelicTestFunction.involution_convolution`: `(F * F')^* = F'^* * F^*`.
* `TauCeti.AdelicTestFunction.involution_finiteConvolutionLeft`,
  `TauCeti.AdelicTestFunction.involution_finiteConvolutionRight`: `(k * F)^* = F^* * k^*` and
  `(F * k)^* = k^* * F^*` for a test function `k` on `Gf`.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]

section Inv

variable [ContinuousInv Gf]

variable (I G Gf) in
/-- The **involution** of adelic test functions, the conjugate-linear map with
`(a ⊗ f)^* = a^* ⊗ f^*`; on functions, `F^* p = conj (F p⁻¹)`. -/
def involution : AdelicTestFunction I G Gf →ₗ⋆[ℂ] AdelicTestFunction I G Gf :=
  TensorProduct.map LieTestFunction.involution (compactlySupported.involution ℂ Gf)

@[simp]
theorem involution_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    involution I G Gf (a ⊗ₜ[ℂ] f) =
      LieTestFunction.involution a ⊗ₜ[ℂ] compactlySupported.involution ℂ Gf f :=
  (rfl)

/-- The function underlying `F^*`: `F^* p = conj (F p⁻¹)`. -/
@[simp]
theorem toFunction_involution (F : AdelicTestFunction I G Gf) (p : G × Gf) :
    toFunction I G Gf (involution I G Gf F) p = starRingEnd ℂ (toFunction I G Gf F p⁻¹) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, Pi.add_apply, h, h']

/-- The involution is its own inverse: `F^** = F`. -/
@[simp]
theorem involution_involution (F : AdelicTestFunction I G Gf) :
    involution I G Gf (involution I G Gf F) = F := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, h, h']

@[simp]
theorem support_involution (F : AdelicTestFunction I G Gf) :
    support (toFunction I G Gf (involution I G Gf F)) = (support (toFunction I G Gf F))⁻¹ := by
  ext p
  simp

end Inv

/-- The support closure of `F^*` is the inverse of the support closure of `F`. -/
@[simp]
theorem tsupport_involution [IsTopologicalGroup Gf] (F : AdelicTestFunction I G Gf) :
    tsupport (toFunction I G Gf (involution I G Gf F)) = (tsupport (toFunction I G Gf F))⁻¹ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [tsupport, support_involution, ← inv_closure, tsupport]

/-- **The involution reverses convolution products**, `(F * F')^* = F'^* * F^*`, for a
left-invariant measure on `G` and a Haar measure on `Gf` with real volumes. -/
theorem involution_convolution [IsTopologicalGroup Gf] [T2Space Gf] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (ν : HaarMeasureWithValues ℂ Gf)
    (hν : ν.map (starRingEnd ℂ : ℂ →+ ℂ) = ν) (F F' : AdelicTestFunction I G Gf) :
    involution I G Gf (convolution μ ν F F') =
      convolution μ ν (involution I G Gf F') (involution I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul b k =>
      simp only [convolution_tmul, involution_tmul, LieTestFunction.involution_convolution,
        ν.involution_convolution hν]

section FiniteConvolution

variable [IsTopologicalGroup Gf] [T2Space Gf] {ν : HaarMeasureWithValues ℂ Gf}
  (hν : ν.map (starRingEnd ℂ : ℂ →+ ℂ) = ν) (k : compactlySupported ℂ Gf ℂ)
  (F : AdelicTestFunction I G Gf)

include hν

/-- `(k * F)^* = F^* * k^*` for a test function `k` on `Gf` and a Haar measure on `Gf` with real
volumes. -/
theorem involution_finiteConvolutionLeft :
    involution I G Gf (finiteConvolutionLeft ν k F) =
      finiteConvolutionRight ν (compactlySupported.involution ℂ Gf k) (involution I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp only [finiteConvolutionLeft_tmul, finiteConvolutionRight_tmul,
      involution_tmul, ν.involution_convolution hν]
  | add F F' h h' => simp only [map_add, h, h']

/-- `(F * k)^* = k^* * F^*` for a test function `k` on `Gf` and a Haar measure on `Gf` with real
volumes. -/
theorem involution_finiteConvolutionRight :
    involution I G Gf (finiteConvolutionRight ν k F) =
      finiteConvolutionLeft ν (compactlySupported.involution ℂ Gf k) (involution I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp only [finiteConvolutionLeft_tmul, finiteConvolutionRight_tmul,
      involution_tmul, ν.involution_convolution hν]
  | add F F' h h' => simp only [map_add, h, h']

end FiniteConvolution

end TauCeti.AdelicTestFunction
