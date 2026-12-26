/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution

/-!
# Convolution of adelic test functions in the finite variable

Let `ν` be a complex-valued Haar measure on a Hausdorff topological group `Gf`. A test function `k`
in `C_c^∞(Gf)` acts on `C_c^∞(G) ⊗ C_c^∞(Gf)` by convolution in the finite variable, on the left by
`k * (a ⊗ f) = a ⊗ (k * f)` and on the right by `(a ⊗ f) * k = a ⊗ (f * k)`. The two actions
commute, and they are compatible with the convolution of adelic test functions.

## Main definitions

* `TauCeti.AdelicTestFunction.finiteConvolutionLeft ν k`,
  `TauCeti.AdelicTestFunction.finiteConvolutionRight ν k`: `F ↦ k * F` and `F ↦ F * k`, linear in
  `k` as well.

## Main results

* `TauCeti.AdelicTestFunction.toFunction_finiteConvolutionLeft`,
  `TauCeti.AdelicTestFunction.toFunction_finiteConvolutionRight`: the values on `G × Gf` are given
  by convolution of the slices `F (g, ·)` with `k`.
* `TauCeti.AdelicTestFunction.finiteConvolutionLeft_finiteConvolutionLeft`,
  `TauCeti.AdelicTestFunction.finiteConvolutionRight_finiteConvolutionRight`:
  `k * (k' * F) = (k * k') * F` and `(F * k') * k = F * (k' * k)`.
* `TauCeti.AdelicTestFunction.finiteConvolutionLeft_finiteConvolutionRight`:
  `k * (F * k') = (k * F) * k'`.
* `TauCeti.AdelicTestFunction.finiteConvolutionLeft_convolution`,
  `TauCeti.AdelicTestFunction.finiteConvolutionRight_convolution`,
  `TauCeti.AdelicTestFunction.convolution_finiteConvolutionRight_left`:
  `k * (F * F') = (k * F) * F'`, `(F * F') * k = F * (F' * k)` and `(F * k) * F' = F * (k * F')`.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]
  [IsTopologicalGroup Gf] [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf)
  (k k' : compactlySupported ℂ Gf ℂ)

/-- Left convolution `F ↦ k * F` by a test function `k` on `Gf` in the finite variable, linear in
`k` and in `F`. -/
def finiteConvolutionLeft : compactlySupported ℂ Gf ℂ →ₗ[ℂ]
    AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  LinearMap.lTensorHom (LieTestFunction I G) ∘ₗ ν.convolution

/-- Right convolution `F ↦ F * k` by a test function `k` on `Gf` in the finite variable, linear in
`k` and in `F`. -/
def finiteConvolutionRight : compactlySupported ℂ Gf ℂ →ₗ[ℂ]
    AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  LinearMap.lTensorHom (LieTestFunction I G) ∘ₗ ν.convolution.flip

@[simp]
theorem finiteConvolutionLeft_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteConvolutionLeft ν k (a ⊗ₜ[ℂ] f) = a ⊗ₜ[ℂ] ν.convolution k f :=
  (rfl)

@[simp]
theorem finiteConvolutionRight_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteConvolutionRight ν k (a ⊗ₜ[ℂ] f) = a ⊗ₜ[ℂ] ν.convolution f k :=
  (rfl)

/-- The slices of `k * F` are the products of `k` with the slices of `F`. -/
@[simp]
theorem finiteSlice_finiteConvolutionLeft (g : G) (F : AdelicTestFunction I G Gf) :
    finiteSlice I Gf g (finiteConvolutionLeft ν k F) =
      ν.convolution k (finiteSlice I Gf g F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp only [finiteConvolutionLeft_tmul, finiteSlice_tmul, map_smul]
  | add F F' h h' => simp only [map_add, h, h']

/-- The slices of `F * k` are the products of the slices of `F` with `k`. -/
@[simp]
theorem finiteSlice_finiteConvolutionRight (g : G) (F : AdelicTestFunction I G Gf) :
    finiteSlice I Gf g (finiteConvolutionRight ν k F) =
      ν.convolution (finiteSlice I Gf g F) k := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    simp only [finiteConvolutionRight_tmul, finiteSlice_tmul, map_smul, LinearMap.smul_apply]
  | add F F' h h' => simp only [map_add, LinearMap.add_apply, h, h']

/-- The values of `k * F`: `(k * F) (g, h) = (k ⋆ F (g, ·)) h`. -/
@[simp]
theorem toFunction_finiteConvolutionLeft (F : AdelicTestFunction I G Gf) (g : G) (h : Gf) :
    toFunction I G Gf (finiteConvolutionLeft ν k F) (g, h) =
      (ν.convolution k (finiteSlice I Gf g F) : LocallyConstant Gf ℂ) h := by
  rw [← finiteSlice_apply, finiteSlice_finiteConvolutionLeft]

/-- The values of `F * k`: `(F * k) (g, h) = (F (g, ·) ⋆ k) h`. -/
@[simp]
theorem toFunction_finiteConvolutionRight (F : AdelicTestFunction I G Gf) (g : G) (h : Gf) :
    toFunction I G Gf (finiteConvolutionRight ν k F) (g, h) =
      (ν.convolution (finiteSlice I Gf g F) k : LocallyConstant Gf ℂ) h := by
  rw [← finiteSlice_apply, finiteSlice_finiteConvolutionRight]

/-- Left convolution is a left action: `k * (k' * F) = (k * k') * F`. -/
theorem finiteConvolutionLeft_finiteConvolutionLeft (F : AdelicTestFunction I G Gf) :
    finiteConvolutionLeft ν k (finiteConvolutionLeft ν k' F) =
      finiteConvolutionLeft ν (ν.convolution k k') F :=
  ext_finiteSlice fun g ↦ by simp only [finiteSlice_finiteConvolutionLeft, ν.convolution_assoc]

/-- Right convolution is a right action: `(F * k') * k = F * (k' * k)`. -/
theorem finiteConvolutionRight_finiteConvolutionRight (F : AdelicTestFunction I G Gf) :
    finiteConvolutionRight ν k (finiteConvolutionRight ν k' F) =
      finiteConvolutionRight ν (ν.convolution k' k) F :=
  ext_finiteSlice fun g ↦ by simp only [finiteSlice_finiteConvolutionRight, ν.convolution_assoc]

/-- Left and right convolution in the finite variable commute: `k * (F * k') = (k * F) * k'`. -/
theorem finiteConvolutionLeft_finiteConvolutionRight (F : AdelicTestFunction I G Gf) :
    finiteConvolutionLeft ν k (finiteConvolutionRight ν k' F) =
      finiteConvolutionRight ν k' (finiteConvolutionLeft ν k F) :=
  ext_finiteSlice fun g ↦ by
    simp only [finiteSlice_finiteConvolutionLeft, finiteSlice_finiteConvolutionRight,
      ν.convolution_assoc]

/-! ### Compatibility with the convolution of adelic test functions -/

section Convolution

variable [Group G] [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- `k * (F * F') = (k * F) * F'`. -/
theorem finiteConvolutionLeft_convolution (F F' : AdelicTestFunction I G Gf) :
    finiteConvolutionLeft ν k (convolution μ ν F F') =
      convolution μ ν (finiteConvolutionLeft ν k F) F' := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b l => simp only [convolution_tmul, finiteConvolutionLeft_tmul, ν.convolution_assoc]

/-- `(F * F') * k = F * (F' * k)`. -/
theorem finiteConvolutionRight_convolution (F F' : AdelicTestFunction I G Gf) :
    finiteConvolutionRight ν k (convolution μ ν F F') =
      convolution μ ν F (finiteConvolutionRight ν k F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b l => simp only [convolution_tmul, finiteConvolutionRight_tmul, ν.convolution_assoc]

/-- `(F * k) * F' = F * (k * F')`. -/
theorem convolution_finiteConvolutionRight_left (F F' : AdelicTestFunction I G Gf) :
    convolution μ ν (finiteConvolutionRight ν k F) F' =
      convolution μ ν F (finiteConvolutionLeft ν k F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b l => simp only [convolution_tmul, finiteConvolutionLeft_tmul,
        finiteConvolutionRight_tmul, ν.convolution_assoc]

end Convolution

end TauCeti.AdelicTestFunction
