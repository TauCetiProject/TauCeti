/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure

/-!
# Inner products of Sobolev sections

On a compact manifold `M` of dimension `n` without boundary, let `n < 2 s`, and let `W` be a smooth
real vector bundle with a smooth fibre metric. The pointwise inner product of two `H^s` sections of
`W` is an `H^s` function. This file records it as the continuous bilinear map

`H^s(W) × H^s(W) → H^s`, `(χ, φ) ↦ ⟪χ, φ⟫`,

the case of `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL` for the fibre metric
`Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`, as a bilinear section. Its identities with
the multiplication of sections by functions, `TauCeti.SquareChartPartition.sobolevSMulL`, are cases
of the linearity over `H^s` functions of the bilinear map induced by any smooth fibrewise bilinear
map (`TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_sobolevSMulL_left`).

## Main definitions

* `TauCeti.SquareChartPartition.sobolevInnerL`: the pointwise inner product of `H^s` sections.

## Main results

* `TauCeti.SquareChartPartition.toDistribution_sobolevInnerL`: on Sobolev sections given by locally
  integrable sections, it is the pointwise inner product.
* `TauCeti.SquareChartPartition.sobolevInnerL_eq_sobolevSMulL`: for functions, `⟪f, g⟫ = f g`.
* `TauCeti.SquareChartPartition.sobolevInnerL_sobolevSMulL_left`,
  `TauCeti.SquareChartPartition.sobolevInnerL_sobolevSMulL_right`: `⟪f χ, φ⟫ = ⟪χ, f φ⟫ = f ⟪χ, φ⟫`.
* `TauCeti.SquareChartPartition.sobolevInnerL_sobolevComplexStructureL_sobolevComplexStructureL`:
  multiplication by `i` preserves the pointwise inner product, `⟪i χ, i φ⟫ = ⟪χ, φ⟫`, for a fibre
  metric invariant under it.
* `TauCeti.SquareChartPartition.sobolevComplexStructureL_sobolevSMulL`: `i (f χ) = f (i χ)`.

## References

* M. E. Taylor, *Partial Differential Equations III*, 2nd ed., Springer, 2011, Chapter 13, §3
  (`H^s` is an algebra for `s > n / 2`).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) {s : ℝ}

/-! ### The pointwise inner product -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

/-- **The pointwise inner product of Sobolev sections.** On a compact manifold of dimension `n` and
for `n < 2 s`, the continuous bilinear map `H^s(W) × H^s(W) → H^s`, `(χ, φ) ↦ ⟪χ, φ⟫`, for a bundle
`W` with a smooth fibre metric. -/
def sobolevInnerL (hs : finrank ℝ E < 2 * s) :
    B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] A.sobolevSpace s :=
  B.sobolevBilinOfFinrankLtTwoMulL B A
    (ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, E) ∞ F W).toBilinearSection hs

variable {A B}

/-- If `χ` and `φ` are given by locally integrable sections `u` and `v`, then `⟪χ, φ⟫` is given by
the function `x ↦ ⟪u(x), v(x)⟫`. -/
theorem toDistribution_sobolevInnerL (hs : finrank ℝ E < 2 * s) {χ φ : B.sobolevSpace s}
    {u v : ∀ x, W x} (hu : LocallyIntegrableSection 𝓘(ℝ, E) F u)
    (hv : LocallyIntegrableSection 𝓘(ℝ, E) F v)
    (hχ : B.toDistribution s χ = ofSection 𝓘(ℝ, E) F u)
    (hφ : B.toDistribution s φ = ofSection 𝓘(ℝ, E) F v) :
    A.toDistribution s (A.sobolevInnerL B hs χ φ) =
      ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) fun x ↦ ⟪u x, v x⟫ := by
  rw [sobolevInnerL, B.toDistribution_sobolevBilinOfFinrankLtTwoMulL B A _ hs hu hv hχ hφ]
  simp only [ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner]

/-- On smooth sections, `TauCeti.SquareChartPartition.sobolevInnerL` is the pointwise inner
product. -/
@[simp]
theorem sobolevInnerL_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (σ τ : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    A.sobolevInnerL B hs (B.ofContMDiffSection s σ) (B.ofContMDiffSection s τ) =
      A.ofContMDiffSection s (((ContMDiffRiemannianMetric.ofInnerProductSpace 𝓘(ℝ, E) ∞ F
        W).toBilinearSection.clmApply σ).clmApply τ) :=
  B.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection B A _ hs σ τ

/-- The pointwise inner product of `H^s` sections is symmetric. -/
theorem sobolevInnerL_comm (hs : finrank ℝ E < 2 * s) (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs χ φ = A.sobolevInnerL B hs φ χ :=
  B.sobolevBilinOfFinrankLtTwoMulL_comm A
    (fun x v w ↦ by simp only [ContMDiffRiemannianMetric.toBilinearSection_apply,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner, real_inner_comm]) hs χ φ

/-- Functions come out of the first argument of the inner product: `⟪f χ, φ⟫ = f ⟪χ, φ⟫`. -/
theorem sobolevInnerL_sobolevSMulL_left (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s)
    (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs (A.sobolevSMulL B hs f χ) φ =
      A.sobolevSMulL A hs f (A.sobolevInnerL B hs χ φ) :=
  sobolevBilinOfFinrankLtTwoMulL_sobolevSMulL_left _ hs f χ φ

/-- Functions come out of the second argument of the inner product: `⟪χ, f φ⟫ = f ⟪χ, φ⟫`. -/
theorem sobolevInnerL_sobolevSMulL_right (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s)
    (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs χ (A.sobolevSMulL B hs f φ) =
      A.sobolevSMulL A hs f (A.sobolevInnerL B hs χ φ) := by
  rw [sobolevInnerL_comm, sobolevInnerL_sobolevSMulL_left, sobolevInnerL_comm]

end Inner

/-- For functions, the sections of the trivial line bundle, the pointwise inner product is the
product: `⟪f, g⟫ = f g`. -/
theorem sobolevInnerL_eq_sobolevSMulL (hs : finrank ℝ E < 2 * s) (f g : A.sobolevSpace s) :
    A.sobolevInnerL A hs f g = A.sobolevSMulL A hs f g := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  obtain ⟨u, hu, hf⟩ := A.exists_ofSection_eq_toDistribution hs0 f
  obtain ⟨v, hv, hg⟩ := A.exists_ofSection_eq_toDistribution hs0 g
  refine A.toDistribution_injective s ?_
  rw [toDistribution_sobolevInnerL hs hu hv hf.symm hg.symm,
    toDistribution_sobolevSMulL hs hu hv hf.symm hg.symm]
  congr 1
  ext x
  simp [mul_comm]

/-! ### Multiplication by `i` -/

section ComplexStructure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F] {W : M → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W]
  [VectorBundle ℝ F W] [VectorBundle ℂ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}

variable {A} in
/-- If the fibre metric of `W` is invariant under multiplication by `i`, then
`⟪i χ, i φ⟫ = ⟪χ, φ⟫` for all `χ, φ ∈ H^s(W)`, where `n < 2 s`. -/
theorem sobolevInnerL_sobolevComplexStructureL_sobolevComplexStructureL
    (hI : ∀ x (v w : W x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hs : finrank ℝ E < 2 * s) (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs (B.sobolevComplexStructureL s χ) (B.sobolevComplexStructureL s φ) =
      A.sobolevInnerL B hs χ φ := by
  refine (B.denseRange_ofContMDiffSection s).induction_on₂
    (p := fun χ φ ↦ A.sobolevInnerL B hs (B.sobolevComplexStructureL s χ)
      (B.sobolevComplexStructureL s φ) = A.sobolevInnerL B hs χ φ)
    (isClosed_eq ((A.sobolevInnerL B hs).continuous₂.comp
      (((B.sobolevComplexStructureL s).continuous.comp continuous_fst).prodMk
        ((B.sobolevComplexStructureL s).continuous.comp continuous_snd)))
      (A.sobolevInnerL B hs).continuous₂) (fun σ τ ↦ ?_) χ φ
  simp only [sobolevComplexStructureL_ofContMDiffSection, sobolevInnerL_ofContMDiffSection]
  congr 1
  ext x
  simp [hI]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W] in
variable {A} in
/-- Multiplication by `i` is linear over functions: `i (f χ) = f (i χ)` for `f ∈ H^s` and
`χ ∈ H^s(W)`, where `n < 2 s`. -/
theorem sobolevComplexStructureL_sobolevSMulL (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s)
    (χ : B.sobolevSpace s) :
    B.sobolevComplexStructureL s (A.sobolevSMulL B hs f χ) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s χ) := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun χ ↦ B.sobolevComplexStructureL s (A.sobolevSMulL B hs f χ) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s χ)) χ
    (isClosed_eq (B.sobolevComplexStructureL s ∘L A.sobolevSMulL B hs f).continuous
      (A.sobolevSMulL B hs f ∘L B.sobolevComplexStructureL s).continuous) fun σ ↦ ?_
  refine (A.denseRange_ofContMDiffSection s).induction_on
    (p := fun f ↦ B.sobolevComplexStructureL s (A.sobolevSMulL B hs f (B.ofContMDiffSection s σ)) =
      A.sobolevSMulL B hs f (B.sobolevComplexStructureL s (B.ofContMDiffSection s σ))) f
    (isClosed_eq (B.sobolevComplexStructureL s ∘L (A.sobolevSMulL B hs).flip _).continuous
      ((A.sobolevSMulL B hs).flip _).continuous) fun u ↦ ?_
  simp only [sobolevSMulL_ofContMDiffSection, sobolevComplexStructureL_ofContMDiffSection]
  congr 1
  ext x
  simp

end ComplexStructure

end TauCeti.SquareChartPartition
