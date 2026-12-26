/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth

/-!
# Products and inner products of Sobolev sections

On a compact manifold `M` of dimension `n` without boundary, let `n < 2 s`. The Sobolev space `H^s`
of functions is then an algebra, and for a smooth real vector bundle `V` the space `H^s(V)` is a
module over it. If `W` carries a smooth fibre metric, the pointwise inner product of two `H^s`
sections of `W` is an `H^s` function. This file records these two products as continuous bilinear
maps

`H^s × H^s(V) → H^s(V)`, `(f, χ) ↦ f χ`, and `H^s(W) × H^s(W) → H^s`, `(χ, φ) ↦ ⟪χ, φ⟫`,

the cases of `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL` for the fibrewise
bilinear maps `TauCeti.smulSection` and the fibre metric
`Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`, as a bilinear section. Functions are
sections of the trivial line bundle, so for `V` the trivial line the first map is the multiplication
of `H^s`.
Identities between them hold by density of the smooth sections.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevSMulL`: the product of an `H^s` function and an `H^s`
  section.
* `TauCeti.SquareChartPartition.sobolevInnerL`: the pointwise inner product of `H^s` sections.

## Main results

* `TauCeti.SquareChartPartition.toDistribution_sobolevSMulL`,
  `TauCeti.SquareChartPartition.toDistribution_sobolevInnerL`: on Sobolev sections given by locally
  integrable sections, the two maps are the pointwise product and inner product.
* `TauCeti.SquareChartPartition.sobolevSMulL_sobolevSMulL`,
  `TauCeti.SquareChartPartition.sobolevSMulL_ofContMDiffSection_of_forall_eq`: `H^s(V)` is a module
  over `H^s`, on which the constant functions act by scalar multiplication.
* `TauCeti.SquareChartPartition.sobolevInnerL_sobolevSMulL_right`: `⟪χ, f φ⟫ = f ⟪χ, φ⟫`.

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

/-! ### Multiplication by functions -/

section Smul

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

/-- **The product of a Sobolev function and a Sobolev section.** On a compact manifold of dimension
`n` and for `n < 2 s`, the continuous bilinear map `H^s × H^s(V) → H^s(V)`, `(f, χ) ↦ f χ`. -/
def sobolevSMulL (hs : finrank ℝ E < 2 * s) :
    A.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  A.sobolevBilinOfFinrankLtTwoMulL B B (smulSection 𝓘(ℝ, E) F V ∞) hs

variable {A B}

/-- If `f` and `χ` are given by a locally integrable function `u` and a locally integrable section
`v`, then `f χ` is given by the section `x ↦ u(x) v(x)`. -/
theorem toDistribution_sobolevSMulL (hs : finrank ℝ E < 2 * s) {f : A.sobolevSpace s}
    {χ : B.sobolevSpace s} {u : M → ℝ} {v : ∀ x, V x}
    (hu : LocallyIntegrableSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u)
    (hv : LocallyIntegrableSection 𝓘(ℝ, E) F v)
    (hf : A.toDistribution s f = ofSection 𝓘(ℝ, E) ℝ (W := Trivial M ℝ) u)
    (hχ : B.toDistribution s χ = ofSection 𝓘(ℝ, E) F v) :
    B.toDistribution s (A.sobolevSMulL B hs f χ) = ofSection 𝓘(ℝ, E) F fun x ↦ u x • v x := by
  rw [sobolevSMulL, A.toDistribution_sobolevBilinOfFinrankLtTwoMulL B B _ hs hu hv hf hχ]
  simp only [smulSection_apply]

/-- On smooth functions and sections, `TauCeti.SquareChartPartition.sobolevSMulL` is the pointwise
product. -/
@[simp]
theorem sobolevSMulL_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (f : Cₛ^∞⟮𝓘(ℝ, E); ℝ, Trivial M ℝ⟯) (σ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevSMulL B hs (A.ofContMDiffSection s f) (B.ofContMDiffSection s σ) =
      B.ofContMDiffSection s (((smulSection 𝓘(ℝ, E) F V ∞).clmApply f).clmApply σ) := by
  refine B.toDistribution_injective s ?_
  rw [toDistribution_sobolevSMulL hs (f.contMDiff.continuous.locallyIntegrableSection _)
    (σ.contMDiff.continuous.locallyIntegrableSection _) (A.toDistribution_ofContMDiffSection s f)
    (B.toDistribution_ofContMDiffSection s σ), toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

/-- The multiplication of `H^s` functions is commutative. -/
theorem sobolevSMulL_comm (hs : finrank ℝ E < 2 * s) (f g : A.sobolevSpace s) :
    A.sobolevSMulL A hs f g = A.sobolevSMulL A hs g f :=
  A.sobolevBilinOfFinrankLtTwoMulL_comm A (fun x v w ↦ by simp [mul_comm]) hs f g

/-- **Associativity**: `f (g χ) = (f g) χ` for `f, g ∈ H^s` and `χ ∈ H^s(V)`. -/
theorem sobolevSMulL_sobolevSMulL (hs : finrank ℝ E < 2 * s) (f g : A.sobolevSpace s)
    (χ : B.sobolevSpace s) :
    A.sobolevSMulL B hs f (A.sobolevSMulL B hs g χ) =
      A.sobolevSMulL B hs (A.sobolevSMulL A hs f g) χ := by
  -- Both sides are continuous in the three variables, and agree on smooth sections.
  set S := A.sobolevSMulL B hs
  set S' := A.sobolevSMulL A hs
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun χ ↦ S f (S g χ) = S (S' f g) χ) χ
    (isClosed_eq ((S f).continuous.comp (S g).continuous) (S (S' f g)).continuous) fun σ ↦ ?_
  refine (A.denseRange_ofContMDiffSection s).induction_on₂
    (p := fun f g ↦ S f (S g (B.ofContMDiffSection s σ)) = S (S' f g) (B.ofContMDiffSection s σ))
    (isClosed_eq (S.continuous₂.comp (continuous_fst.prodMk
      ((S.flip _).continuous.comp continuous_snd)))
      ((S.flip _).continuous.comp S'.continuous₂)) (fun u v ↦ ?_) f g
  simp only [S, S', sobolevSMulL_ofContMDiffSection]
  congr 1
  ext x
  simp [smul_smul, mul_comm]

/-- **Constant functions** act by scalar multiplication: if the smooth function `v` takes the
constant value `c`, then `v χ = c χ`. For `c = 1` this is the unit law. -/
theorem sobolevSMulL_ofContMDiffSection_of_forall_eq (hs : finrank ℝ E < 2 * s)
    {v : Cₛ^∞⟮𝓘(ℝ, E); ℝ, Trivial M ℝ⟯} {c : ℝ} (hv : ∀ x, v x = c) (χ : B.sobolevSpace s) :
    A.sobolevSMulL B hs (A.ofContMDiffSection s v) χ = c • χ := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun χ ↦ A.sobolevSMulL B hs (A.ofContMDiffSection s v) χ = c • χ) χ
    (isClosed_eq (A.sobolevSMulL B hs _).continuous (continuous_const_smul c)) fun σ ↦ ?_
  rw [sobolevSMulL_ofContMDiffSection, ← map_smul]
  congr 1
  ext x
  simp [hv]

end Smul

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
        W).toBilinearSection.clmApply σ).clmApply τ) := by
  refine A.toDistribution_injective s ?_
  rw [toDistribution_sobolevInnerL hs (σ.contMDiff.continuous.locallyIntegrableSection _)
    (τ.contMDiff.continuous.locallyIntegrableSection _) (B.toDistribution_ofContMDiffSection s σ)
    (B.toDistribution_ofContMDiffSection s τ), toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

/-- The pointwise inner product of `H^s` sections is symmetric. -/
theorem sobolevInnerL_comm (hs : finrank ℝ E < 2 * s) (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs χ φ = A.sobolevInnerL B hs φ χ :=
  B.sobolevBilinOfFinrankLtTwoMulL_comm A
    (fun x v w ↦ by simp only [ContMDiffRiemannianMetric.toBilinearSection_apply,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner, real_inner_comm]) hs χ φ

/-- Functions come out of the second argument of the inner product: `⟪χ, f φ⟫ = f ⟪χ, φ⟫`. -/
theorem sobolevInnerL_sobolevSMulL_right (hs : finrank ℝ E < 2 * s) (f : A.sobolevSpace s)
    (χ φ : B.sobolevSpace s) :
    A.sobolevInnerL B hs χ (A.sobolevSMulL B hs f φ) =
      A.sobolevSMulL A hs f (A.sobolevInnerL B hs χ φ) := by
  -- Both sides are continuous in the three variables, and agree on smooth sections.
  set I := A.sobolevInnerL B hs
  set S := A.sobolevSMulL B hs
  set S' := A.sobolevSMulL A hs
  refine (A.denseRange_ofContMDiffSection s).induction_on
    (p := fun f ↦ I χ (S f φ) = S' f (I χ φ)) f
    (isClosed_eq (I χ ∘L S.flip φ).continuous (S'.flip (I χ φ)).continuous) fun f ↦ ?_
  refine (B.denseRange_ofContMDiffSection s).induction_on₂
    (p := fun χ φ ↦ I χ (S (A.ofContMDiffSection s f) φ) = S' (A.ofContMDiffSection s f) (I χ φ))
    (isClosed_eq (I.continuous₂.comp (continuous_fst.prodMk ((S _).continuous.comp
      continuous_snd))) ((S' _).continuous.comp I.continuous₂)) (fun σ τ ↦ ?_) χ φ
  simp only [I, S, S', sobolevSMulL_ofContMDiffSection, sobolevInnerL_ofContMDiffSection]
  congr 1
  ext x
  simp

end Inner

end TauCeti.SquareChartPartition
