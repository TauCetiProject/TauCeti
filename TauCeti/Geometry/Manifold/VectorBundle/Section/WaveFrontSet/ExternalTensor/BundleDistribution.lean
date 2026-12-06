/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Gluing

/-!
# External tensor products of distributional sections of vector bundles

Let `M` and `N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces `E` and `E'`, with `M × N` given the Euclidean product model `I.prodWithLp J`, and let `V`
over `M` and `W` over `N` be smooth real vector bundles of finite rank. For distributional sections
`S` of `V` and `T` of `W` (`TauCeti.BundleDistribution`), this file constructs their **external
tensor product** `S ⊠ T` (`TauCeti.BundleDistribution.bundleTensorProduct`), a distributional
section of the external tensor product bundle `V ⊠ W` (`TauCeti.ExternalTensor`), whose fibre at
`(x, y)` is `V x ⊗ W y`. This is the tensor product of distributions (Hörmander I, Theorem 5.1.1
and §6.3) for distributional sections of vector bundles; the scalar case is
`TauCeti.BundleDistribution.tensorProduct`.

The external tensor product is characterized by contraction with external tensor products of
covector fields. Smooth sections `α` of `V* = Hom(V, ℝ)` and `β` of `W*` give the covector field
`α ⊠ β` of `V ⊠ W`, `v ⊗ w ↦ α v * β w` (`TauCeti.externalTensorCovector`, smooth by
`TauCeti.contMDiff_externalTensorCovector`). Then

`⟨S ⊠ T, α ⊠ β⟩ = ⟨S, α⟩ ⊗ ⟨T, β⟩`

for all such `α` and `β`
(`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_bundleTensorProduct`), and this
determines `S ⊠ T` (`TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`). The external tensor
product is bilinear. Its wave front set obeys Hörmander's bound (Hörmander I, Theorem 8.2.9)

`WF(S ⊠ T) ⊆ WF(S) ⊠ WF(T)`,

for the tensor cone `Γ₁ ⊠ Γ₂` (`TauCeti.BundleDistribution.tensorCone`) of the nonzero covectors
`ζ` at `(x, y)` whose restrictions to `T_x M` and `T_y N` are each `0` or a covector of `Γ₁` or
`Γ₂` (`TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`). The cone depends only
on `Γ₁` and `Γ₂`, so `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂` give `WF(S ⊠ T) ⊆ Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset_tensorCone`), the fixed target
cone of the external tensor product on Hörmander's spaces `𝓓'_Γ`.

## The construction

Take cut-off frames `eᵢ = ψ t⁻¹ bᵢ` of `V` near a point `x` and `fⱼ = ψ' t'⁻¹ cⱼ` of `W` near `y`,
with cut-off dual frames `εⁱ` and `φʲ` (`TauCeti.FrameCutoff`). The external tensor products
`eᵢ ⊠ fⱼ` and `εⁱ ⊠ φʲ` satisfy `∑ᵢⱼ (εⁱ ⊠ φʲ)(u) eᵢ ⊠ fⱼ = ψ(x')² ψ'(y')² u` for
`u ∈ V x' ⊗ W y'`. Over the open set where `ψ ∘ pr₁ = ψ' ∘ pr₂ = 1` the external tensor product is

`∑ᵢⱼ (⟨S, εⁱ⟩ ⊗ ⟨T, φʲ⟩) eᵢ ⊠ fⱼ`,

the scalar tensor products of the contractions spread along the frame `eᵢ ⊠ fⱼ` of `V ⊠ W`.
Contracted with `α ⊠ β`, this is `∑ᵢⱼ (α(eᵢ) ⟨S, εⁱ⟩) ⊗ (β(fⱼ) ⟨T, φʲ⟩)`, since multiplying a
scalar tensor product by `(x, y) ↦ f x g y` multiplies its factors by `f` and `g`
(`TauCeti.BundleDistribution.smulLeftDualCLM_tensorProduct`), and the scalar tensor product is
bilinear. As `∑ᵢ α(eᵢ) ⟨S, εⁱ⟩ = ψ² ⟨S, α⟩`
(`TauCeti.FrameCutoff.sum_smulLeftDualCLM_mapCLM_dualFrame`), it is
`(ψ² ⊠ ψ'²) (⟨S, α⟩ ⊗ ⟨T, β⟩)`, which is `⟨S, α⟩ ⊗ ⟨T, β⟩` where both cutoffs are `1`.
Expanding a test in the frame of a second pair of cutoffs then shows that the local products of two
pairs agree on their overlap, so they glue (`TauCeti.BundleTest.glue`) to `S ⊠ T`. Near each point
the wave front set of `S ⊠ T` is that of a finite sum of scalar tensor products
`⟨S, εⁱ⟩ ⊗ ⟨T, φʲ⟩` spread along smooth sections, so the scalar bound
`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone` applies, since
contractions do not enlarge wave front sets.

## Main declarations

* `TauCeti.externalTensorCovector`, `TauCeti.contMDiff_externalTensorCovector`: the covector field
  `α ⊠ β` of `V ⊠ W`.
* `TauCeti.BundleDistribution.bundleTensorProduct`: the external tensor product `S ⊠ T`, a
  distributional section of `V ⊠ W`.
* `TauCeti.BundleDistribution.mapCLM_externalTensorCovector_bundleTensorProduct`,
  `TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`: `⟨S ⊠ T, α ⊠ β⟩ = ⟨S, α⟩ ⊗ ⟨T, β⟩`, and
  this characterizes `S ⊠ T`.
* `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`,
  `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset_tensorCone`: Hörmander's
  bound for the wave front set of `S ⊠ T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions), §6.3 (distributions on
  manifolds, with values in vector bundles) and Theorem 8.2.9 (the wave front set of a tensor
  product).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace WithLp
open scoped ContDiff Manifold Topology CompactConvergenceCLM TensorProduct

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]

/-! ### External tensor products of covector fields -/

section Covector

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [T2Space N] [IsManifold J ∞ N]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V I]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [ContMDiffVectorBundle ∞ F' W J] in
/-- The **external tensor product of covector fields** `α` of `V` and `β` of `W`: the covector
field of `V ⊠ W` sending `v ⊗ w ∈ V x ⊗ W y` to `α x v * β y w`. -/
def externalTensorCovector (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) :
    ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p :=
  bundleTensorCovector (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W) (fun p ↦ α p.1) (fun p ↦ β p.2) p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [T2Space N] [IsManifold J ∞ N]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V I]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [ContMDiffVectorBundle ∞ F' W J] in
/-- `α ⊠ β` sends the pure tensor `v ⊗ w ∈ V x ⊗ W y` to `α x v * β y w`. -/
@[simp]
theorem externalTensorCovector_tmul (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorCovector α β p (v ⊗ₜ w : ExternalTensor ℝ V W p) = α p.1 v * β p.2 w :=
  bundleTensorCovector_tmul (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W) _ _ p v w

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [T2Space N] [IsManifold J ∞ N]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [ContMDiffVectorBundle ∞ F V I]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [ContMDiffVectorBundle ∞ F' W J] in
/-- At each point, the external tensor product of covector fields is the map
`v ⊗ w ↦ α x v * β y w` of `TauCeti.ExternalTensor.liftMul`. -/
theorem externalTensorCovector_eq_liftMul (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) :
    externalTensorCovector α β p = ExternalTensor.liftMul (A := ℝ) (α p.1) (β p.2) := by
  -- Both sides take the value `α v * β w` on pure tensors `v ⊗ w` of `V p.1 ⊗ W p.2`.
  have key (v : V p.1) (w : W p.2) :
      externalTensorCovector α β p (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) =
        ExternalTensor.liftMul (A := ℝ) (α p.1) (β p.2) (v ⊗ₜ[ℝ] w) := by
    rw [externalTensorCovector_tmul, ExternalTensor.liftMul_tmul]
  exact ContinuousLinearMap.coe_injective <| TensorProduct.ext' key

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The external tensor product of smooth covector fields is a smooth covector field of `V ⊠ W`,
for the Euclidean product model of `M × N`. -/
theorem contMDiff_externalTensorCovector {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))) :
    ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p) p
        (externalTensorCovector α β p)) :=
  contMDiff_bundleTensorCovector (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    (Bundle.Pullback.contMDiff_dual_comp (fstWithLp I M J N) hα)
    (Bundle.Pullback.contMDiff_dual_comp (sndWithLp I M J N) hβ)

end Covector

/-! ### External tensor products of cut-off frames -/

namespace FrameCutoff

/-- The external tensor product `eᵢ ⊠ fⱼ` of the cut-off frames of a pair of frame cutoffs of `V`
and `W`, a smooth section of `V ⊠ W` for the Euclidean product model of `M × N`. -/
private def externalTensorFrame (d : FrameCutoff I F V × FrameCutoff J F' W)
    (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ F')) :
    Cₛ^∞⟮I.prodWithLp J; ProjectiveTensor ℝ F F', ExternalTensor ℝ V W⟯ :=
  ContMDiffSection.toTransContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm
    ((d.1.frame i).externalTensor (d.2.frame j))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N] in
private theorem externalTensorFrame_apply (d : FrameCutoff I F V × FrameCutoff J F' W)
    (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ F')) (p : M × N) :
    externalTensorFrame d i j p =
      (d.1.frame i p.1 ⊗ₜ d.2.frame j p.2 : ExternalTensor ℝ V W p) := by
  simp [externalTensorFrame]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N] in
/-- **Expansion in a pair of cut-off frames.** The frames `eᵢ ⊠ fⱼ` and the dual frames
`εⁱ ⊠ φʲ` of a pair of cutoffs `ψ`, `ψ'` reproduce a vector of `V ⊠ W` at `p` up to the factor
`ψ(p.1)² ψ'(p.2)²`. -/
private theorem sum_sum_externalTensorCovector_smul_externalTensorFrame
    (d : FrameCutoff I F V × FrameCutoff J F' W) (p : M × N) (u : ExternalTensor ℝ V W p) :
    ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p u •
        externalTensorFrame d i j p = (d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • u := by
  -- The pure tensors of the fibre `(fst*V) p ⊗ (snd*W) p` are those of `V p.1 ⊗ W p.2`, in which
  -- the frame expansions of `V` and `W` are stated.
  have key (v : V p.1) (w : W p.2) :
      ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p
          (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) • externalTensorFrame d i j p =
        (d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) := by
    have hv := d.1.sum_dualFrame_smul_frame p.1 v
    have hw := d.2.sum_dualFrame_smul_frame p.2 w
    calc ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p
            (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) • externalTensorFrame d i j p
        = ∑ i, ∑ j, ((d.1.dualFrame i p.1 v • d.1.frame i p.1) ⊗ₜ[ℝ]
            (d.2.dualFrame j p.2 w • d.2.frame j p.2) : ExternalTensor ℝ V W p) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [externalTensorCovector_tmul, externalTensorFrame_apply,
              ExternalTensor.smul_tmul_smul]
      _ = ((∑ i, d.1.dualFrame i p.1 v • d.1.frame i p.1) ⊗ₜ[ℝ]
            (∑ j, d.2.dualFrame j p.2 w • d.2.frame j p.2) : ExternalTensor ℝ V W p) := by
          -- The sums are taken in `V p.1` and `W p.2`, the factors of the fibre only up to
          -- unfolding the pullbacks, hence `erw`.
          erw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          erw [TensorProduct.tmul_sum]
      _ = ((d.1.cutoff p.1 ^ 2 • v) ⊗ₜ[ℝ] (d.2.cutoff p.2 ^ 2 • w) : ExternalTensor ℝ V W p) :=
          congrArg₂ (fun a b ↦ (a ⊗ₜ[ℝ] b : ExternalTensor ℝ V W p)) hv hw
      _ = _ := ExternalTensor.smul_tmul_smul _ _ v w
  induction u using TensorProduct.inductionOn with
  | tmul v w => exact key v w
  | add u u' hu hu' =>
    simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, hu, hu']

end FrameCutoff

/-! ### The external tensor product over the domain of a pair of cut-off frames -/

namespace BundleDistribution

open BundleTest FrameCutoff

variable [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W)

/-- The external tensor product over the domain of a pair `d` of cut-off frames of `V` and `W`:
`∑ᵢⱼ (⟨S, εⁱ⟩ ⊗ ⟨T, φʲ⟩) eᵢ ⊠ fⱼ`, for the cut-off frames `eᵢ`, `fⱼ` and dual frames `εⁱ`,
`φʲ`. -/
private def localTensor (d : FrameCutoff I F V × FrameCutoff J F' W) :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  ∑ i, ∑ j, mapCLM (contMDiff_toSpanSingletonSection (externalTensorFrame d i j))
    ((mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct (mapCLM (d.2.contMDiff_dualFrame j) T))

/-- **The local external tensor product on contracted tests.** Over the set where the cutoffs of a
pair of cut-off frames are both `1`, the local external tensor product contracted with `α ⊠ β` is
the tensor product of the contractions of `S` with `α` and of `T` with `β`. -/
private theorem localTensor_precompCLM (d : FrameCutoff I F V × FrameCutoff J F' W)
    {α : ∀ x, V x →L[ℝ] Trivial M ℝ x} {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y)))
    (φ : DualDensityTest (I.prodWithLp J) (M × N) ℝ (Trivial (M × N) ℝ))
    (hφ : ∀ p, φ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) :
    localTensor S T d (precompCLM (contMDiff_externalTensorCovector hα hβ) φ) =
      (mapCLM hα S).tensorProduct (mapCLM hβ T) φ := by
  set A := fun i ↦ BundleTest.smulLeftDualCLM (contractSection hα (d.1.frame i))
    (mapCLM (d.1.contMDiff_dualFrame i) S)
  set B := fun j ↦ BundleTest.smulLeftDualCLM (contractSection hβ (d.2.frame j))
    (mapCLM (d.2.contMDiff_dualFrame j) T)
  -- Each term of the local external tensor product is the tensor product of the weighted
  -- contractions.
  have hterm (i j) : (mapCLM (contMDiff_toSpanSingletonSection (externalTensorFrame d i j))
      ((mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct
        (mapCLM (d.2.contMDiff_dualFrame j) T)))
        (precompCLM (contMDiff_externalTensorCovector hα hβ) φ) =
      tensorProduct (A i) (B j) φ := by
    rw [mapCLM_apply, BundleTest.precompCLM_toSpanSingletonSection_precompCLM,
      ← BundleTest.smulLeftDualCLM_apply, smulLeftDualCLM_tensorProduct _ _ _ _ _ fun p ↦ ?_]
    simp [contractSection_apply, externalTensorFrame_apply]
  -- Summing, the weighted contractions add up to `ψ² ⟨S, α⟩` and `ψ'² ⟨T, β⟩`.
  have hA : ∑ i, A i = BundleTest.smulLeftDualCLM (d.1.cutoff * d.1.cutoff) (mapCLM hα S) :=
    d.1.sum_smulLeftDualCLM_mapCLM_dualFrame hα S
  have hB : ∑ j, B j = BundleTest.smulLeftDualCLM (d.2.cutoff * d.2.cutoff) (mapCLM hβ T) :=
    d.2.sum_smulLeftDualCLM_mapCLM_dualFrame hβ T
  calc localTensor S T d (precompCLM (contMDiff_externalTensorCovector hα hβ) φ)
      = ∑ i, ∑ j, tensorProduct (A i) (B j) φ := by
        simp only [localTensor, _root_.sum_apply, hterm]
    _ = (tensorProduct (∑ i, A i) (∑ j, B j)) φ := by
        rw [sum_tensorProduct, _root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tensorProduct_sum, _root_.sum_apply]
    _ = BundleTest.smulLeftDualCLM ((d.1.cutoff * d.1.cutoff).comp (fstWithLp I M J N) *
          (d.2.cutoff * d.2.cutoff).comp (sndWithLp I M J N))
          ((mapCLM hα S).tensorProduct (mapCLM hβ T)) φ := by
        rw [hA, hB, smulLeftDualCLM_tensorProduct _ _ (d.1.cutoff * d.1.cutoff)
          (d.2.cutoff * d.2.cutoff) _ fun p ↦ by simp]
    _ = _ := by
        rw [BundleTest.smulLeftDualCLM_apply]
        congr 1
        refine BundleTest.ext fun p ↦ ?_
        rw [BundleTest.smulLeftCLM_apply]
        by_cases hp : φ p = 0
        · simp [hp]
        · simp [(hφ p hp).1, (hφ p hp).2]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless]
  [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- **Expansion in a pair of cut-off frames.** Where the cutoffs of a pair of cut-off frames are
both `1`, a dual-density test of `V ⊠ W` is the sum over the frames of its contractions with
`eᵢ ⊠ fⱼ`, spread back along `εⁱ ⊠ φʲ`. -/
private theorem sum_sum_precompCLM_externalTensorCovector
    (d : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : ∀ p, τ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) :
    ∑ i, ∑ j, precompCLM (contMDiff_externalTensorCovector (d.1.contMDiff_dualFrame i)
        (d.2.contMDiff_dualFrame j)) (precompCLM (contMDiff_toSpanSingletonSection
          (externalTensorFrame d i j)) τ) = τ := by
  refine BundleTest.ext fun p ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply,
    precompCLM_apply, ContinuousLinearMap.comp_apply, toSpanSingletonSection_apply]
  simp_rw [← map_sum]
  calc τ p (∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p u •
        externalTensorFrame d i j p)
      = τ p ((d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • u) := by
        rw [sum_sum_externalTensorCovector_smul_externalTensorFrame]
    _ = τ p u := by
        by_cases hp : τ p = 0
        · rw [hp, _root_.zero_apply, _root_.zero_apply]
        · rw [(hτ p hp).1, (hτ p hp).2, one_pow, one_mul, one_smul]

/-- **Compatibility of local external tensor products.** On the tests supported where the cutoffs
of two pairs of cut-off frames are all `1`, their local external tensor products agree. -/
private theorem localTensor_eq_localTensor (d d' : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : ∀ p, τ p ≠ 0 →
      (d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) ∧ d'.1.cutoff p.1 = 1 ∧ d'.2.cutoff p.2 = 1) :
    localTensor S T d τ = localTensor S T d' τ := by
  conv_lhs => rw [← sum_sum_precompCLM_externalTensorCovector d' τ fun p hp ↦ (hτ p hp).2]
  simp only [map_sum]
  conv_rhs => rw [localTensor, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localTensor_precompCLM S T d _ _ _ fun p hp ↦
    (hτ p fun h0 ↦ hp (precompCLM_apply_eq_zero _ h0)).1, mapCLM_apply]

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless] in
/-- The open set of `M × N` where the cutoffs of a pair of cut-off frames are both `1`. -/
private def frameSet (d : FrameCutoff I F V × FrameCutoff J F' W) : Opens (M × N) :=
  ⟨interior {x | d.1.cutoff x = 1} ×ˢ interior {y | d.2.cutoff y = 1},
    isOpen_interior.prod isOpen_interior⟩

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [∀ x, Module ℝ (V x)] [∀ y, Module ℝ (W y)]
  [∀ x, AddCommGroup (V x)] [∀ y, AddCommGroup (W y)] in
variable (I J F V F' W) in
/-- The sets of the pairs of cut-off frames cover `M × N`. -/
private theorem iSup_frameSet :
    ⨆ d : FrameCutoff I F V × FrameCutoff J F' W, frameSet d = ⊤ := by
  refine top_le_iff.1 fun p _ ↦ ?_
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V p.1
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := J) F' W p.2
  exact Opens.mem_iSup.2 ⟨(d₁, d₂), hd₁, hd₂⟩

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [∀ x, Module ℝ (V x)] [∀ y, Module ℝ (W y)]
  [∀ x, AddCommGroup (V x)] [∀ y, AddCommGroup (W y)] in
/-- A test supported in the set of a pair of cut-off frames sits where both cutoffs are `1`. -/
private theorem eq_one_of_tsupport_subset {d : FrameCutoff I F V × FrameCutoff J F' W}
    {U : M × N → Type*} [∀ p, Zero (U p)] {τ : (p : M × N) → U p}
    (hτ : closure {p | τ p ≠ 0} ⊆ frameSet d) {p : M × N} (hp : τ p ≠ 0) :
    d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1 :=
  ⟨interior_subset (hτ (subset_closure hp)).1, interior_subset (hτ (subset_closure hp)).2⟩

/-- The local external tensor products agree on the tests supported in the overlaps of the sets
of their pairs of cut-off frames. -/
private theorem localTensor_compatible (d d' : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : closure {p | τ p ≠ 0} ⊆ (frameSet d : Set (M × N)) ∩ frameSet d') :
    localTensor S T d τ = localTensor S T d' τ :=
  localTensor_eq_localTensor S T d d' τ fun _ hp ↦
    ⟨eq_one_of_tsupport_subset (hτ.trans inter_subset_left) hp,
      eq_one_of_tsupport_subset (hτ.trans inter_subset_right) hp⟩

/-! ### The external tensor product -/

/-- **The external tensor product of distributional sections** (Hörmander I, Theorem 5.1.1 and
§6.3, for distributional sections of vector bundles). For distributional sections `S` of `V` over
`M` and `T` of `W` over `N`, `S ⊠ T` is the distributional section of `V ⊠ W` over `M × N`, with
the Euclidean product model, whose contraction with the external tensor product `α ⊠ β` of smooth
covector fields of `V` and `W` is the tensor product `⟨S, α⟩ ⊗ ⟨T, β⟩` of the scalar contractions
(`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_bundleTensorProduct`,
`TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`). Near each point it is
`∑ᵢⱼ (⟨S, εⁱ⟩ ⊗ ⟨T, φʲ⟩) eᵢ ⊠ fⱼ` for local frames `eᵢ` of `V` and `fⱼ` of `W` with dual frames
`εⁱ` and `φʲ`. -/
def bundleTensorProduct :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  BundleTest.glue (iSup_frameSet I J F V F' W) (localTensor_compatible S T)

variable {S T}

/-- **The external tensor product contracted with an external tensor product of covector
fields.** For smooth covector fields `α` of `V` and `β` of `W`, the contraction of `S ⊠ T` with
`α ⊠ β` is the tensor product of the contractions `⟨S, α⟩` and `⟨T, β⟩`. -/
@[simp]
theorem mapCLM_externalTensorCovector_bundleTensorProduct {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))) :
    mapCLM (contMDiff_externalTensorCovector hα hβ) (S.bundleTensorProduct T) =
      (mapCLM hα S).tensorProduct (mapCLM hβ T) := by
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I J F V F' W) fun d φ hφ ↦ ?_
  rw [mapCLM_apply, bundleTensorProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d,
    localTensor_precompCLM S T d hα hβ φ fun p hp ↦ eq_one_of_tsupport_subset hφ hp]
  refine (closure_mono fun p hp ↦ ?_).trans hφ
  -- A contraction of `φ` vanishes where `φ` does.
  exact fun h0 ↦ hp (precompCLM_apply_eq_zero _ h0)

/-- **Characterization of the external tensor product.** A distributional section `R` of `V ⊠ W`
is `S ⊠ T` exactly when, for all smooth covector fields `α` of `V` and `β` of `W`, its contraction
with `α ⊠ β` is the tensor product of the contractions `⟨S, α⟩` and `⟨T, β⟩`. -/
theorem eq_bundleTensorProduct_iff {R : BundleDistribution (I.prodWithLp J) (M × N)
      (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)} :
    R = S.bundleTensorProduct T ↔ ∀ (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (β : ∀ y, W y →L[ℝ] Trivial N ℝ y)
      (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
      (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))),
      mapCLM (contMDiff_externalTensorCovector hα hβ) R =
        (mapCLM hα S).tensorProduct (mapCLM hβ T) := by
  refine ⟨fun hR α β hα hβ ↦ hR ▸ mapCLM_externalTensorCovector_bundleTensorProduct hα hβ,
    fun hR ↦ ?_⟩
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I J F V F' W) fun d τ hτ ↦ ?_
  rw [bundleTensorProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d hτ]
  conv_lhs => rw [← sum_sum_precompCLM_externalTensorCovector d τ fun p hp ↦
    eq_one_of_tsupport_subset hτ hp]
  simp only [map_sum]
  rw [localTensor, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mapCLM_apply, hR, mapCLM_apply]

/-! ### Bilinearity -/

/-- The external tensor product is additive in the first factor. -/
@[simp]
theorem add_bundleTensorProduct (S' : BundleDistribution I M F V) :
    (S + S').bundleTensorProduct T = S.bundleTensorProduct T + S'.bundleTensorProduct T := by
  refine (eq_bundleTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_externalTensorCovector_bundleTensorProduct,
    mapCLM_externalTensorCovector_bundleTensorProduct, map_add, add_tensorProduct]

/-- The external tensor product is additive in the second factor. -/
@[simp]
theorem bundleTensorProduct_add (T' : BundleDistribution J N F' W) :
    S.bundleTensorProduct (T + T') = S.bundleTensorProduct T + S.bundleTensorProduct T' := by
  refine (eq_bundleTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_externalTensorCovector_bundleTensorProduct,
    mapCLM_externalTensorCovector_bundleTensorProduct, map_add, tensorProduct_add]

/-- The external tensor product is homogeneous in the first factor. -/
@[simp]
theorem smul_bundleTensorProduct (a : ℝ) :
    (a • S).bundleTensorProduct T = a • S.bundleTensorProduct T := by
  refine (eq_bundleTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_externalTensorCovector_bundleTensorProduct, map_smul, smul_tensorProduct]

/-- The external tensor product is homogeneous in the second factor. -/
@[simp]
theorem bundleTensorProduct_smul (a : ℝ) :
    S.bundleTensorProduct (a • T) = a • S.bundleTensorProduct T := by
  refine (eq_bundleTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_externalTensorCovector_bundleTensorProduct, map_smul, tensorProduct_smul]

variable (S T)

/-- The external tensor product with zero on the left vanishes. -/
@[simp]
theorem zero_bundleTensorProduct :
    (0 : BundleDistribution I M F V).bundleTensorProduct T = 0 := by
  simpa using smul_bundleTensorProduct (S := (0 : BundleDistribution I M F V)) (T := T) 0

/-- The external tensor product with zero on the right vanishes. -/
@[simp]
theorem bundleTensorProduct_zero :
    S.bundleTensorProduct (0 : BundleDistribution J N F' W) = 0 := by
  simpa using bundleTensorProduct_smul (S := S) (T := (0 : BundleDistribution J N F' W)) 0

/-! ### The wave front set of the external tensor product -/

/-- **The wave front set of an external tensor product** (Hörmander I, Theorem 8.2.9, for
distributional sections of vector bundles). Every covector `ζ` at `(x, y)` of the wave front set of
`S ⊠ T` lies in the tensor cone `WF(S) ⊠ WF(T)`: its restriction to `T_x M` is `0` or a covector
of `WF(S)` at `x`, and its restriction to `T_y N` is `0` or a covector of `WF(T)` at `y`. -/
theorem waveFrontSet_bundleTensorProduct_subset :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet J T) := by
  rintro ⟨p, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns ?_
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1
    ((iSup_frameSet I J F V F' W).symm ▸ Opens.mem_top p : p ∈ ⨆ d, frameSet d)
  -- Near `p`, the external tensor product is the local one of the pair of cut-off frames `d`.
  rw [bundleTensorProduct, BundleTest.isMicrolocallySmoothAt_glue_iff _ _ hd]
  refine BundleTest.IsMicrolocallySmoothAt.sum _ fun i _ ↦
    BundleTest.IsMicrolocallySmoothAt.sum _ fun j _ ↦ ?_
  rw [mapCLM_eq_localOperatorDualCLM]
  refine BundleTest.IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap _ ?_
  -- The tensor product of the contractions is microlocally smooth at `ζ`, by the scalar bound,
  -- since the contractions do not enlarge the wave front sets.
  by_contra hns'
  exact hcon (tensorCone_mono (waveFrontSet_mapCLM_subset _ S) (waveFrontSet_mapCLM_subset _ T)
    (waveFrontSet_tensorProduct_subset_tensorCone subset_rfl subset_rfl
      (BundleTest.mem_waveFrontSet_iff.2 ⟨hζ, hns'⟩)))

variable {S T}

/-- **The wave front set of an external tensor product in a fixed cone.** If `WF(S) ⊆ Γ₁` and
`WF(T) ⊆ Γ₂`, then the wave front set of `S ⊠ T` lies in the cone `Γ₁ ⊠ Γ₂`, which does not depend
on `S` and `T`. -/
theorem waveFrontSet_bundleTensorProduct_subset_tensorCone {Γ₁ : Set (CotangentBundle I M)}
    {Γ₂ : Set (CotangentBundle J N)} (hS : BundleTest.waveFrontSet I S ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet J T ⊆ Γ₂) :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆ tensorCone Γ₁ Γ₂ :=
  (waveFrontSet_bundleTensorProduct_subset S T).trans (tensorCone_mono hS hT)

end BundleDistribution

end TauCeti
