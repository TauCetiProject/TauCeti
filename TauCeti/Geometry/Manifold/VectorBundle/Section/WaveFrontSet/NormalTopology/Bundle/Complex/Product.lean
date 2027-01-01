/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Product

/-!
# Continuity of the product of distributional sections of complex bundles

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
`V` and `W` smooth complex vector bundles of finite rank over `M`, and `Γ₁` and `Γ₂` cones of
nonzero covectors of `M`, closed in the complement of the zero section, such that no covector
`(x, ξ)` of `Γ₁` is opposite to a covector `(x, -ξ)` of `Γ₂`. The space `𝓓'_Γ(M; V)` of a complex
bundle consists of the distributional sections `u` whose complex-linear extension `u_ℂ` has wave
front set in `Γ` (`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace`). So any
`S ∈ 𝓓'_{Γ₁}(M; V)` and `T ∈ 𝓓'_{Γ₂}(M; W)` have a product `S T`, a distributional section of the
complex tensor product bundle `V ⊗_ℂ W` (`TauCeti.BundleDistribution.bundleProductComplex`), and it
lies in `𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)` for the cone `TauCeti.BundleDistribution.productCone Γ₁ Γ₂`. The
cones need not be symmetric: the square of `1/(x + i0)` is of this form, with `Γ₁ = Γ₂` a one-sided
cone.

This file proves that the product is a continuous complex-linear map in each factor
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductRightCLM`,
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductLeftCLM`) for the normal
topologies, and that it is **hypocontinuous**: the maps `T ↦ (S ↦ S T)` and `S ↦ (T ↦ S T)` are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_bundleProductRightCLM`,
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_bundleProductLeftCLM`).

## The argument

Let `q` be the quotient map from the real to the complex tensor product. By
`TauCeti.BundleDistribution.extendComplexCLM_bundleProductComplex`, `(S T)_ℂ = ½ q (S_ℂ T_ℂ)`, where
`S_ℂ T_ℂ` is the product of complex-valued distributional sections of real bundles. That product is
hypocontinuous (`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`),
the bundle map `q` acts continuously, and the normal topology of a complex bundle is the one induced
by `u ↦ u_ℂ`.

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductRightCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductLeftCLM`: the product as a
  continuous linear map in each factor, with the formulas `(u v)_ℂ = ½ q (u_ℂ v_ℂ)`
  (`ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace_bundleProductRightCLM`,
  `ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace_bundleProductLeftCLM`).
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_bundleProductRightCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_bundleProductLeftCLM`:
  hypocontinuity of the product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles), §8.2 (the space
  `𝓓'_Γ`) and Theorem 8.2.10 (the product of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.1 (hypocontinuity of the product in the normal topology).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W I]
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-- Cones without opposite covectors give distributional sections of complex bundles whose
complex-linear extensions satisfy Hörmander's condition for the product. -/
theorem noOppositeCovectors_extendComplexCLM_toBundleDistribution
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    NoOppositeCovectors (extendComplexCLM u.toBundleDistribution)
      (extendComplexCLM v.toBundleDistribution) := by
  simpa only [toBundleDistribution_toBundleWaveFrontSpace] using
    BundleWaveFrontSpace.noOppositeCovectors_toBundleDistribution hopp u.toBundleWaveFrontSpace
      v.toBundleWaveFrontSpace

variable [MeasurableSpace E] [BorelSpace E]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℂ] W x)] [∀ x, IsModuleTopology ℂ (V x ⊗[ℂ] W x)]
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)
  (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂)

/-- Half of the action of the canonical bundle map `V ⊗_ℝ W → V ⊗_ℂ W` on Hörmander's spaces. -/
private def halfTensorToComplexCLM (Γ : Set (CotangentBundle I M)) :
    BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) ℂ Γ →L[ℂ]
      BundleWaveFrontSpace (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x) ℂ Γ :=
  (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_tensorToComplexCLM

/-- The product of an element of `𝓓'_{Γ₁}(M; V)` and an element of `𝓓'_{Γ₂}(M; W)`, as an element
of `𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)`. -/
private def bundleProductMk (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x)
      (productCone Γ₁ Γ₂) :=
  mk (u.toBundleDistribution.bundleProductComplex v.toBundleDistribution
      (noOppositeCovectors_extendComplexCLM_toBundleDistribution hopp u v))
    (waveFrontSet_extendComplexCLM_bundleProductComplex_subset_productCone _
      u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset
      v.waveFrontSet_extendComplexCLM_toBundleDistribution_subset)

/-- The formula `(u v)_ℂ = ½ q (u_ℂ v_ℂ)` on Hörmander's spaces. -/
private theorem toBundleWaveFrontSpace_bundleProductMk (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (bundleProductMk hopp u v).toBundleWaveFrontSpace =
      halfTensorToComplexCLM _
        (BundleWaveFrontSpace.bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          v.toBundleWaveFrontSpace u.toBundleWaveFrontSpace) := by
  refine BundleWaveFrontSpace.ext ?_
  rw [toBundleDistribution_toBundleWaveFrontSpace, bundleProductMk, toBundleDistribution_mk,
    extendComplexCLM_bundleProductComplex, halfTensorToComplexCLM, _root_.smul_apply,
    BundleWaveFrontSpace.toBundleDistribution_smul,
    BundleWaveFrontSpace.toBundleDistribution_mapCLM,
    BundleWaveFrontSpace.toBundleDistribution_bundleProductRightCLM]
  congr 2
  exact bundleProduct_congr (toBundleDistribution_toBundleWaveFrontSpace u).symm
    (toBundleDistribution_toBundleWaveFrontSpace v).symm _

/-- The formula `(u v)_ℂ = ½ q (u_ℂ v_ℂ)` on Hörmander's spaces, for `v ↦ u v`. -/
private theorem toBundleWaveFrontSpace_bundleProductMk_eq_left
    (u : ComplexBundleWaveFrontSpace F V Γ₁) (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (bundleProductMk hopp u v).toBundleWaveFrontSpace =
      halfTensorToComplexCLM _
        (BundleWaveFrontSpace.bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          u.toBundleWaveFrontSpace v.toBundleWaveFrontSpace) := by
  rw [BundleWaveFrontSpace.bundleProductLeftCLM_apply]
  exact toBundleWaveFrontSpace_bundleProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v

/-- **Continuity of the product of distributional sections of complex bundles.** Let `Γ₁` and `Γ₂`
be cones of nonzero covectors of `M`, closed in the complement of the zero section, with no covector
of `Γ₁` opposite to a covector of `Γ₂`. For a fixed `v ∈ 𝓓'_{Γ₂}(M; W)`, the product `u ↦ u v`
(`TauCeti.BundleDistribution.bundleProductComplex`) is a continuous complex-linear map from
`𝓓'_{Γ₁}(M; V)` to `𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)`, for the cone
`TauCeti.BundleDistribution.productCone Γ₁ Γ₂`. -/
def bundleProductRightCLM (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    ComplexBundleWaveFrontSpace F V Γ₁ →L[ℂ]
      ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x)
        (productCone Γ₁ Γ₂) :=
  clmOfToBundleWaveFrontSpaceEq (fun u ↦ bundleProductMk hopp u v)
    (halfTensorToComplexCLM _ ∘L
      BundleWaveFrontSpace.bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
        v.toBundleWaveFrontSpace ∘L toBundleWaveFrontSpace)
    fun u ↦ toBundleWaveFrontSpace_bundleProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v

private theorem bundleProductRightCLM_apply_eq (v : ComplexBundleWaveFrontSpace F' W Γ₂)
    (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u = bundleProductMk hopp u v :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) u

@[simp]
theorem toBundleDistribution_bundleProductRightCLM (v : ComplexBundleWaveFrontSpace F' W Γ₂)
    (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    (bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toBundleDistribution =
      u.toBundleDistribution.bundleProductComplex v.toBundleDistribution
        (noOppositeCovectors_extendComplexCLM_toBundleDistribution hopp u v) := by
  rw [bundleProductRightCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- The formula `(u v)_ℂ = ½ q (u_ℂ v_ℂ)` for `u ↦ u v`, where `q` is the canonical bundle map
`V ⊗_ℝ W → V ⊗_ℂ W` and `u_ℂ v_ℂ` the product of complex-valued distributional sections of the
underlying real bundles. -/
theorem toBundleWaveFrontSpace_bundleProductRightCLM (v : ComplexBundleWaveFrontSpace F' W Γ₂)
    (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    (bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toBundleWaveFrontSpace =
      (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_tensorToComplexCLM
        (BundleWaveFrontSpace.bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          v.toBundleWaveFrontSpace u.toBundleWaveFrontSpace) := by
  rw [bundleProductRightCLM_apply_eq,
    toBundleWaveFrontSpace_bundleProductMk hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp,
    halfTensorToComplexCLM, _root_.smul_apply]

/-- **Continuity of the product of distributional sections of complex bundles in the second
factor.** Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductRightCLM`, for a fixed
`u ∈ 𝓓'_{Γ₁}(M; V)` the product `v ↦ u v` is a continuous complex-linear map from `𝓓'_{Γ₂}(M; W)`
to `𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)`. -/
def bundleProductLeftCLM (u : ComplexBundleWaveFrontSpace F V Γ₁) :
    ComplexBundleWaveFrontSpace F' W Γ₂ →L[ℂ]
      ComplexBundleWaveFrontSpace (ProjectiveTensor ℂ F F') (fun x ↦ V x ⊗[ℂ] W x)
        (productCone Γ₁ Γ₂) :=
  clmOfToBundleWaveFrontSpaceEq (fun v ↦ bundleProductMk hopp u v)
    (halfTensorToComplexCLM _ ∘L
      BundleWaveFrontSpace.bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
        u.toBundleWaveFrontSpace ∘L toBundleWaveFrontSpace)
    fun v ↦ toBundleWaveFrontSpace_bundleProductMk_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v

private theorem bundleProductLeftCLM_apply_eq (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v = bundleProductMk hopp u v :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) v

@[simp]
theorem toBundleDistribution_bundleProductLeftCLM (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toBundleDistribution =
      u.toBundleDistribution.bundleProductComplex v.toBundleDistribution
        (noOppositeCovectors_extendComplexCLM_toBundleDistribution hopp u v) := by
  rw [bundleProductLeftCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- The formula `(u v)_ℂ = ½ q (u_ℂ v_ℂ)` for `v ↦ u v`, where `q` is the canonical bundle map
`V ⊗_ℝ W → V ⊗_ℂ W` and `u_ℂ v_ℂ` the product of complex-valued distributional sections of the
underlying real bundles. -/
theorem toBundleWaveFrontSpace_bundleProductLeftCLM (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    (bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toBundleWaveFrontSpace =
      (2⁻¹ : ℂ) • BundleWaveFrontSpace.mapCLM contMDiff_tensorToComplexCLM
        (BundleWaveFrontSpace.bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
          u.toBundleWaveFrontSpace v.toBundleWaveFrontSpace) := by
  rw [bundleProductLeftCLM_apply_eq,
    toBundleWaveFrontSpace_bundleProductMk_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp,
    halfTensorToComplexCLM, _root_.smul_apply]

/-- The two partial maps of the product agree: `bundleProductLeftCLM u v` and
`bundleProductRightCLM v u` are both the product `u v`. -/
theorem bundleProductLeftCLM_apply (u : ComplexBundleWaveFrontSpace F V Γ₁)
    (v : ComplexBundleWaveFrontSpace F' W Γ₂) :
    bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u := by
  rw [bundleProductLeftCLM_apply_eq, bundleProductRightCLM_apply_eq]

/-! ### Hypocontinuity -/

/-- **Hypocontinuity of the product of distributional sections of complex bundles, second factor.**
Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductRightCLM`, the map
`v ↦ (u ↦ u v)` is continuous from `𝓓'_{Γ₂}(M; W)` to the continuous linear maps
`𝓓'_{Γ₁}(M; V) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)` with the topology of uniform convergence on bounded
sets: as `v` tends to `0`, `u v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(M; V)`. -/
theorem continuous_bundleProductRightCLM :
    Continuous (bundleProductRightCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) :=
  continuous_clm_of_toBundleWaveFrontSpace_eq
    ((BundleWaveFrontSpace.continuous_bundleProductRightCLM
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp).comp toBundleWaveFrontSpace.continuous)
    (halfTensorToComplexCLM _) toBundleWaveFrontSpace fun v u ↦
      toBundleWaveFrontSpace_bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u

/-- **Hypocontinuity of the product of distributional sections of complex bundles, first factor.**
Under the hypotheses of
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundleProductRightCLM`, the map
`u ↦ (v ↦ u v)` is continuous from `𝓓'_{Γ₁}(M; V)` to the continuous linear maps
`𝓓'_{Γ₂}(M; W) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(M; V ⊗_ℂ W)` with the topology of uniform convergence on bounded
sets. Together with
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_bundleProductRightCLM`, the
product is hypocontinuous (Brouder, Dang and Hélein, Theorem 6.1, for complex vector bundles). -/
theorem continuous_bundleProductLeftCLM :
    Continuous (bundleProductLeftCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) :=
  continuous_clm_of_toBundleWaveFrontSpace_eq
    ((BundleWaveFrontSpace.continuous_bundleProductLeftCLM
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp).comp toBundleWaveFrontSpace.continuous)
    (halfTensorToComplexCLM _) toBundleWaveFrontSpace fun u v ↦
      toBundleWaveFrontSpace_bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v

end TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace
