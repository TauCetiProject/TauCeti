/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pullback

/-!
# Continuity of the pullback of distributional sections of complex bundles

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, `V → Y` a smooth complex vector bundle of finite rank, and `Γ` a cone of
nonzero covectors of `Y`, closed in the complement of the zero section, which does not meet the
normal set of `f`: no `η ∈ Γ` at a point `f x` has `η ∘ D f(x) = 0`. The space `𝓓'_Γ(Y; V)` of a
complex bundle consists of the distributional sections `u` whose complex-linear extension `u_ℂ` has
wave front set in `Γ` (`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace`). Every such `u` has
a pullback `f^* u` (`TauCeti.BundleDistribution.bundlePullback`), and the wave front set of
`(f^* u)_ℂ` lies in the cone `f^* Γ = {(x, η ∘ D f(x)) | (f x, η) ∈ Γ}`
(`ContMDiffMap.covectorPullback`).

This file proves that the pullback is a continuous complex-linear map for the normal topologies
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundlePullbackCLM`):

`f^* : 𝓓'_Γ(Y; V) →L[ℂ] 𝓓'_{f^* Γ}(X; f*V)`.

The cone `Γ` need not be symmetric under `η ↦ -η`; an example is the one-sided cone of `1/(x + i0)`.
Since `WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)`, the real functional `u` itself then need not have wave front set
in `Γ`, and the continuity of the pullback for real bundles
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`) does not apply to `u`. It
applies to `u_ℂ`, and `(f^* u)_ℂ = f^* (u_ℂ)`
(`TauCeti.BundleDistribution.extendComplexCLM_bundlePullback`).

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundlePullbackCLM`: the pullback
  `𝓓'_Γ(Y; V) →L[ℂ] 𝓓'_{f^* Γ}(X; f*V)`.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toBundleDistribution_bundlePullbackCLM`:
  its underlying distributional section is `f^* u`.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace_bundlePullbackCLM`:
  its complex-linear extension is the pullback of `u_ℂ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles) and Theorem 8.2.4 (the
  pullback, its wave front set and its sequential continuity on `𝓓'_Γ`).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Proposition 5.1 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]
  {Γ : Set (CotangentBundle J Y)}

/-- If `Γ` does not meet the normal set of `f`, then the elements of `𝓓'_Γ(Y; V)` satisfy
Hörmander's condition for the pullback along `f`. The condition for the real functional `u` follows
from the one for `u_ℂ`, since the normal set is symmetric. -/
theorem comp_mfderiv_ne_zero_toBundleDistribution {f : X → Y}
    (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (u : ComplexBundleWaveFrontSpace F V Γ) :
    ∀ p ∈ BundleTest.waveFrontSet J u.toBundleDistribution, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 :=
  comp_mfderiv_ne_zero_extendComplexCLM_iff.1 fun p hp ↦
    hN p (u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset hp)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] {f : C^∞⟮I, X; J, Y⟯}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

/-- The pullback of an element of `𝓓'_Γ(Y; V)`, as an element of `𝓓'_{f^* Γ}(X; f*V)`. -/
private def bundlePullbackMk (u : ComplexBundleWaveFrontSpace F V Γ) :
    ComplexBundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) (f.covectorPullback Γ) :=
  mk (u.toBundleDistribution.bundlePullback f
      (comp_mfderiv_ne_zero_toBundleDistribution hN u))
    ((waveFrontSet_extendComplexCLM_bundlePullback_subset f _).trans
      (ContMDiffMap.covectorPullback_mono
        u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset))

/-- The formula `(f^* u)_ℂ = f^* (u_ℂ)` on Hörmander's spaces. -/
private theorem toBundleWaveFrontSpace_bundlePullbackMk (u : ComplexBundleWaveFrontSpace F V Γ) :
    (bundlePullbackMk hN u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.bundlePullbackCLM hΓ hcone hΓ0 hN u.toBundleWaveFrontSpace := by
  refine BundleWaveFrontSpace.ext ?_
  rw [toBundleDistribution_toBundleWaveFrontSpace, bundlePullbackMk, toBundleDistribution_mk,
    BundleWaveFrontSpace.toBundleDistribution_bundlePullbackCLM, extendComplexCLM_bundlePullback]
  simp only [toBundleDistribution_toBundleWaveFrontSpace]

/-- **Continuity of the pullback of distributional sections of complex bundles in the normal
topology.** Let `Γ` be a cone of nonzero covectors of `Y`, closed in the complement of the zero
section, which does not meet the normal set of `f`. Then the pullback `f^* u` of distributional
sections of a complex bundle `V` (`TauCeti.BundleDistribution.bundlePullback`) is a continuous
complex-linear map from `𝓓'_Γ(Y; V)` to `𝓓'_{f^* Γ}(X; f*V)`, for the normal topologies. -/
def bundlePullbackCLM :
    ComplexBundleWaveFrontSpace F V Γ →L[ℂ]
      ComplexBundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) (f.covectorPullback Γ) :=
  clmOfToBundleWaveFrontSpaceEq (bundlePullbackMk hN)
    (BundleWaveFrontSpace.bundlePullbackCLM hΓ hcone hΓ0 hN ∘L toBundleWaveFrontSpace)
    (toBundleWaveFrontSpace_bundlePullbackMk hΓ hcone hΓ0 hN)

private theorem bundlePullbackCLM_apply_eq (u : ComplexBundleWaveFrontSpace F V Γ) :
    bundlePullbackCLM hΓ hcone hΓ0 hN u = bundlePullbackMk hN u :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) u

-- Not `@[simp]`, like the next theorem: simp rewrites the `ContinuousMap.ofClass` coercion inside
-- the type of the left-hand side, so the simpNF linter rejects it.
/-- The underlying distributional section of the pullback in `𝓓'_{f^* Γ}(X; f*V)` is the pullback
`f^* u`. -/
theorem toBundleDistribution_bundlePullbackCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (bundlePullbackCLM hΓ hcone hΓ0 hN u).toBundleDistribution =
      u.toBundleDistribution.bundlePullback f
        (comp_mfderiv_ne_zero_toBundleDistribution hN u) := by
  rw [bundlePullbackCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- The pullback commutes with `u ↦ u_ℂ` on Hörmander's spaces: `(f^* u)_ℂ = f^* (u_ℂ)`, where the
right-hand side is the pullback of complex-valued distributional sections of the underlying real
bundle. -/
theorem toBundleWaveFrontSpace_bundlePullbackCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (bundlePullbackCLM hΓ hcone hΓ0 hN u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.bundlePullbackCLM hΓ hcone hΓ0 hN u.toBundleWaveFrontSpace := by
  rw [bundlePullbackCLM_apply_eq]
  exact toBundleWaveFrontSpace_bundlePullbackMk hΓ hcone hΓ0 hN u

end TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace
