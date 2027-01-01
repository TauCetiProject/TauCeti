/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward.Complex

/-!
# Continuity of the pushforward of densities with values in complex bundles

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, `V → Y` a smooth complex vector bundle of finite rank, and `Γ` a cone of
nonzero covectors of `X`, closed in the complement of the zero section. The space `𝓓'_Γ(X; f*V)`
of a complex bundle consists of the real functionals `T` on the tests of `f*V` whose complex-linear
extension `T_ℂ` has wave front set in `Γ`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace`). For `V = B*` these are the distribution
densities on `X` with values in `f*B`, and their pushforwards are distribution densities on `Y` with
values in `B`.

This file proves that the pushforwards are continuous complex-linear maps for the normal topologies:

`f_* (χ ·) : 𝓓'_Γ(X; f*V) →L[ℂ] 𝓓'_{f_* (Γ, supp χ)}(Y; V)`

for a compactly supported smooth cutoff `χ`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.cutoffPushforwardCLM`), and

`f_* : {T ∈ 𝓓'_Γ(X; f*V) | supp T ⊆ C} →L[ℂ] 𝓓'_{f_* (Γ, C)}(Y; V)`

when `f` is proper on `C` and `Γ` lies over `C`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.pushforwardCLM`). The target cones
`f_* (Γ, ·)` (`ContMDiffMap.covectorPushforward`) contain the covectors `(f x, η)`, `η ≠ 0`, with
`η ∘ D f(x) = 0`, and do not depend on `T`.

The cone `Γ` need not be symmetric under `ξ ↦ -ξ`. Since `WF(T) = WF(T_ℂ) ∪ -WF(T_ℂ)`, the real
functional `T` itself then need not have wave front set in `Γ`, and the continuity of the
pushforward for real bundles
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM`) does not apply to `T`. It applies
to `T_ℂ`, as a complex-valued functional on the tests of the underlying real bundle, and
`(f_* T)_ℂ = f_* (T_ℂ)` (`TauCeti.BundleTest.Pullback.extendComplexCLM_pushforward`). The normal
topologies are those of the extensions `T_ℂ`, so this gives the continuity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles) and
  Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle CompactConvergenceCLM Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]
  {Γ : Set (CotangentBundle I X)}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

/-! ### The pushforward with a cutoff -/

section Cutoff

variable (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)

/-- The pushforward `f_* (χ T)` of an element `T` of `𝓓'_Γ(X; f*V)`, as an element of
`𝓓'_{f_* (Γ, supp χ)}(Y; V)`. -/
private def cutoffPushforwardMk
    (u : ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward (tsupport χ) Γ) :=
  mk (Pullback.cutoffPushforwardCLM χ hχ f u.toFunctional) <| by
    rw [Pullback.extendComplexCLM_cutoffPushforwardCLM]
    exact Pullback.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward hχ
      u.waveFrontSet_extendComplexCLM_toFunctional_subset

/-- The formula `(f_* (χ T))_ℂ = f_* (χ T_ℂ)` on Hörmander's spaces. -/
private theorem toBundleDensityWaveFrontSpace_cutoffPushforwardMk
    (u : ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    (cutoffPushforwardMk χ hχ f u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f
        u.toBundleDensityWaveFrontSpace := by
  refine BundleDensityWaveFrontSpace.ext ?_
  rw [toFunctional_toBundleDensityWaveFrontSpace, cutoffPushforwardMk, toFunctional_mk,
    BundleDensityWaveFrontSpace.toFunctional_cutoffPushforwardCLM,
    toFunctional_toBundleDensityWaveFrontSpace, Pullback.extendComplexCLM_cutoffPushforwardCLM]

/-- **Continuity of the pushforward with a cutoff of densities with values in a complex bundle, in
the normal topology.** Let `χ` be a compactly supported smooth function on `X` and `Γ` a cone of
nonzero covectors of `X`, closed in the complement of the zero section. Then `T ↦ f_* (χ T)`
(`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`) is a continuous complex-linear map from
`𝓓'_Γ(X; f*V)` to `𝓓'_{f_* (Γ, supp χ)}(Y; V)`, for the normal topologies of the spaces of a complex
bundle. -/
def cutoffPushforwardCLM :
    ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ →L[ℂ]
      ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward (tsupport χ) Γ) :=
  clmOfToBundleDensityWaveFrontSpaceEq (cutoffPushforwardMk χ hχ f)
    (BundleDensityWaveFrontSpace.cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f ∘L
      toBundleDensityWaveFrontSpace)
    (toBundleDensityWaveFrontSpace_cutoffPushforwardMk hΓ hcone hΓ0 χ hχ f)

private theorem cutoffPushforwardCLM_apply_eq
    (u : ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u = cutoffPushforwardMk χ hχ f u :=
  congrFun (coe_clmOfToBundleDensityWaveFrontSpaceEq _ _ _) u

-- Not `@[simp]`, like the other evaluation theorems below: simp rewrites the
-- `ContinuousMap.ofClass` coercion inside the type of the left-hand side, so the simpNF linter
-- rejects it.
/-- The functional underlying the pushforward with a cutoff is `f_* (χ T)`. -/
theorem toFunctional_cutoffPushforwardCLM
    (u : ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toFunctional =
      Pullback.cutoffPushforwardCLM χ hχ f u.toFunctional := by
  rw [cutoffPushforwardCLM_apply_eq]
  exact toFunctional_mk _ _

/-- The pushforward with a cutoff commutes with `T ↦ T_ℂ` on Hörmander's spaces:
`(f_* (χ T))_ℂ = f_* (χ T_ℂ)`, where the right-hand side is the pushforward of complex-valued
functionals on the tests of the underlying real bundle. -/
theorem toBundleDensityWaveFrontSpace_cutoffPushforwardCLM
    (u : ComplexBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f
        u.toBundleDensityWaveFrontSpace := by
  rw [cutoffPushforwardCLM_apply_eq]
  exact toBundleDensityWaveFrontSpace_cutoffPushforwardMk hΓ hcone hΓ0 χ hχ f u

end Cutoff

/-! ### The pushforward along a map proper on a fixed support -/

section Proper

variable {C : Set X} (f : C^∞⟮I, X; J, Y⟯)
  (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)

/-- The pushforward `f_* T` of an element `T` of `𝓓'_Γ(X; f*V)` supported in `C`, as an element of
`𝓓'_{f_* (Γ, C)}(Y; V)`. -/
private def pushforwardMk (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ) :=
  mk (Pullback.pushforward u.val.toFunctional
      (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)))
    (Pullback.waveFrontSet_extendComplexCLM_pushforward_subset_covectorPushforward _
      (mem_supportedIn.1 u.property) u.val.waveFrontSet_extendComplexCLM_toFunctional_subset)

/-- The formula `(f_* T)_ℂ = f_* (T_ℂ)` on Hörmander's spaces. -/
private theorem toBundleDensityWaveFrontSpace_pushforwardMk
    (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    (pushforwardMk f hC u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.pushforwardCLM hΓ hcone hΓ0 f hC hΓC
        (supportedInToBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ C u) := by
  refine BundleDensityWaveFrontSpace.ext ?_
  rw [toFunctional_toBundleDensityWaveFrontSpace, pushforwardMk, toFunctional_mk,
    BundleDensityWaveFrontSpace.toFunctional_pushforwardCLM, Pullback.extendComplexCLM_pushforward]
  simp only [coe_supportedInToBundleDensityWaveFrontSpace,
    toFunctional_toBundleDensityWaveFrontSpace]

/-- **Continuity of the pushforward of densities with values in a complex bundle, in the normal
topology.** Let `f` be proper on `C`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is
compact. Let `Γ` be a cone of nonzero covectors of `X`, closed in the complement of the zero
section, whose base points lie in `C`. Then the pushforward `T ↦ f_* T`
(`TauCeti.BundleTest.Pullback.pushforward`) is a continuous complex-linear map from the elements of
`𝓓'_Γ(X; f*V)` supported in `C` to `𝓓'_{f_* (Γ, C)}(Y; V)`, for the normal topologies of the spaces
of a complex bundle. -/
def pushforwardCLM :
    supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C →L[ℂ]
      ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ) :=
  clmOfToBundleDensityWaveFrontSpaceEq (pushforwardMk f hC)
    (BundleDensityWaveFrontSpace.pushforwardCLM hΓ hcone hΓ0 f hC hΓC ∘L
      supportedInToBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ C)
    (toBundleDensityWaveFrontSpace_pushforwardMk hΓ hcone hΓ0 f hC hΓC)

private theorem pushforwardCLM_apply_eq
    (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    pushforwardCLM hΓ hcone hΓ0 f hC hΓC u = pushforwardMk f hC u :=
  congrFun (coe_clmOfToBundleDensityWaveFrontSpaceEq _ _ _) u

/-- The functional underlying the pushforward is `f_* T`. -/
theorem toFunctional_pushforwardCLM (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    (pushforwardCLM hΓ hcone hΓ0 f hC hΓC u).toFunctional =
      Pullback.pushforward u.val.toFunctional
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) := by
  rw [pushforwardCLM_apply_eq]
  exact toFunctional_mk _ _

/-- The pushforward commutes with `T ↦ T_ℂ` on Hörmander's spaces: `(f_* T)_ℂ = f_* (T_ℂ)`, where
the right-hand side is the pushforward of complex-valued functionals on the tests of the underlying
real bundle. -/
theorem toBundleDensityWaveFrontSpace_pushforwardCLM
    (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    (pushforwardCLM hΓ hcone hΓ0 f hC hΓC u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.pushforwardCLM hΓ hcone hΓ0 f hC hΓC
        (supportedInToBundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ C u) := by
  rw [pushforwardCLM_apply_eq]
  exact toBundleDensityWaveFrontSpace_pushforwardMk hΓ hcone hΓ0 f hC hΓC u

end Proper

end TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace
