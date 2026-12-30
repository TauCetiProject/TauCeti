/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Pullback
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ReproducingFamily

/-!
# Continuity of the pullback of distributional sections in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, `V → Y` a smooth real vector bundle of finite rank, and `Γ` a cone of nonzero
covectors of `Y`, closed in the complement of the zero section, which does not meet the normal set
of `f`: no `η ∈ Γ` at a point `f x` has `η ∘ D f(x) = 0`. Every distributional section `T` of `V`
with values in a field `𝕜` between `ℝ` and `ℂ` and wave front set in `Γ` has a pullback `f^* T`
(`TauCeti.BundleDistribution.bundlePullback`), a distributional section of the pullback bundle
`f*V`, with wave front set in the fixed cone `f^* Γ = {(x, η ∘ D f(x)) | (f x, η) ∈ Γ}`
(`ContMDiffMap.covectorPullback`).

This file proves that the pullback is continuous for the normal topologies
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`):

`f^* : 𝓓'_Γ(Y; V) →L[𝕜] 𝓓'_{f^* Γ}(X; f*V)`.

This is the continuity of the pullback in the normal topology (Brouder, Dang and Hélein,
Proposition 5.1) for distributional sections of a vector bundle; the scalar case is
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`.

## The argument

By definition of the normal topology on `𝓓'_{f^* Γ}(X; f*V)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_iff`), it suffices that, for every
smooth section `ε` of the dual of `f*V`, the scalar distribution `⟨f^* T, ε⟩` depends continuously
on `T` in `𝓓'_{f^* Γ}(X)`, and this is a local question on `X`
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM`).
Near a point `x₀`, take a cut-off frame `eⱼ = ψ t⁻¹ bⱼ` of `V` with dual frame `εʲ = ψ bⱼ* ∘ t`
around `f x₀`, so that `∑ⱼ εʲ(v) eⱼ = ψ² v`, and a smooth function `ρ`, equal to `1` near `x₀`,
supported where `ψ ∘ f = 1`. Then `ρ ε = ∑ⱼ ρ ε(f^* eⱼ) f^* εʲ`, and since contraction is linear
over the smooth functions and contracting `f^* T` with `f^* εʲ` is pulling back `⟨T, εʲ⟩`
(`TauCeti.BundleDistribution.mapCLM_bundlePullback`),

`ρ ⟨f^* T, ε⟩ = ∑ⱼ ρ ε(f^* eⱼ) f^* ⟨T, εʲ⟩`.

The first step uses nothing about `f^* T`: multiplication by a smooth function is continuous
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`), so a map into the distributional
sections of `f*V` is continuous as soon as its contractions with the pullbacks of the smooth
sections of `V*` are
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_of_forall_contractCLM_dual_comp`).
For `f^* T`, these contractions are the composites of a contraction, continuous by definition of the
normal topology on `𝓓'_Γ(Y; V)`, and of the scalar pullback, continuous by
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`.

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_of_forall_contractCLM_dual_comp`:
  continuity into the distributional sections of a pullback bundle is tested by the contractions
  with the pullbacks of the smooth sections of the dual bundle.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`: the pullback
  `𝓓'_Γ(Y; V) →L[𝕜] 𝓓'_{f^* Γ}(X; f*V)`, with
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.toBundleDistribution_bundlePullbackCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 (the pullback, its wave front set and its sequential continuity
  on `𝓓'_Γ`) and §8.2 after it (the pullback on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Proposition 5.1 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.BundleDistribution

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {f : C^∞⟮I, X; J, Y⟯}
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

omit [J.Boundaryless] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] in
/-- **Contractions with the pullback bundle in a cut-off frame.** Let `eⱼ = ψ t⁻¹ bⱼ` be a cut-off
frame of `V` with dual frame `εʲ = ψ bⱼ* ∘ t`, and `ρ` a smooth function on `X` supported where
`ψ ∘ f = 1`. For every smooth section `ε` of the dual of `f*V`, contracting a distributional section
`S` of `f*V` with `ε` and multiplying by `ρ` is `∑ⱼ ρ ε(f^* eⱼ) ⟨S, f^* εʲ⟩`. -/
private theorem smulLeftDualCLM_mapCLM_eq_sum {y : Y} {ψ : C^∞⟮J, Y; ℝ⟯}
    (hψ : tsupport ψ ⊆ (trivializationAt F V y).baseSet) {ρ : C^∞⟮I, X; ℝ⟯}
    (hρ : ∀ x, ρ x ≠ 0 → ψ (f x) = 1)
    {ε : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ε x)))
    (S : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V) 𝕜) :
    BundleTest.smulLeftDualCLM ρ (mapCLM hε S) =
      ∑ j, BundleTest.smulLeftDualCLM
        (ρ * contractSection hε (((trivializationAt F V y).cutoffFrameSection ψ hψ
          (Module.finBasis ℝ F j)).pullback f))
        (mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
          (Pullback.contMDiff_dual_comp f ((trivializationAt F V y).contMDiff_cutoffDualFrame hψ
            (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)))) S) := by
  set t := trivializationAt F V y
  set b := Module.finBasis ℝ F
  -- The section `ρ ε` of the dual of `f*V`.
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ρ x • ε x)) :=
    ρ.contMDiff.smul_section hε
  rw [← mapCLM_eq_smulLeftDualCLM hA ρ hε fun _ ↦ rfl]
  refine mapCLM_eq_sum_smulLeftDualCLM hA _ _ _ (fun x ↦ ?_) S
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, contractSection_apply]
  -- The fibre of `f*V` at `x` is `V (f x)` only after unfolding the pullback, so the identities
  -- below are closed by `exact`, which unifies up to this unfolding, rather than by rewriting.
  rcases eq_or_ne (ρ x) 0 with hx | hx
  · exact (congrArg (· • ε x) hx).trans ((zero_smul ℝ _).trans (Finset.sum_eq_zero fun j _ ↦
      (congrArg (· • _) (mul_eq_zero_of_left hx _)).trans (zero_smul ℝ _)).symm)
  -- Where `ρ ≠ 0`, `ψ ∘ f = 1` and the frame and the dual frame reproduce every vector.
  refine (congrArg (ρ x • ·) (ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq (ε x)
    (e := fun j ↦ ((t.cutoffFrameSection ψ hψ (b j)).pullback f) x)
    (δ := fun j ↦ t.cutoffDualFrame ψ (LinearMap.toContinuousLinearMap (b.coord j)) (f x))
    fun v ↦ ?_).symm).trans
    (Finset.smul_sum.trans (Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _))
  have h1 : ψ (f x) ^ 2 = 1 := by rw [hρ x hx, one_pow]
  have hv := t.sum_cutoffDualFrame_smul_cutoffFrameSection b hψ (f x) v
  rw [h1] at hv
  have hpb (j : Fin (Module.finrank ℝ F)) :
      ((t.cutoffFrameSection ψ hψ (b j)).pullback f) x = t.cutoffFrameSection ψ hψ (b j) (f x) :=
    ContMDiffSection.pullback_apply _ _ _
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (HSMul.hSMul _) (hpb j)).trans
    (hv.trans (one_smul ℝ _))

namespace BundleWaveFrontSpace

omit [J.Boundaryless] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- **Continuity into `𝓓'_Γ(X; f*V)`.** A map into the space of distributional sections of a
pullback bundle `f*V` is continuous for the normal topology as soon as its contractions with the
pullbacks of the smooth sections of `V*` are. -/
theorem continuous_of_forall_contractCLM_dual_comp {Γ : Set (CotangentBundle I X)}
    {Z : Type*} [TopologicalSpace Z]
    {g : Z → BundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) 𝕜 Γ}
    (h : ∀ (ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y)
      (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))),
      Continuous fun a ↦ contractCLM (V := (ContinuousMap.ofClass f) *ᵖ V)
        (Pullback.contMDiff_dual_comp f hε) (g a)) :
    Continuous g :=
  continuous_iff.2 fun ε hε ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      -- A cut-off frame of `V` around `f x₀`, with cutoff `ψ`.
      obtain ⟨ψ, hψ, hψ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := J)
        (n := ∞) ((trivializationAt F V (f x₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V (f x₀)))
      -- A smooth function `ρ`, equal to `1` near `x₀`, supported where `ψ ∘ f = 1`.
      obtain ⟨ρ, hρs, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I)
        (n := ∞) ((isOpen_interior.preimage f.contMDiff.continuous).mem_nhds
          (mem_interior_iff_mem_nhds.2 hψ1) : f ⁻¹' interior {y | ψ y = 1} ∈ 𝓝 x₀)
      have hρ : ∀ x, ρ x ≠ 0 → ψ (f x) = 1 := fun x hx ↦
        interior_subset (hρs (subset_tsupport _ hx))
      refine ⟨ρ, hρ1, ?_⟩
      -- In the frame, `ρ ⟨g a, ε⟩` is a sum of smooth multiples of the given contractions.
      refine (continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM (ρ * contractSection hε
          (((trivializationAt F V (f x₀)).cutoffFrameSection ψ hψ
            (Module.finBasis ℝ F j)).pullback f))).continuous.comp
          (h _ ((trivializationAt F V (f x₀)).contMDiff_cutoffDualFrame hψ
            (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j))))).congr
        fun a ↦ BundleTest.ChartWaveFrontSpace.ext ?_
      simp only [Function.comp_apply, BundleTest.ChartWaveFrontSpace.toFunctional_sum,
        ScalarWaveFrontSpace.toFunctional_smulLeftCLM, toFunctional_contractCLM]
      rw [smulLeftDualCLM_mapCLM_eq_sum hψ hρ hε]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (toFunctional_contractCLM _ _)

end BundleWaveFrontSpace

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

namespace BundleWaveFrontSpace

variable {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include hN in
/-- The pullback of the elements of `𝓓'_Γ(Y; V)`, as a linear map into `𝓓'_{f^* Γ}(X; f*V)`. -/
private def bundlePullbackₗ :
    BundleWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜]
      BundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) 𝕜 (f.covectorPullback Γ) where
  toFun u := mk (u.toBundleDistribution.bundlePullback f fun p hp ↦
      hN p (u.waveFrontSet_toBundleDistribution_subset hp))
    ((waveFrontSet_bundlePullback_subset f _).trans
      (ContMDiffMap.covectorPullback_mono u.waveFrontSet_toBundleDistribution_subset))
  map_add' u v := ext (by
    simp only [toBundleDistribution_mk, map_add]
    exact bundlePullback_add f _ _)
  map_smul' a u := ext (by
    simp only [toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundlePullback_smul f a _)

include hN in
private theorem toBundleDistribution_bundlePullbackₗ (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (bundlePullbackₗ hN u).toBundleDistribution =
      u.toBundleDistribution.bundlePullback f fun p hp ↦
        hN p (u.waveFrontSet_toBundleDistribution_subset hp) :=
  toBundleDistribution_mk _ _

include hΓ hcone hΓ0 hN in
/-- **Continuity of the pullback of distributional sections in the normal topology.** Let `Γ` be a
cone of nonzero covectors of `Y`, closed in the complement of the zero section, which does not meet
the normal set of `f`. Then the pullback `f^* T` of distributional sections of `V`
(`TauCeti.BundleDistribution.bundlePullback`) is a continuous linear map from `𝓓'_Γ(Y; V)` to
`𝓓'_{f^* Γ}(X; f*V)`, for the normal topologies. -/
def bundlePullbackCLM :
    BundleWaveFrontSpace F V 𝕜 Γ →L[𝕜]
      BundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) 𝕜 (f.covectorPullback Γ) :=
  ⟨bundlePullbackₗ hN, continuous_of_forall_contractCLM_dual_comp fun ε hε ↦
    (ScalarWaveFrontSpace.pullbackCLM hΓ hcone hΓ0 hN ∘L contractCLM hε).continuous.congr
      fun u ↦ BundleTest.ChartWaveFrontSpace.ext <| by
        simp only [ContinuousLinearMap.comp_apply, ScalarWaveFrontSpace.toFunctional_pullbackCLM,
          toFunctional_contractCLM]
        refine Eq.trans ?_ (toFunctional_contractCLM _ _).symm
        rw [LinearMap.toFun_eq_coe, toBundleDistribution_bundlePullbackₗ, mapCLM_bundlePullback]⟩

include hΓ hcone hΓ0 hN in
-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercion inside the type of the
-- left-hand side, so the simpNF linter rejects it.
/-- The underlying distributional section of the pullback in `𝓓'_{f^* Γ}(X; f*V)` is the pullback
`f^* T`. -/
theorem toBundleDistribution_bundlePullbackCLM (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (bundlePullbackCLM hΓ hcone hΓ0 hN u).toBundleDistribution =
      u.toBundleDistribution.bundlePullback f fun p hp ↦
        hN p (u.waveFrontSet_toBundleDistribution_subset hp) :=
  toBundleDistribution_mk _ _

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
