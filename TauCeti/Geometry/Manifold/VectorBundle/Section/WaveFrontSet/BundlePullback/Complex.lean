/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear

/-!
# Pulling distributional sections of complex vector bundles back along smooth maps

Let `f : X → Y` be a smooth map of manifolds and `V → Y` a smooth complex vector bundle of finite
rank. A distributional section `u` of `V` is a real functional, and it is the real part of exactly
one complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`). The wave front
set of `u` is symmetric under `ξ ↦ -ξ`, while that of `u_ℂ` need not be, and
`WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)`. The pullback `f^* u`
(`TauCeti.BundleDistribution.bundlePullback`) is constructed for `V` as a real bundle, and the
bound for its wave front set there is the symmetric one. This file shows that the pullback respects
the complex structure and deduces the bound for complex wave front sets.

* The pullback is defined for `u` exactly when it is defined for `u_ℂ`, since the normal set of `f`
  is symmetric (`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_extendComplexCLM_iff`).
* The pullback is complex-linear, `f^* (c u) = c f^* u`
  (`TauCeti.BundleDistribution.bundlePullback_constSMulCLM`), and commutes with the passage to
  complex-linear functionals, `(f^* u)_ℂ = f^* (u_ℂ)`
  (`TauCeti.BundleDistribution.extendComplexCLM_bundlePullback`).
* Hence `WF((f^* u)_ℂ) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(u_ℂ)}`
  (`TauCeti.BundleDistribution.waveFrontSet_extendComplexCLM_bundlePullback_subset`). A covector
  `-η ∘ D f(x)`, which the bound for `WF(f^* u)` always allows, is excluded unless it is itself the
  pullback of a covector of `WF(u_ℂ)` at `f x`.

The proof of `(f^* u)_ℂ = f^* (u_ℂ)` is that `u_ℂ` is characterized by `u_ℂ (i τ) = i u_ℂ τ` and
`Re u_ℂ = u`, and that the pullback commutes with bundle maps, with multiplication by constants and
with real parts (`TauCeti.BundleDistribution.bundlePullback_re_postcomp`).

One-sided bounds matter for products: a product of two distributions exists when no covector of one
wave front set is the negative of a covector of the other, and this can hold for the complex wave
front sets when it fails for their symmetrizations, as for the square of `(x + i0)⁻¹`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles) and Theorem 8.2.4 (the
  pullback of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2,
  Proposition 5.1 (the pullback on Euclidean domains).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution

variable {E' H' Y : Type*}
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]

variable {E H X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (f : C^∞⟮I, X; J, Y⟯) {u : BundleDistribution J Y F V}

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] in
/-- Multiplication by `c` on the fibres of `f*V`, written as the pullback of the bundle map `c` of
`V`, acts on distributional sections of `f*V` as the bundle map `c` of `f*V`: the fibre of `f*V` at
`x` is that of `V` at `f x`, with the same multiplication by `c`. -/
private theorem mapCLM_bundlePullback_fiberSMulCLM {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : ℂ) (S : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V) 𝕜) :
    mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := (ContinuousMap.ofClass f) *ᵖ V)
        (Pullback.contMDiff_hom_comp f (contMDiff_fiberSMulCLM F V c)) S =
      mapCLM (contMDiff_fiberSMulCLM F ((ContinuousMap.ofClass f) *ᵖ V) c) S :=
  mapCLM_congr (V := (ContinuousMap.ofClass f) *ᵖ V) (W := (ContinuousMap.ofClass f) *ᵖ V)
    _ _ (fun x ↦ ContinuousLinearMap.ext fun v ↦
      (fiberSMulCLM_apply F V c (f x) v).trans (fiberSMulCLM_apply F _ c x v).symm) _

/-- **The pullback is complex-linear**: `f^* (c u) = c f^* u` for a complex number `c` and a
distributional section `u` of a complex bundle. -/
theorem bundlePullback_constSMulCLM (c : ℂ)
    (h : ∀ p ∈ BundleTest.waveFrontSet J u, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (constSMulCLM c u).bundlePullback f
        (fun p hp ↦ h p (waveFrontSet_constSMulCLM_subset c u hp)) =
      constSMulCLM (V := (ContinuousMap.ofClass f) *ᵖ V) c (u.bundlePullback f h) := by
  simp only [constSMulCLM_eq_mapCLM]
  exact (bundlePullback_mapCLM f (contMDiff_fiberSMulCLM F V c) h).trans
    (mapCLM_bundlePullback_fiberSMulCLM f c _)

/-- **The pullback commutes with the passage to complex-linear functionals**:
`(f^* u)_ℂ = f^* (u_ℂ)` for a distributional section `u` of a complex bundle, where `u_ℂ` is the
complex-linear functional with real part `u`. -/
theorem extendComplexCLM_bundlePullback
    (h : ∀ p ∈ BundleTest.waveFrontSet J u, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    extendComplexCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (u.bundlePullback f h) =
      bundlePullback (𝕜 := ℂ) f (T := extendComplexCLM u)
        (comp_mfderiv_ne_zero_extendComplexCLM_iff.2 h) := by
  have hu := comp_mfderiv_ne_zero_extendComplexCLM_iff.2 h
  have hi := contMDiff_fiberSMulCLM (I := J) F V Complex.I (n := ∞)
  -- `u_ℂ` is an eigenvector of multiplication by `i`, and hence so is its pullback.
  have hI : mapCLM hi (extendComplexCLM u) = Complex.I • extendComplexCLM u := by
    ext τ
    rw [mapCLM_apply, extendComplexCLM_precompCLM_I, _root_.smul_apply, smul_eq_mul]
  have hpull := bundlePullback_mapCLM (𝕜 := ℂ) f hi hu
  simp only [hI] at hpull
  rw [bundlePullback_smul (𝕜 := ℂ) f _ hu, mapCLM_bundlePullback_fiberSMulCLM f Complex.I] at hpull
  -- So the pullback of `u_ℂ` is determined by its real part, which is the pullback of `u`.
  refine Eq.symm ((eq_extendComplexCLM (V := (ContinuousMap.ofClass f) *ᵖ V) fun τ ↦ ?_).trans ?_)
  · have hτ := DFunLike.congr_fun hpull τ
    rw [_root_.smul_apply, smul_eq_mul, mapCLM_apply] at hτ
    exact hτ.symm
  · rw [← bundlePullback_re_postcomp f hu]
    simp only [re_postcomp_extendComplexCLM]

/-- **The complex wave front set of the pullback** (Hörmander I, Theorem 8.2.4, for distributional
sections of a complex vector bundle). Every covector in the wave front set of the complex-linear
functional `(f^* u)_ℂ` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set of `u_ℂ`:

`WF((f^* u)_ℂ) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(u_ℂ)}`.

The bound for `WF(f^* u)` (`TauCeti.BundleDistribution.waveFrontSet_bundlePullback_subset`) is the
symmetrization of this one. -/
theorem waveFrontSet_extendComplexCLM_bundlePullback_subset
    (h : ∀ p ∈ BundleTest.waveFrontSet J u, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    BundleTest.waveFrontSet I
        (extendComplexCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (u.bundlePullback f h)) ⊆
      f.covectorPullback (BundleTest.waveFrontSet J (extendComplexCLM u)) := by
  rw [extendComplexCLM_bundlePullback]
  exact waveFrontSet_bundlePullback_subset (𝕜 := ℂ) f _

end TauCeti.BundleDistribution
