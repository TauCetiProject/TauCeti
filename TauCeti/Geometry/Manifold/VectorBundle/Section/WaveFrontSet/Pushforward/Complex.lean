/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward

/-!
# The complex wave front set of a pushforward of densities with values in a complex bundle

Let `f : X → Y` be a smooth map of manifolds, `V → Y` a smooth complex vector bundle of finite rank
and `T` a real functional on the tests of the pullback bundle `f*V`. For `V = B*` this is a
distribution density on `X` with values in `f*B`, and its pushforward `f_* T`
(`TauCeti.BundleTest.Pullback.pushforward`), defined when `f` is proper on the support of `T`, is a
distribution density on `Y` with values in `B`. Let `T_ℂ` be the complex-linear functional with real
part `T` (`CompactConvergenceCLM.extendComplexCLM`). Since `(f_* T)_ℂ = f_* (T_ℂ)`
(`TauCeti.BundleTest.Pullback.extendComplexCLM_pushforward`), Hörmander's bound for the wave front
set of a pushforward holds for the complex wave front sets:

`WF((f_* T)_ℂ) ⊆ {(f x, η) | x ∈ supp T, η ∘ D f(x) = 0 or (x, η ∘ D f(x)) ∈ WF(T_ℂ)}`

(`TauCeti.BundleTest.Pullback.waveFrontSet_extendComplexCLM_pushforward_subset`), and similarly for
the pushforward with a cutoff, along maps with surjective differential, and with a fixed cone.

Applied to `T` itself, the bound for `WF(f_* T)`
(`TauCeti.BundleTest.Pullback.waveFrontSet_pushforward_subset`) is the symmetrization of this one:
`WF(T) = WF(T_ℂ) ∪ -WF(T_ℂ)`
(`TauCeti.BundleTest.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`), so it always allows a
covector `(f x, -η)` together with `(f x, η)`. The bound here excludes `(f x, -η)` unless
`(x', -η ∘ D f(x'))` lies in `WF(T_ℂ)`, or `η ∘ D f(x') = 0`, for some `x'` in the support of `T`
over `f x`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles) and
  Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3 and §6
  (pushforward along maps proper on the support).
-/

public section

open Bundle Set Function CompactConvergenceCLM
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]
  {f : C^∞⟮I, X; J, Y⟯} {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] ℝ}

/-- **The complex wave front set of a pushforward with a cutoff** (Hörmander I, Theorem 8.2.13, for
densities with values in a complex bundle). Every covector `(y, η)` in the wave front set of
`(f_* (χ T))_ℂ` lies over a point `x ∈ supp χ ∩ supp T` with `f x = y`, at which either
`η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies in the wave front set of `T_ℂ`. -/
theorem waveFrontSet_extendComplexCLM_cutoffPushforwardCLM_subset {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] ℝ) :
    waveFrontSet J (extendComplexCLM (cutoffPushforwardCLM χ hχ f T)) ⊆
      {p | ∃ x ∈ tsupport χ ∩ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I (extendComplexCLM T))} := by
  rw [extendComplexCLM_cutoffPushforwardCLM, ← dsupport_extendComplexCLM T]
  exact waveFrontSet_cutoffPushforwardCLM_subset hχ f _

/-- **The complex wave front set of a pushforward** (Hörmander I, Theorem 8.2.13, for densities with
values in a complex bundle). If `f` is proper on the support of `T`, every covector `(y, η)` in the
wave front set of `(f_* T)_ℂ` lies over a point `x ∈ supp T` with `f x = y`, at which either
`η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies in the wave front set of `T_ℂ`. -/
theorem waveFrontSet_extendComplexCLM_pushforward_subset (hT : IsProperOnSupport ⇑T f) :
    waveFrontSet J (extendComplexCLM (pushforward T hT)) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I (extendComplexCLM T))} := by
  rw [extendComplexCLM_pushforward hT, ← dsupport_extendComplexCLM T]
  exact waveFrontSet_pushforward_subset _

/-- **The complex wave front set of a pushforward along a submersion.** If `f` is proper on the
support of `T` and its differential is surjective at every point of this support, every covector
`(y, η)` in the wave front set of `(f_* T)_ℂ` lies over a point `x ∈ supp T` with `f x = y` and
`(x, η ∘ D f(x))` in the wave front set of `T_ℂ`. -/
theorem waveFrontSet_extendComplexCLM_pushforward_subset_of_surjective
    (hT : IsProperOnSupport ⇑T f) (hf : ∀ x ∈ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (extendComplexCLM (pushforward T hT)) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I (extendComplexCLM T)} := by
  rw [← dsupport_extendComplexCLM T] at hf ⊢
  rw [extendComplexCLM_pushforward hT]
  exact waveFrontSet_pushforward_subset_of_surjective _ hf

/-- **The complex wave front set of a pushforward, with a fixed cone.** If `T` is supported in `C`
and the wave front set of `T_ℂ` lies in `Γ`, the wave front set of `(f_* T)_ℂ` lies in the cone
`f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`), which does not depend on `T`. The cone `Γ` need
not be symmetric. -/
theorem waveFrontSet_extendComplexCLM_pushforward_subset_covectorPushforward
    (hT : IsProperOnSupport ⇑T f) {C : Set X} (hTC : dsupport T ⊆ C)
    {Γ : Set (CotangentBundle I X)} (hTΓ : waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    waveFrontSet J (extendComplexCLM (pushforward T hT)) ⊆ f.covectorPushforward C Γ := by
  rw [extendComplexCLM_pushforward hT]
  exact waveFrontSet_pushforward_subset_covectorPushforward _
    ((dsupport_extendComplexCLM T).trans_subset hTC) hTΓ

end TauCeti.BundleTest.Pullback
