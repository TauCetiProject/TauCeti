/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ConstSMul

/-!
# Pushforward of distribution densities with values in complex vector bundles

Let `f : X → Y` be a smooth map of manifolds and `V → Y` a smooth vector bundle over a normed field
extension `𝕜` of `ℝ`, for instance a complex vector bundle. The pullback `f*V` is again a bundle
over `𝕜`, with fibre `V (f x)` at `x`, and pulling tests back commutes with multiplication by the
constants of `𝕜` (`TauCeti.BundleTest.Pullback.cutoffCompCLM_smul_of_normedAlgebra`). So the
pushforward of functionals on the tests of `f*V`, which is defined for `V` as a real bundle
(`TauCeti.BundleTest.Pullback.pushforward`), respects the `𝕜`-linear structure. Writing `c T` for
the functional `s ↦ T (c s)`,

* `f_* (c T) = c f_* T` (`TauCeti.BundleTest.Pullback.pushforward_precompSMulCLM`);
* for a complex bundle and a real functional `T` with complex-linear extension
  `T_ℂ s = T s - i T (i s)`, the extension of the pushforward is the pushforward of the extension,
  `(f_* T)_ℂ = f_* (T_ℂ)` (`TauCeti.BundleTest.Pullback.extendComplexCLM_pushforward`).

The same statements hold for the pushforwards `f_* (χ T)` with a smooth compactly supported
cutoff `χ`. The second one also holds for the pushforward `f_*^ϕ T = f_* (T ∘ ϕ)` through a smooth
family of complex-linear maps `ϕ x : V (f x) → U x`, for a complex bundle `U` over `X`
(`TauCeti.BundleTest.Pullback.extendComplexCLM_mapPushforward`).

When `V = B*` is the dual of a complex bundle `B → Y`, the real functionals on the tests of `V` are
the distribution densities with values in `B`, and those on the tests of `f*V` are the distribution
densities with values in `f*B`. So the pushforward of densities with values in a complex bundle is
complex-linear, and it does not matter whether a density is read as a real functional or as the
corresponding complex-linear one.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3
  (pushforward along maps proper on the support).
-/

public section

open Bundle CompactConvergenceCLM Set
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y]

/-! ### Multiples by constants -/

section ConstSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, IsScalarTower ℝ 𝕜 (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V J]

/-- **Cutoff pullbacks of tests are `𝕜`-linear**: `χ f^*(c s) = c (χ f^*s)` for a constant `c` of a
normed field extension `𝕜` of `ℝ` acting on the bundle. -/
theorem cutoffCompCLM_smul_of_normedAlgebra [LocallyCompactSpace E] (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) (c : 𝕜) (s : BundleTest J F V) :
    cutoffCompCLM χ hχ f (c • s) = c • cutoffCompCLM χ hχ f s := by
  ext x
  rw [cutoffCompCLM_apply, smul_apply_of_normedAlgebra, smul_apply_of_normedAlgebra]
  -- The fibre of `f*V` at `x` is `V (f x)`, with the same multiplication by `c`.
  exact (smul_comm (χ x) c (s (f x))).trans
    (congrArg (c • ·) (cutoffCompCLM_apply χ hχ f s x).symm)

section Cutoff

variable [LocallyCompactSpace E] {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousConstSMul ℝ W]

/-- **The pushforward with a cutoff is `𝕜`-linear**: `f_* (χ c T) = c f_* (χ T)`, where `c T` is the
functional `s ↦ T (c s)`. -/
theorem cutoffPushforwardCLM_precompSMulCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (c : 𝕜)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    cutoffPushforwardCLM χ hχ f (precompSMulCLM (RingHom.id ℝ) W c T) =
      precompSMulCLM (RingHom.id ℝ) W c (cutoffPushforwardCLM χ hχ f T) := by
  ext s
  rw [cutoffPushforwardCLM_apply, precompSMulCLM_apply, precompSMulCLM_apply,
    cutoffPushforwardCLM_apply, cutoffCompCLM_smul_of_normedAlgebra]

end Cutoff

/-- Values of the pushforward on a multiple `c s` of a test, with a cutoff which serves `s`. -/
private theorem pushforward_const_smul_apply [FiniteDimensional ℝ E] [T2Space X] {W : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) (c : 𝕜) (s : BundleTest J F V) {χ : C^∞⟮I, X; ℝ⟯}
    (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    pushforward T hT (c • s) = T (c • cutoffCompCLM χ hχc f s) := by
  rw [← cutoffCompCLM_smul_of_normedAlgebra]
  exact pushforward_apply_eq_cutoffCompCLM hT _ hχc <| hχ.filter_mono <| nhdsSet_mono <|
    inter_subset_inter_right _ (preimage_mono (tsupport_smul_subset_of_normedAlgebra c s))

/-- **The pushforward is `𝕜`-linear**: `f_* (c T) = c f_* T`, where `c T` is the functional
`s ↦ T (c s)`. -/
theorem pushforward_precompSMulCLM [FiniteDimensional ℝ E] [T2Space X] {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [LocallyConvexSpace ℝ W] {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) (c : 𝕜)
    (hcT : IsProperOnSupport ⇑(precompSMulCLM (RingHom.id ℝ) W c T) f :=
      hT.mono (dsupport_precompSMulCLM_subset c T)) :
    pushforward (precompSMulCLM (RingHom.id ℝ) W c T) hcT =
      precompSMulCLM (RingHom.id ℝ) W c (pushforward T hT) := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [precompSMulCLM_apply, pushforward_const_smul_apply hT c s hχc hχ,
    pushforward_apply_eq_cutoffCompCLM hcT s hχc (hχ.filter_mono (nhdsSet_mono
      (inter_subset_inter_left _ (dsupport_precompSMulCLM_subset c T)))), precompSMulCLM_apply]

end ConstSMul

/-! ### Complex-linear extensions -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]

/-- **The pushforward with a cutoff commutes with the passage to complex-linear functionals**:
`(f_* (χ T))_ℂ = f_* (χ T_ℂ)`. -/
theorem extendComplexCLM_cutoffPushforwardCLM [LocallyCompactSpace E] (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] ℝ) :
    extendComplexCLM (cutoffPushforwardCLM χ hχ f T) =
      cutoffPushforwardCLM χ hχ f (extendComplexCLM T) := by
  ext s
  rw [extendComplexCLM_apply, cutoffPushforwardCLM_apply, cutoffPushforwardCLM_apply,
    cutoffPushforwardCLM_apply, cutoffCompCLM_smul_of_normedAlgebra, extendComplexCLM_apply]

/-- **The pushforward commutes with the passage to complex-linear functionals**:
`(f_* T)_ℂ = f_* (T_ℂ)` for a real functional `T` on the tests of `f*V`, where `T_ℂ` is the
complex-linear functional with real part `T`. -/
theorem extendComplexCLM_pushforward [FiniteDimensional ℝ E] [T2Space X] {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] ℝ} (hT : IsProperOnSupport ⇑T f)
    (hT' : IsProperOnSupport ⇑(extendComplexCLM T) f :=
      isProperOnSupport_extendComplexCLM_iff.2 hT) :
    extendComplexCLM (pushforward T hT) = pushforward (extendComplexCLM T) hT' := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [extendComplexCLM_apply, pushforward_const_smul_apply hT Complex.I s hχc hχ,
    pushforward_apply_eq_cutoffCompCLM hT s hχc hχ,
    pushforward_apply_eq_cutoffCompCLM hT' s hχc (by rwa [dsupport_extendComplexCLM]),
    extendComplexCLM_apply]

/-- **The pushforward through a complex-linear bundle morphism commutes with the passage to
complex-linear functionals**: `(f_*^ϕ T)_ℂ = f_*^ϕ (T_ℂ)` for a real functional `T` on the tests of
a complex bundle `U` over `X` and a smooth family of complex-linear maps `ϕ x : V (f x) → U x`. -/
theorem extendComplexCLM_mapPushforward [FiniteDimensional ℝ E] [T2Space X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] {U : X → Type*} [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, Module ℂ (U x)] [∀ x, IsScalarTower ℝ ℂ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)] [FiberBundle G U]
    [VectorBundle ℝ G U] [VectorBundle ℂ G U] [ContMDiffVectorBundle ∞ G U I]
    {f : C^∞⟮I, X; J, Y⟯} {ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x}
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
    (hϕI : ∀ x v, ϕ x (Complex.I • v) = Complex.I • ϕ x v)
    {T : BundleTest I G U →L_c[ℝ] ℝ} (hT : IsProperOnSupport ⇑T f)
    (hT' : IsProperOnSupport ⇑(extendComplexCLM T) f :=
      isProperOnSupport_extendComplexCLM_iff.2 hT) :
    extendComplexCLM (mapPushforward ϕ hϕ T hT) =
      mapPushforward ϕ hϕ (extendComplexCLM T) hT' := by
  simp only [mapPushforward_eq_pushforward]
  refine (extendComplexCLM_pushforward _).trans ?_
  congr 1
  exact extendComplexCLM_precompCompactConvergenceCLM_mapCLM hϕ hϕI T

end Complex

end TauCeti.BundleTest.Pullback
