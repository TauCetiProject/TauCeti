/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM.ComplexLinear

/-!
# Constant multiples of tests, and functionals on the tests of a complex bundle

Let `V → M` be a real vector bundle which is also a vector bundle over a normed field extension `𝕜`
of `ℝ`, for instance a complex vector bundle over a real manifold. The compactly supported smooth
sections of `V` form a vector space over `𝕜`, and multiplication by a constant `c : 𝕜` is
continuous on them (an instance below), since it is the action of the smooth bundle map `v ↦ c v`
(`TauCeti.BundleTest.mapCLM_distribSMul_toLinearMap`).

So a functional `T` on the tests of `V` has the multiples `s ↦ T (c s)`
(`CompactConvergenceCLM.precompSMulCLM`), and for a complex bundle a real functional `T` has a
complex-linear extension `T_ℂ s = T s - i T (i s)` (`CompactConvergenceCLM.extendComplexCLM`). For
`V = B*`, the dual of a complex bundle `B`, the real functionals on tests of `V` are the
distribution densities with values in `B`, and `T_ℂ` is the same density read as a complex-linear
functional. A nonzero multiple of `T`, and the extension `T_ℂ`, have the support of `T`
(`TauCeti.BundleTest.dsupport_precompSMulCLM`, `TauCeti.BundleTest.dsupport_extendComplexCLM`), so a
map is proper on the support of one exactly when it is proper on the support of the other.

These are functionals on the tests of `V` itself. Distributional sections of `V` are instead
functionals on the tests of the bundle of maps from `V` to densities, and their complex-linear
extensions are treated in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles).
-/

public section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

/-! ### Constant multiples of tests -/

section ConstSMul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

variable (I F V) in
omit [VectorBundle ℝ F V] in
/-- Multiplication by a constant `c` on the fibres, as a family of real-linear maps, is a smooth
bundle map. -/
theorem contMDiff_distribSMul_toLinearMap (c : 𝕜) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ fun p : TotalSpace F V ↦
      (⟨p.proj, DistribSMul.toLinearMap ℝ (V p.proj) c p.snd⟩ : TotalSpace F V) :=
  (contMDiff_const (c := c)).smul_totalSpace contMDiff_id

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] in
/-- The closed support of the multiple `c s` of a bundle test lies in that of `s`. -/
theorem tsupport_smul_subset_of_normedAlgebra (c : 𝕜) (s : BundleTest I F V) :
    closure {x | (c • s) x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x hx h ↦ hx (by rw [smul_apply_of_normedAlgebra, h, smul_zero])

variable [LocallyCompactSpace E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

/-- Multiplication of tests by a constant `c` is the action of the smooth bundle map `v ↦ c v`. -/
theorem mapCLM_distribSMul_toLinearMap (c : 𝕜) (s : BundleTest I F V) :
    mapCLM (fun x ↦ DistribSMul.toLinearMap ℝ (V x) c)
      (contMDiff_distribSMul_toLinearMap I F V c) s = c • s :=
  BundleTest.ext fun x ↦ by
    rw [mapCLM_apply, smul_apply_of_normedAlgebra, DistribSMul.toLinearMap_apply]

/-- Multiplication by a constant of a normed field extension of `ℝ` acting on the bundle is
continuous on tests. -/
instance (priority := low) instContinuousConstSMulOfNormedAlgebra :
    ContinuousConstSMul 𝕜 (BundleTest I F V) :=
  ⟨fun c ↦ (mapCLM _ (contMDiff_distribSMul_toLinearMap I F V c)).continuous.congr
    (mapCLM_distribSMul_toLinearMap c)⟩

end ConstSMul

/-! ### Supports of functionals -/

section Support

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section PrecompSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- The multiple `s ↦ T (c s)` of a functional `T` is supported in the support of `T`. -/
theorem dsupport_precompSMulCLM_subset (c : 𝕜) (T : BundleTest I F V →L_c[ℝ] W) :
    dsupport ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) ⊆ dsupport ⇑T :=
  dsupport_subset_dsupport fun _ _ hT ↦ isVanishingOn_iff.2 fun s hs ↦ by
    rw [CompactConvergenceCLM.precompSMulCLM_apply]
    exact isVanishingOn_iff.1 hT _ ((tsupport_smul_subset_of_normedAlgebra c s).trans hs)

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the support of `T`. -/
@[simp]
theorem dsupport_precompSMulCLM {c : 𝕜} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] W) :
    dsupport ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) = dsupport ⇑T := by
  refine (dsupport_precompSMulCLM_subset c T).antisymm ?_
  convert dsupport_precompSMulCLM_subset c⁻¹
    (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) using 2
  ext s
  simp [smul_smul, hc]

end PrecompSMul

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The complex-linear extension `T_ℂ` of a real functional `T` on the tests of a complex bundle has
the support of `T`. -/
@[simp]
theorem dsupport_extendComplexCLM (T : BundleTest I F V →L_c[ℝ] ℝ) :
    dsupport ⇑(CompactConvergenceCLM.extendComplexCLM T) = dsupport ⇑T := by
  have key (U : Set M) : IsVanishingOn ⇑(CompactConvergenceCLM.extendComplexCLM T) U ↔
      IsVanishingOn ⇑T U := by
    refine ⟨fun hT ↦ isVanishingOn_iff.2 fun s hs ↦ ?_, fun hT ↦ isVanishingOn_iff.2 fun s hs ↦ ?_⟩
    · have h := isVanishingOn_iff.1 hT s hs
      rw [CompactConvergenceCLM.extendComplexCLM_apply] at h
      simpa using congrArg Complex.re h
    · rw [CompactConvergenceCLM.extendComplexCLM_apply, isVanishingOn_iff.1 hT s hs,
        isVanishingOn_iff.1 hT _ ((tsupport_smul_subset_of_normedAlgebra Complex.I s).trans hs)]
      simp
  ext x
  rw [← not_iff_not, notMem_dsupport_iff, notMem_dsupport_iff]
  simp only [key]

/-- A map is proper on the support of `T_ℂ` exactly when it is proper on the support of `T`. -/
theorem isProperOnSupport_extendComplexCLM_iff {Y : Type*} [TopologicalSpace Y] {f : M → Y}
    {T : BundleTest I F V →L_c[ℝ] ℝ} :
    IsProperOnSupport ⇑(CompactConvergenceCLM.extendComplexCLM T) f ↔ IsProperOnSupport ⇑T f := by
  simp only [isProperOnSupport_iff, dsupport_extendComplexCLM]

end Complex

end Support

end TauCeti.BundleTest
