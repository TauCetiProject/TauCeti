/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM.Complex

/-!
# Supports of multiples and complex-linear extensions of functionals on bundle tests

Let `V → M` be a real vector bundle which is also a vector bundle over a normed field extension `𝕜`
of `ℝ`, for instance a complex vector bundle over a real manifold. The compactly supported smooth
sections of `V` form a vector space over `𝕜`, and multiplication by a constant `c : 𝕜` is
continuous on them (`TauCeti.BundleTest.instContinuousConstSMulOfNormedAlgebra`).

So a functional `T` on the tests of `V` has the multiples `s ↦ T (c s)`
(`CompactConvergenceCLM.precompSMulCLM`), and for a complex bundle a real functional `T` has a
complex-linear extension `T_ℂ s = T s - i T (i s)` (`CompactConvergenceCLM.extendComplexCLM`). For
`V = B*`, the dual of a complex bundle `B`, the real functionals on tests of `V` are the
distribution densities with values in `B`, and `T_ℂ` is the same density read as a complex-linear
functional. A nonzero multiple of `T`, and the extension `T_ℂ`, have the support of `T`
(`TauCeti.BundleTest.dsupport_precompSMulCLM`, `TauCeti.BundleTest.dsupport_extendComplexCLM`), so a
map is proper on the support of one exactly when it is proper on the support of the other. The
contraction of a multiple of `T` with a smooth section `s` is the contraction of `T` with the same
multiple of `s` (`TauCeti.BundleTest.smulSectionDualCLM_precompSMulCLM`).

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
    dsupport ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) ⊆ dsupport ⇑T := by
  rw [show ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) = ⇑T ∘ (c • ·) from
    funext (CompactConvergenceCLM.precompSMulCLM_apply c T)]
  exact dsupport_comp_subset_dsupport _ (tsupport_smul_subset_of_normedAlgebra c)

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the support of `T`. -/
@[simp]
theorem dsupport_precompSMulCLM {c : 𝕜} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] W) :
    dsupport ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) = dsupport ⇑T := by
  rw [show ⇑(CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) = ⇑T ∘ (c • ·) from
    funext (CompactConvergenceCLM.precompSMulCLM_apply c T)]
  refine dsupport_comp_of_surjective (fun s ↦ ⟨c⁻¹ • s, smul_inv_smul₀ hc s⟩) fun s ↦
    (tsupport_smul_subset_of_normedAlgebra c s).antisymm ?_
  simpa only [inv_smul_smul₀ hc] using tsupport_smul_subset_of_normedAlgebra c⁻¹ (c • s)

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

/-! ### Contractions of multiples with sections -/

section Contraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- **Contracting a multiple with a section.** The contraction of the multiple `t ↦ T (c t)` of a
functional `T` with a smooth section `s` is the contraction of `T` with the multiple `c s`. -/
theorem smulSectionDualCLM_precompSMulCLM (c : 𝕜) (s : Cₛ^∞⟮I; F, V⟯)
    (T : BundleTest I F V →L_c[ℝ] W) :
    smulSectionDualCLM s (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) W c T) =
      smulSectionDualCLM (c • s) T := by
  ext φ
  rw [smulSectionDualCLM_apply, smulSectionDualCLM_apply,
    CompactConvergenceCLM.precompSMulCLM_apply]
  refine congrArg T (BundleTest.ext fun x ↦ ?_)
  rw [smul_apply_of_normedAlgebra, smulSectionCLM_apply, smulSectionCLM_apply,
    ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, smul_comm]

end Contraction

end TauCeti.BundleTest
