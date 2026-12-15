/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section

/-!
# The index of a complexified operator on sections

Let `D : Γ(V) → Γ(W)` be a real-linear operator between the smooth sections of real vector
bundles and `D_ℂ : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` its complexification
(`ContMDiffSection.complexifyLinearMap`). Through the identifications of the sections of `ℂ ⊗ V`
and `ℂ ⊗ W` with `ℂ ⊗ Γ(V)` and `ℂ ⊗ Γ(W)` (`ContMDiffSection.complexificationEquiv`), `D_ℂ` is the
base change of `D` (`ContMDiffSection.complexifyLinearMap_eq_arrowCongr`). So its kernel is
`ℂ ⊗ ker D`, its cokernel is `ℂ ⊗ coker D`, and `D_ℂ` has the same index `dim ker - dim coker` as
`D` (`ContMDiffSection.index_complexifyLinearMap`). This is how index statements for elliptic
operators between complex bundles, applied to the complexification of a real elliptic operator,
become statements about the real operator.
-/

public section

noncomputable section

open Bundle Module LinearMap
open scoped ContDiff Manifold TensorProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {r r' : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, TauCeti.IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, TauCeti.IsComplexificationTopology (W x)]

namespace ContMDiffSection

variable (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)

/-- The complexification of `D` is its base change `ℂ ⊗ D`, read on the sections of the
complexified bundles. -/
theorem complexifyLinearMap_eq_arrowCongr :
    complexifyLinearMap D = (complexificationEquiv I F r V).arrowCongr
      (complexificationEquiv I G r' W) (D.baseChange ℂ) := by
  refine (eq_complexifyLinearMap_iff.2 fun s ↦ ?_).symm
  simp [LinearEquiv.arrowCongr_apply, complexificationEquiv_tmul_eq_smul]

/-- **The complexification of an operator on sections has the same index**
`dim ker - dim coker` as the operator: the complex dimensions of the kernel and cokernel of the
complexification are the real dimensions of those of the operator. -/
@[simp]
theorem index_complexifyLinearMap : (complexifyLinearMap D).index = D.index := by
  rw [complexifyLinearMap_eq_arrowCongr, LinearMap.index_arrowCongr, LinearMap.index_baseChange]

end ContMDiffSection
