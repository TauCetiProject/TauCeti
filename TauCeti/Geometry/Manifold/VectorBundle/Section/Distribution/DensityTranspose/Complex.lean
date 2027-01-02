/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest.Complex

/-!
# Density transposes of complex-linear operators

Let `M` and `N` be smooth manifolds with finite-dimensional models and `V → M`, `W → N` finite-rank
smooth complex vector bundles, with bundles of complex-linear dual densities
`Vᵈ = Hom_ℂ(V, ℂ ⊗ |Λ|_M)` and `Wᵈ = Hom_ℂ(W, ℂ ⊗ |Λ|_N)` (`TauCeti.DensityBundle.ComplexDual`).
Let `B` be a complex-linear operator from the tests of `W` to those of `V` whose underlying
real-linear operator has a density transpose `B'` (`ContinuousLinearMap.IsDensityTranspose`),

`∫ (B' φ) (t) = ∫ φ (B t)`.

Then `B'` is complex-linear for the complex structures of the dual-density tests, on which a
complex number `c` acts by precomposition with the fibrewise multiplication by `c`
(`ContinuousLinearMap.IsDensityTranspose.apply_precompCLM_fiberSMulCLM`). Reading the dual-density
tests of `V` and `W` as the tests of `Vᵈ` and `Wᵈ` through their real parts
(`TauCeti.BundleTest.complexDualEquiv`), it is therefore a complex-linear operator from the tests of
`Vᵈ` to those of `Wᵈ`, the **complex density transpose**
`ContinuousLinearMap.IsDensityTranspose.complexTranspose`.

## Main declarations

* `ContinuousLinearMap.IsDensityTranspose.apply_precompCLM_fiberSMulCLM`: a density transpose of a
  complex-linear operator is complex-linear.
* `ContinuousLinearMap.IsDensityTranspose.complexTranspose`: the complex density transpose, with
  real part `ContinuousLinearMap.IsDensityTranspose.complexDualEquiv_complexTranspose`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (operators between sections of vector bundles and their transposes on
  dual-density sections).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]
  {B : BundleTest J G W →L[ℂ] BundleTest I F V}
  {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W}

local notation "F'" => ComplexDualModel F
local notation "G'" => ComplexDualModel G
local notation "Vᵈ" => ComplexDual I V

namespace ContinuousLinearMap.IsDensityTranspose

omit [FiniteDimensional ℂ F] [∀ x, ContinuousSMul ℂ (V x)] [∀ y, ContinuousSMul ℂ (W y)] in
/-- **A density transpose of a complex-linear operator is complex-linear** for the complex
structures of the dual-density tests, on which a complex number `c` acts by precomposition with the
fibrewise multiplication by `c`. -/
theorem apply_precompCLM_fiberSMulCLM (h : (B.restrictScalars ℝ).IsDensityTranspose B') (c : ℂ)
    (φ : DualDensityTest I M F V) :
    B' (precompCLM (contMDiff_fiberSMulCLM F V c) φ) =
      precompCLM (contMDiff_fiberSMulCLM G W c) (B' φ) := by
  refine BundleTest.ext_integralDensity fun t ↦ ?_
  have h' := isDensityTranspose_iff.1 h φ (c • t)
  simp only [coe_restrictScalars', map_smul, smul_apply_of_normedAlgebra] at h'
  rw [isDensityTranspose_iff.1 h]
  simpa only [precompCLM_apply, comp_apply, fiberSMulCLM_apply, coe_restrictScalars'] using h'.symm

/-- **The complex density transpose.** Let `B` be a complex-linear operator from the tests of `W` to
those of `V` whose underlying real-linear operator has a density transpose `B'`,
`∫ (B' φ) (t) = ∫ φ (B t)`. This is the same transpose as a complex-linear operator from the tests
of `Hom_ℂ(V, ℂ ⊗ |Λ|_M)` to those of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)`: its value at `φ` has real part
`B' (Re φ)` (`ContinuousLinearMap.IsDensityTranspose.complexDualEquiv_complexTranspose`). -/
def complexTranspose (h : (B.restrictScalars ℝ).IsDensityTranspose B') :
    BundleTest I F' Vᵈ →L[ℂ] BundleTest J G' (ComplexDual J W) where
  toFun φ := complexDualEquiv.symm (B' (complexDualEquiv φ))
  map_add' φ φ' := by simp only [map_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ContinuousLinearEquiv.symm_apply_eq, complexDualEquiv_smul,
      complexDualEquiv_smul, h.apply_precompCLM_fiberSMulCLM,
      ContinuousLinearEquiv.apply_symm_apply]
  cont := complexDualEquiv.symm.continuous.comp (B'.continuous.comp complexDualEquiv.continuous)

omit [FiniteDimensional ℂ F] in
/-- The real part of the complex density transpose at `φ` is the density transpose at the real part
of `φ`. -/
@[simp]
theorem complexDualEquiv_complexTranspose (h : (B.restrictScalars ℝ).IsDensityTranspose B')
    (φ : BundleTest I F' Vᵈ) :
    complexDualEquiv (h.complexTranspose φ) = B' (complexDualEquiv φ) :=
  complexDualEquiv.apply_symm_apply _

end ContinuousLinearMap.IsDensityTranspose
