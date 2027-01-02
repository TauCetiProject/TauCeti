/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.ComplexDual
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest

/-!
# Tests of the complex-linear dual densities of a complex vector bundle

Let `V` be a finite-rank smooth complex vector bundle over a real manifold `M` with density line
`|Λ|`, and let `Vᵈ = Hom_ℂ(V, ℂ ⊗ |Λ|)` be its bundle of complex-linear dual densities
(`TauCeti.DensityBundle.ComplexDual`). Dual-density tests (`TauCeti.DualDensityTest`) are
real-linear also for complex bundles: those of `V` have values in `Hom_ℝ(V, |Λ|)`. Taking real parts
identifies the two kinds of duals, and gives isomorphisms of topological vector spaces between

* the bundle tests `φ` of `Vᵈ` and the dual-density tests of `V`, by `φ ↦ (v ↦ Re (φ v))`
  (`TauCeti.BundleTest.complexDualEquiv`);
* the dual-density tests `ψ` of `Vᵈ` and the bundle tests `s` of `V`, by `ψ ℓ = Re (ℓ s)`
  (`TauCeti.DualDensityTest.complexDoubleDualEquiv`). This is the complex form of
  `TauCeti.DualDensityTest.doubleDualEquiv`.

Both identifications preserve supports and are complex-linear, where a complex number `c` acts on
dual-density tests by precomposition with the fibrewise multiplication by `c`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles and their test sections).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti

open DensityBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

namespace BundleTest

/-- **Tests of the complex-linear dual densities are dual-density tests.** The bundle tests `φ` of
`Hom_ℂ(V, ℂ ⊗ |Λ|)` are identified with the dual-density tests of `V`, with values in
`Hom_ℝ(V, |Λ|)`, by taking real parts: `φ` goes to `x ↦ (v ↦ Re (φ x v))`
(`TauCeti.BundleTest.complexDualEquiv_apply_apply`). -/
def complexDualEquiv :
    BundleTest I (ComplexDualModel F) (ComplexDual I V) ≃L[ℝ] DualDensityTest I M F V :=
  .ofContinuousLinearMap
    (mapCLM (fun x ↦ (ComplexDual.realPartEquiv I V x).toLinearEquiv.toLinearMap)
      ComplexDual.contMDiff_realPartEquiv)
    (mapCLM (fun x ↦ (ComplexDual.realPartEquiv I V x).symm.toLinearEquiv.toLinearMap)
      ComplexDual.contMDiff_realPartEquiv_symm)
    (ContinuousLinearMap.ext fun φ ↦ BundleTest.ext fun x ↦ by simp)
    (ContinuousLinearMap.ext fun φ ↦ BundleTest.ext fun x ↦ by simp)

/-- At each point, the dual-density test of `φ` is the image of `φ` under
`TauCeti.DensityBundle.ComplexDual.realPartEquiv`. -/
theorem complexDualEquiv_apply (φ : BundleTest I (ComplexDualModel F) (ComplexDual I V)) (x : M) :
    complexDualEquiv φ x = ComplexDual.realPartEquiv I V x (φ x) :=
  mapCLM_apply _ _ φ x

/-- The dual-density test of a test `φ` of `Hom_ℂ(V, ℂ ⊗ |Λ|)` is its real part. -/
@[simp]
theorem complexDualEquiv_apply_apply (φ : BundleTest I (ComplexDualModel F) (ComplexDual I V))
    (x : M) (v : V x) :
    complexDualEquiv φ x v = realPart (DensityBundle I M x) (φ x v) := by
  rw [complexDualEquiv_apply, ComplexDual.realPartEquiv_apply_apply]

/-- The test of `Hom_ℂ(V, ℂ ⊗ |Λ|)` of a dual-density test `φ` has the value at `x` with real part
`φ x`. -/
@[simp]
theorem complexDualEquiv_symm_apply (φ : DualDensityTest I M F V) (x : M) :
    complexDualEquiv.symm φ x = (ComplexDual.realPartEquiv I V x).symm (φ x) :=
  mapCLM_apply _ _ φ x

/-- A test of `Hom_ℂ(V, ℂ ⊗ |Λ|)` and its real part vanish at the same points. -/
@[simp]
theorem complexDualEquiv_apply_eq_zero_iff
    {φ : BundleTest I (ComplexDualModel F) (ComplexDual I V)} {x : M} :
    complexDualEquiv φ x = 0 ↔ φ x = 0 := by
  rw [complexDualEquiv_apply, ContinuousLinearEquiv.map_eq_zero_iff]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- Taking real parts is complex-linear: the real part of `c φ` is the real part of `φ` precomposed
with the fibrewise multiplication by `c`. -/
@[simp]
theorem complexDualEquiv_smul (c : ℂ)
    (φ : BundleTest I (ComplexDualModel F) (ComplexDual I V)) :
    complexDualEquiv (c • φ) =
      precompCLM (contMDiff_fiberSMulCLM F V c) (complexDualEquiv φ) :=
  BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [complexDualEquiv_apply, smul_apply_of_normedAlgebra, ComplexDual.realPartEquiv_smul_apply,
      precompCLM_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply, complexDualEquiv_apply]

end BundleTest

namespace DualDensityTest

open BundleTest

variable [FiniteDimensional ℂ F]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Taking real parts is a smooth section of `Hom(Hom_ℂ(V, ℂ ⊗ |Λ|), Hom_ℝ(V, |Λ|))`. -/
private theorem contMDiff_realPartEquiv_section :
    ContMDiff I (I.prod 𝓘(ℝ, ComplexDualModel F →L[ℝ] (F →L[ℝ] ℝ))) ∞ fun x ↦
      TotalSpace.mk' (ComplexDualModel F →L[ℝ] (F →L[ℝ] ℝ))
        (E := fun x ↦ ComplexDual I V x →L[ℝ] (V x →L[ℝ] DensityBundle I M x)) x
        (ComplexDual.realPartEquiv I V x).toContinuousLinearMap :=
  (contMDiff_hom_bundle_iff _).2 ComplexDual.contMDiff_realPartEquiv

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The inverse of taking real parts is a smooth section of
`Hom(Hom_ℝ(V, |Λ|), Hom_ℂ(V, ℂ ⊗ |Λ|))`. -/
private theorem contMDiff_realPartEquiv_symm_section :
    ContMDiff I (I.prod 𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] ComplexDualModel F)) ∞ fun x ↦
      TotalSpace.mk' ((F →L[ℝ] ℝ) →L[ℝ] ComplexDualModel F)
        (E := fun x ↦ (V x →L[ℝ] DensityBundle I M x) →L[ℝ] ComplexDual I V x) x
        (ComplexDual.realPartEquiv I V x).symm.toContinuousLinearMap :=
  (contMDiff_hom_bundle_iff _).2 ComplexDual.contMDiff_realPartEquiv_symm

/-- **Dual-density tests of the complex-linear dual densities are tests.** The dual-density tests
`ψ` of `Hom_ℂ(V, ℂ ⊗ |Λ|)` are identified with the bundle tests `s` of `V` by `ψ ℓ = Re (ℓ s)`
(`TauCeti.DualDensityTest.realPart_apply_complexDoubleDualEquiv_apply`). -/
def complexDoubleDualEquiv :
    DualDensityTest I M (ComplexDualModel F) (ComplexDual I V) ≃L[ℝ] BundleTest I F V :=
  (ContinuousLinearEquiv.ofContinuousLinearMap
    (precompCLM contMDiff_realPartEquiv_symm_section) (precompCLM contMDiff_realPartEquiv_section)
    (by ext ψ x r; simp) (by ext ψ x ℓ; simp)).trans
  doubleDualEquiv

/-- The test `s` of `V` of a dual-density test `ψ` of `Hom_ℂ(V, ℂ ⊗ |Λ|)` is characterized by
`Re (ℓ (s x)) = ψ x ℓ` for every complex-linear dual density `ℓ` at `x`. -/
@[simp]
theorem realPart_apply_complexDoubleDualEquiv_apply
    (ψ : DualDensityTest I M (ComplexDualModel F) (ComplexDual I V)) (x : M)
    (ℓ : ComplexDual I V x) :
    realPart (DensityBundle I M x) (ℓ (complexDoubleDualEquiv ψ x)) = ψ x ℓ := by
  rw [← ComplexDual.realPartEquiv_apply_apply, complexDoubleDualEquiv,
    ContinuousLinearEquiv.trans_apply, apply_doubleDualEquiv_apply]
  simp

/-- The dual-density test of `Hom_ℂ(V, ℂ ⊗ |Λ|)` of a test `s` of `V` is `ℓ ↦ Re (ℓ s)`. -/
@[simp]
theorem complexDoubleDualEquiv_symm_apply_apply (s : BundleTest I F V) (x : M)
    (ℓ : ComplexDual I V x) :
    complexDoubleDualEquiv.symm s x ℓ = realPart (DensityBundle I M x) (ℓ (s x)) := by
  rw [← realPart_apply_complexDoubleDualEquiv_apply (complexDoubleDualEquiv.symm s) x ℓ,
    ContinuousLinearEquiv.apply_symm_apply]

/-- A dual-density test of `Hom_ℂ(V, ℂ ⊗ |Λ|)` and its test of `V` vanish at the same points, so
they have the same support. -/
@[simp]
theorem complexDoubleDualEquiv_apply_eq_zero_iff
    {ψ : DualDensityTest I M (ComplexDualModel F) (ComplexDual I V)} {x : M} :
    complexDoubleDualEquiv ψ x = 0 ↔ ψ x = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun ℓ ↦ ?_, fun h ↦ ?_⟩
  · rw [← realPart_apply_complexDoubleDualEquiv_apply, h, map_zero, map_zero, _root_.zero_apply]
  · rw [complexDoubleDualEquiv, ContinuousLinearEquiv.trans_apply,
      doubleDualEquiv_apply_eq_zero_iff]
    exact precompCLM_apply_eq_zero _ h

/-- The identification of dual-density tests of `Hom_ℂ(V, ℂ ⊗ |Λ|)` with tests of `V` is
complex-linear: precomposing `ψ` with the fibrewise multiplication by `c` multiplies the test of `V`
by `c`. -/
@[simp]
theorem complexDoubleDualEquiv_precompCLM_fiberSMulCLM (c : ℂ)
    (ψ : DualDensityTest I M (ComplexDualModel F) (ComplexDual I V)) :
    complexDoubleDualEquiv
        (precompCLM (contMDiff_fiberSMulCLM (ComplexDualModel F) (ComplexDual I V) c) ψ) =
      c • complexDoubleDualEquiv ψ := by
  rw [← ContinuousLinearEquiv.eq_symm_apply]
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun ℓ ↦ ?_
  rw [precompCLM_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply,
    complexDoubleDualEquiv_symm_apply_apply, smul_apply_of_normedAlgebra, map_smul ℓ,
    ← realPart_apply_complexDoubleDualEquiv_apply ψ x (c • ℓ), _root_.smul_apply]

end DualDensityTest

end TauCeti
