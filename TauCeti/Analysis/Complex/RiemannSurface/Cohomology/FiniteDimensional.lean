/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.CechDolbeault
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Cokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# Finite dimensionality of `H¹(X, 𝒪(V))` on a compact Riemann surface

Let `V` be a holomorphic vector bundle of finite rank on a compact Hausdorff Riemann surface `X`.
The first Čech cohomology `H¹(X, 𝒪(V))` of its sheaf of holomorphic sections is a finite-dimensional
complex vector space. For the trivial line bundle this is the finite dimensionality of `H¹(X, 𝒪)`
for the holomorphic structure sheaf (Forster, Theorem 14.9).

The proof combines two inputs.

* The Čech–Dolbeault comparison: Čech one-cocycles of `𝒪(V)` correspond to smooth `V`-valued
  `(0,1)`-forms, coboundaries to `∂bar` of smooth sections, so `H¹(X, 𝒪(V))` is finite-dimensional
  as soon as the cokernel of `∂bar` on smooth sections is
  (`TauCeti.finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL`).
* The elliptic theory of the Cauchy–Riemann operator: on a closed surface the realization
  `W^{1,2}(X, V) → L²(X, Λ^{0,1} ⊗ V)` of `∂bar` is Fredholm, and its cokernel is the cokernel on
  smooth sections (`TauCeti.IsRealCauchyRiemannOperator.cokerSmoothLEquivSobolevL`).

For line bundles Forster proves the finiteness by restricting square-integrable holomorphic cochains
to smaller discs; the result for a finite cover is
`TauCeti.RiemannSurface.ChartBergman.finite_homology_one_cechComplex_holomorphicSectionSheaf`.

## Main results

* `TauCeti.RiemannSurface.finiteDimensional_quotient_range_dbarSmoothL`: the smooth `V`-valued
  `(0,1)`-forms modulo `∂bar` of smooth sections are finite-dimensional.
* `TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`:
  `H¹(X, 𝒪(V))` is finite-dimensional for every holomorphic vector bundle `V` of finite rank on a
  compact Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`:
  `H¹(X, 𝒪)` is finite-dimensional on every compact Hausdorff Riemann surface.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §§12–15 (Theorems 14.9 and 15.14) and §29.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (i).
-/

public noncomputable section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface

section Cokernel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (V : X → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealFiniteDimensionalCokernel : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- **The cokernel of `∂bar` is finite-dimensional.** On a compact Hausdorff Riemann surface, the
smooth `(0,1)`-forms with values in a holomorphic vector bundle `V` of finite rank, modulo `∂bar` of
smooth sections of `V`, form a finite-dimensional real vector space. -/
instance finiteDimensional_quotient_range_dbarSmoothL [CompactSpace X] [T2Space X] :
    FiniteDimensional ℝ (smoothZeroOneSections F V ⧸ (dbarSmoothL F V).range) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := X) (F := F) (V := V)
  have hD := isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F) (V := V)
  have hDs : ContMDiffCovariantDerivativeOn F ∞ (dbarSection ℂ F (V := V)) Set.univ :=
    contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl
  have := hD.finiteDimensional_quotient_range_sobolevL A hDs (p := 2) (by norm_num) (by norm_num)
  rw [dbarSmoothL_def]
  exact (hD.cokerSmoothLEquivSobolevL A hDs (p := 2)
    (by norm_num) (by norm_num)).symm.finiteDimensional

end Cokernel

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

/-- **Finiteness of `H¹(X, 𝒪(V))`.** On a compact Hausdorff Riemann surface, the first Čech
cohomology of the sheaf of holomorphic sections of a holomorphic vector bundle of finite rank is a
finite-dimensional complex vector space. -/
instance finiteDimensional_holomorphicSectionCechCohomology_one [CompactSpace X] [T2Space X] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) := by
  have : IsManifold 𝓘(ℂ) ∞ X := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  have : ContMDiffVectorBundle ∞ F V 𝓘(ℂ) := .of_le (n := ω) (by simp)
  have : ∀ x, IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℂ F V
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  exact finite_cechCohomology_one_of_finite_quotient_range_dbarSmoothL F V

/-- **Finiteness of `H¹(X, 𝒪)`** (Forster 14.9). On a compact Hausdorff Riemann surface the first
Čech cohomology of the holomorphic structure sheaf is a finite-dimensional complex vector space:
it is the cohomology of the trivial line bundle. -/
instance finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules [CompactSpace X]
    [T2Space X] :
    FiniteDimensional ℂ ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  (holomorphicSectionCechCohomology.trivialIso 𝓘(ℂ) X 1).toLinearEquiv.finiteDimensional

end TauCeti.RiemannSurface
