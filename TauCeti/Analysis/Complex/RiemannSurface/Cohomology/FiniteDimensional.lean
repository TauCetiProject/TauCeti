/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.CechDolbeault
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Holomorphic
import TauCeti.Topology.Sheaves.Cech.Cocycle.Class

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
* The elliptic theory of the Cauchy–Riemann operator: on a closed surface the cokernel of `∂bar` on
  smooth sections is finite-dimensional (`TauCeti.finiteDimensional_quotient_range_dbarSmoothL`).

For an open cover `U`, the Čech cohomology `H¹(U, 𝒪(V))` of the cover embeds in `H¹(X, 𝒪(V))`, so it
is finite-dimensional too.

Forster's own proof, for line bundles, restricts square-integrable holomorphic cochains to smaller
discs; its analytic core is
`TauCeti.RiemannSurface.ChartBergman.exists_finset_forall_cocycle_eq_add_smul_sub`.

## Main results

* `TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`:
  `H¹(X, 𝒪(V))` is finite-dimensional for every holomorphic vector bundle `V` of finite rank on a
  compact Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.finite_homology_one_cechComplex_holomorphicSectionSheaf`: `H¹(U, 𝒪(V))` is
  finite-dimensional for every open cover `U`.
* `TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`:
  `H¹(X, 𝒪)` is finite-dimensional on every compact Hausdorff Riemann surface.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §§12–15 (Theorems 14.9 and 15.14) and §29.
-/

public noncomputable section

open Bundle CategoryTheory TopologicalSpace TauCeti.Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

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

/-- **Finiteness of `H¹(U, 𝒪(V))` for every open cover `U`.** On a compact Hausdorff Riemann
surface, the first Čech cohomology of any open cover with coefficients in the sheaf of holomorphic
sections of a holomorphic vector bundle of finite rank is a finite-dimensional complex vector space:
it embeds in `H¹(X, 𝒪(V))`. -/
theorem finite_homology_one_cechComplex_holomorphicSectionSheaf [CompactSpace X] [T2Space X]
    {ι : Type} {U : ι → Opens (TopCat.of X)} (hU : IsOpenCover U) :
    Module.Finite ℂ (((cechComplexFunctor U).obj
      (holomorphicSectionSheaf 𝓘(ℂ) F V).obj).homology 1) := by
  refine Module.Finite.of_injective ((toCechCohomology (ModuleCat.{0} ℂ) 1 U hU).app
    (holomorphicSectionSheaf 𝓘(ℂ) F V).obj).hom ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  obtain ⟨c, rfl⟩ := CechOne.toHomology_surjective _ U x
  exact (CechOne.toHomology_eq_zero_iff _ U c).2
    ((CechOne.toCechCohomology_toHomology_eq_zero_iff _ hU c).1 hx)

/-- **Finiteness of `H¹(X, 𝒪)`** (Forster 14.9). On a compact Hausdorff Riemann surface the first
Čech cohomology of the holomorphic structure sheaf is a finite-dimensional complex vector space:
it is the cohomology of the trivial line bundle. -/
instance finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules [CompactSpace X]
    [T2Space X] :
    FiniteDimensional ℂ ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  (holomorphicSectionCechCohomology.trivialIso 𝓘(ℂ) X 1).toLinearEquiv.finiteDimensional

end TauCeti.RiemannSurface
