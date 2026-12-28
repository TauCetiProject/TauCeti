/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass

/-!
# The degree of a line bundle pulled back along a finite holomorphic map

For a finite holomorphic map `f : X → Y` of compact Riemann surfaces, with `Y` connected, and a
complex line bundle `L` on `Y`, the first Chern numbers satisfy

`c₁(f*L)[X] = deg f · c₁(L)[Y]`

(`TauCeti.RiemannSurface.FiniteHolomorphicMap.evalFundamentalClass_complexEulerClass_pullback`),
where `deg f` is the number `TauCeti.RiemannSurface.degree f` of preimages of any point counted with
multiplicity. The Euler class is natural (`TauCeti.complexEulerClass_pullback`), and `f` multiplies
the fundamental class by `deg f`
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_complexHomologicalOrientation`).

## Main results

* `TauCeti.RiemannSurface.FiniteHolomorphicMap.evalFundamentalClass_complexEulerClass_pullback`:
  the degree formula for pulled-back line bundles.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981, §4
  (the degree of a finite holomorphic map).
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space X] [T2Space Y]
  [CompactSpace X] [CompactSpace Y] [PreconnectedSpace Y]
  (L : Y → Type) [TopologicalSpace (TotalSpace ℂ L)] [∀ y, AddCommGroup (L y)]
  [∀ y, Module ℝ (L y)] [∀ y, Module ℂ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

/-- **The degree of a pulled-back line bundle.** For a finite holomorphic map `f : X → Y` of compact
Riemann surfaces, with `Y` connected, and a complex line bundle `L` on `Y`,
`c₁(f*L)[X] = deg f · c₁(L)[Y]`. The pullback is taken along a continuous map `g` with underlying
function `f`, so that the formula applies to other bundlings of `f`. -/
theorem evalFundamentalClass_complexEulerClass_pullback (f : FiniteHolomorphicMap X Y)
    {g : C(X, Y)} (hg : ⇑g = f) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
      (complexEulerClass ℂ ((g : X → Y) *ᵖ L) (r := 0) (finrank_self ℂ))).down =
    degree f * ((complexHomologicalOrientation Y).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id Y)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down := by
  obtain rfl : g = ⟨f, f.holomorphic.continuous⟩ := ContinuousMap.ext (congrFun hg)
  rw [complexEulerClass_pullback]
  refine (congrArg ULift.down
    (HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul _
      Complex.finrank_real_complex _ (complexHomologicalOrientation Y)
      Complex.finrank_real_complex _ _)).trans ?_
  rw [degree_complexHomologicalOrientation]
  simp

end TauCeti.RiemannSurface.FiniteHolomorphicMap
