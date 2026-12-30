/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic

import TauCeti.CategoryTheory.Subfunctor.DirectedUnion

/-!
# The ind-projective presentation of the Laurent-series lattice functor

The projective charts of bounded pole order, with their closed transition maps, present the
functor of Laurent-series lattices for `GL_n` as a filtered colimit. The presentation works over
any commutative base ring and on all commutative test algebras. It uses
`boundedLatticeSubfunctorIso` to identify the chart points and
`CategoryTheory.Functor.IsIndSchemeOf.of_isColimit` for the fpqc sheaf condition.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1, Theorem 1.1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

private noncomputable def boundedLatticeFamily : ℕ →o Subfunctor (latticeFunctor R n) :=
  ⟨boundedLatticeSubfunctor R n, boundedLatticeSubfunctor_monotone R n⟩

private noncomputable abbrev restrictToDoubleOpposite :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (unopUnop (CommAlgCat.{u} R))

private noncomputable def boundedLatticeDiagramIso :
    (boundedLatticeFamily R n).subfunctorDiagram ⋙ restrictToDoubleOpposite R ≅
      latticeChartDiagram R n ⋙ pointsFunctor R :=
  NatIso.ofComponents
    (fun N ↦ Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} R))
      (boundedLatticeSubfunctorIso R n N))
    (fun {N M} f ↦ by
      rw [← homOfLE_leOfHom f]
      exact congrArg (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R)))
        (homOfLe_comp_boundedLatticeSubfunctorIso_hom
          (R := R) (n := n) (N := N) (M := M) (leOfHom f)))

/-- The inclusions of the bounded lattice charts into the lattice functor. Each component
sends a chart point to its lattice, forgetting the bound. -/
noncomputable def latticeChartInclusion :
    latticeChartDiagram R n ⋙ pointsFunctor R ⟶
      (Functor.const ℕ).obj (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) :=
  ((Cocone.precompose (boundedLatticeDiagramIso R n).inv).obj
    ((restrictToDoubleOpposite R).mapCocone (boundedLatticeFamily R n).subfunctorDiagramCocone)).ι

/-- Evaluating an inclusion recovers the underlying lattice of the inverse chart point. -/
@[simp]
theorem latticeChartInclusion_app_apply (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : ((latticeChartDiagram R n ⋙ pointsFunctor R).obj N).obj A) :
    dsimp% ((latticeChartInclusion R n).app N).app A x =
      ((boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x).val :=
  (rfl)

/-- The bounded charts exhaust the lattice functor. Any lattice comes from a chart containing it,
and each chart maps injectively on the points of every test algebra. -/
noncomputable def latticeChartIsColimit :
    IsColimit (Cocone.mk _ (latticeChartInclusion R n)) :=
  (IsColimit.precomposeInvEquiv (boundedLatticeDiagramIso R n) _).symm
    (isColimitOfPreserves (restrictToDoubleOpposite R)
      ((boundedLatticeFamily R n).isColimitSubfunctorDiagramCocone
        (iSup_boundedLatticeSubfunctor R n)))

/-- The Laurent-series lattice functor of `GL_n` is an ind-projective ind-scheme. Its projective
terms are the charts of bounded pole order, and its transitions are closed immersions. -/
theorem isIndProjectiveIndScheme_latticeFunctor :
    (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n).IsIndProjectiveIndScheme := by
  have hP (N : ℕ) : ((latticeChartDiagram R n).obj N).left.IsProjectiveOver R :=
    Module.Grassmannian.isProjectiveOver_overMk_schemeStableLocusCoproduct _ _
  exact Functor.IsIndSchemeOf.of_isColimit (latticeChartIsColimit R n)
    (fun N ↦ QuasiCompact.compactSpace_of_compactSpace
      (((latticeChartDiagram R n).obj N).left ↘ Spec (.of R)))
    hP inferInstance

end TauCeti.AffineGrassmannian
