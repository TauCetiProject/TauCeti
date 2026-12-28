/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
public import TauCeti.CategoryTheory.Subfunctor.DirectedUnion

/-!
# Ind-projectivity of the Laurent-series lattice functor

The functor of lattices for `GL_n` over a commutative ring is the filtered colimit of the
projective charts indexed by the pole bound. The colimit is taken on functors of points, so
the presentation applies to all coefficient algebras.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  Theorem 1.1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The increasing family of subfunctors of lattices with bounded pole order.
An abbreviation so the objects of its diagram are definitionally the bounded lattice functors. -/
noncomputable abbrev boundedLatticeSubfunctors : ℕ →o Subfunctor (latticeFunctor R n) :=
  ⟨boundedLatticeSubfunctor R n, boundedLatticeSubfunctor_monotone R n⟩

/-- At index `N`, the family consists of lattices of pole order at most `N`. -/
@[simp]
theorem boundedLatticeSubfunctors_apply (N : ℕ) :
    boundedLatticeSubfunctors R n N = boundedLatticeSubfunctor R n N :=
  (rfl)

/-- The diagram of chart points is isomorphic to the diagram of bounded lattice subfunctors,
read on the double opposite coefficient category used by the functor of points. -/
noncomputable def latticeChartPointsIso :
    latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R ≅
      (boundedLatticeSubfunctors R n).subfunctorDiagram ⋙
        (Functor.whiskeringLeft _ _ _).obj (unopUnop (CommAlgCat.{u} R)) :=
  NatIso.ofComponents
    (fun N ↦ (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} R))
      (boundedLatticeSubfunctorIso R n N)).symm) fun {N M} f ↦ by
    have h := homOfLe_comp_boundedLatticeSubfunctorIso_hom (R := R) (n := n) (leOfHom f)
    rw [← homOfLE_leOfHom f]
    -- Whiskering back identifies the double opposite of each test algebra with itself.
    exact congrArg (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R)))
      (CommSq.mk h).vert_inv.w

/-- The forward diagram comparison extracts the bounded lattice of a chart point. -/
@[simp]
theorem latticeChartPointsIso_hom_app_app (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : ((latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R).obj N).obj A) :
    dsimp% ((latticeChartPointsIso R n).hom.app N).app A x =
      (boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x :=
  (rfl)

/-- The inverse diagram comparison sends a bounded lattice to its chart point. -/
@[simp]
theorem latticeChartPointsIso_inv_app_app (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (Λ : (boundedLatticeSubfunctor R n N).toFunctor.obj A.unop.unop) :
    dsimp% ((latticeChartPointsIso R n).inv.app N).app A Λ =
      (boundedLatticeSubfunctorIso R n N).hom.app A.unop.unop Λ :=
  (rfl)

/-- The cocone of the lattice charts, sending a chart point to its underlying lattice.
An abbreviation so its vertex is definitionally the lattice functor. -/
noncomputable abbrev latticeChartCocone :
    Cocone (latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R) :=
  (Cocone.precompose (latticeChartPointsIso R n).hom).obj
    (((Functor.whiskeringLeft _ _ _).obj (unopUnop (CommAlgCat.{u} R))).mapCocone
      (boundedLatticeSubfunctors R n).subfunctorDiagramCocone)

/-- A leg of the chart cocone forgets the pole bound on the lattice associated to a chart point. -/
theorem latticeChartCocone_ι_app_app (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : ((latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R).obj N).obj A) :
    ((latticeChartCocone R n).ι.app N).app A x =
      ((boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x).val :=
  (rfl)

/-- The Laurent-series lattice functor is the colimit of its diagram of bounded lattice charts. -/
noncomputable def isColimitLatticeChartCocone : IsColimit (latticeChartCocone R n) :=
  (IsColimit.precomposeHomEquiv (latticeChartPointsIso R n) _).symm <|
    isColimitOfPreserves ((Functor.whiskeringLeft _ _ _).obj (unopUnop (CommAlgCat.{u} R))) <|
      (boundedLatticeSubfunctors R n).isColimitSubfunctorDiagramCocone
        (iSup_boundedLatticeSubfunctor R n)

/-- The Laurent-series lattice functor is an ind-projective ind-scheme over the base ring.
Its bounded subfunctors exhaust it and are represented by the projective lattice charts
with closed immersion transitions. -/
theorem isIndProjectiveIndScheme_latticeFunctor :
    (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n).IsIndProjectiveIndScheme :=
  .of_isColimit (isColimitLatticeChartCocone R n)
    (fun N ↦ QuasiCompact.compactSpace_of_compactSpace
      (((latticeChartDiagram R n).obj N).left ↘ Spec (.of R)))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

end TauCeti.AffineGrassmannian
