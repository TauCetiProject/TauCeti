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

/-- The increasing family of bounded lattice subfunctors on the double opposite coefficient
category used by the functor of points. -/
@[expose] noncomputable def boundedLatticeSubfunctors :
    ℕ →o Subfunctor (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) where
  toFun N :=
    { obj A := (boundedLatticeSubfunctor R n N).obj A.unop.unop
      map f := (boundedLatticeSubfunctor R n N).map f.unop.unop }
  monotone' _ _ h A := boundedLatticeSubfunctor_monotone R n h A.unop.unop

/-- The diagram of chart points is isomorphic to the diagram of bounded lattice subfunctors. -/
@[expose] noncomputable def latticeChartPointsIso :
    latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R ≅
      (boundedLatticeSubfunctors R n).subfunctorDiagram :=
  NatIso.ofComponents
    (fun N ↦ (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} R))
      (boundedLatticeSubfunctorIso R n N)).symm) fun {N M} f ↦ by
    have h := homOfLe_comp_boundedLatticeSubfunctorIso_hom (R := R) (n := n) (leOfHom f)
    rw [Subsingleton.elim (homOfLE (leOfHom f)) f] at h
    have h' := (Iso.comp_inv_eq (boundedLatticeSubfunctorIso R n M)).2 h.symm
    rw [Category.assoc] at h'
    -- Whiskering back identifies the double opposite of each test algebra with itself.
    exact congrArg (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))) <|
      (Iso.eq_inv_comp (boundedLatticeSubfunctorIso R n N)).2 h'

/-- The cocone of the lattice charts, sending a chart point to its underlying lattice.
An abbreviation so its vertex is definitionally the lattice functor. -/
noncomputable abbrev latticeChartCocone :
    Cocone (latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R) :=
  (Cocone.precompose (latticeChartPointsIso R n).hom).obj
    (boundedLatticeSubfunctors R n).subfunctorDiagramCocone

/-- A leg of the chart cocone forgets the pole bound on the lattice associated to a chart point. -/
theorem latticeChartCocone_ι_app_app (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : ((latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R).obj N).obj A) :
    ((latticeChartCocone R n).ι.app N).app A x =
      ((boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x).val :=
  (rfl)

/-- The Laurent-series lattice functor is the colimit of its diagram of bounded lattice charts. -/
noncomputable def isColimitLatticeChartCocone : IsColimit (latticeChartCocone R n) :=
  (IsColimit.precomposeHomEquiv (latticeChartPointsIso R n) _).symm <|
    (boundedLatticeSubfunctors R n).isColimitSubfunctorDiagramCocone <| by
      ext A Λ
      simp only [Subfunctor.iSup_obj, Subfunctor.top_obj]
      have h := congrArg (fun S : Subfunctor (latticeFunctor R n) ↦ S.obj A.unop.unop)
        (iSup_boundedLatticeSubfunctor R n)
      rw [Subfunctor.iSup_obj, Subfunctor.top_obj] at h
      exact Set.ext_iff.mp h Λ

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
