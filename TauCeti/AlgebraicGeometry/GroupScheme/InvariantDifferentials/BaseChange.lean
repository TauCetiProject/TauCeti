/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Base change of invariant differentials

Let `G` be a monoid scheme over `S` and `G'` a monoid scheme over `S'`. Given a cartesian square
with top morphism `p : G'.left ⟶ G.left` and bottom morphism `g : S' ⟶ S` over which the unit
section of `G'` is the base change of the unit section of `G`, the pullback of the invariant
differentials of `G` along `g` is the module of invariant differentials of `G'`.

## Main declarations

* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso`: the base-change isomorphism of
  invariant differentials, with its hom formula
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom`.
* `TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso` and
  `TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso`: the base-change isomorphisms of
  invariant-differential bundles and of their determinants.
* `TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange`: base change preserves the
  rank at corresponding points.

## References

* The Stacks Project, Tag 01V0, base change of relative differentials.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}}

/-- Base change of invariant differentials along a cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).obj (invariantDifferentials G) ≅ invariantDifferentials G' :=
  (Scheme.Modules.pullback g).mapIso (invariantDifferentialsIso G).symm ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).app
        G.hom.relativeDifferentials ≪≫
    (Scheme.Modules.pullback η[G'].left).mapIso H.relativeDifferentialsBaseChangeIso ≪≫
    invariantDifferentialsIso G'

/-- On underlying modules, the base-change isomorphism of invariant differentials is the
comparison of composite pullbacks around the square followed by the base change of relative
differentials. -/
theorem invariantDifferentialsBaseChangeIso_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom =
      (Scheme.Modules.pullback g).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).hom.app
            G.hom.relativeDifferentials ≫
          (Scheme.Modules.pullback η[G'].left).map H.relativeDifferentialsBaseChangeIso.hom ≫
            (invariantDifferentialsIso G').hom :=
  (rfl)

/-- The base change of the invariant-differential bundle of a smooth monoid scheme along a
cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBundleBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G'] [Smooth G'.hom]
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
        (invariantDifferentialsBundle G) ≅
      invariantDifferentialsBundle G' := by
  let eModule :
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
          (invariantDifferentialsBundle G)).obj ≅
        (invariantDifferentialsBundle G').obj :=
    eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
        (invariantDifferentialsBundle G)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≪≫
      invariantDifferentialsBaseChangeIso g G G' p H hunit ≪≫
      eqToIso (invariantDifferentialsBundle_obj G').symm
  exact ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree S') eModule

/-- On underlying modules, the base-change isomorphism of invariant-differential bundles is the
base-change isomorphism of invariant differentials. -/
theorem invariantDifferentialsBundleBaseChangeIso_hom_obj
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G'] [Smooth G'.hom]
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit).hom.hom =
      eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
          (invariantDifferentialsBundle G)) ≫
        eqToHom (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≫
        (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom ≫
        eqToHom (invariantDifferentialsBundle_obj G').symm :=
  (rfl)

/-- Base change of invariant-differential bundles preserves rank at corresponding points. -/
theorem rank_invariantDifferentialsBundle_baseChange
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G'] [Smooth G'.hom]
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) (s : S') :
    (invariantDifferentialsBundle G').rank s =
      (invariantDifferentialsBundle G).rank (g s) := by
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply g
    (invariantDifferentialsBundle G) s]
  exact (congrArg (fun r => r s)
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)))).symm

/-- The base change of the determinant of the invariant-differential bundle along a cartesian
square of smooth monoid schemes respecting the unit sections. -/
noncomputable def invariantDifferentialsDetBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G'] [Smooth G'.hom]
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det
          (invariantDifferentialsBundle G)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det (invariantDifferentialsBundle G') :=
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
    (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)

/-- `invariantDifferentialsDetBaseChangeIso` is the determinant pullback comparison applied to
the base-change comparison of invariant-differential bundles. -/
theorem invariantDifferentialsDetBaseChangeIso_def
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G'] [Smooth G'.hom]
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    invariantDifferentialsDetBaseChangeIso g G G' p H hunit =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit) :=
  (rfl)

end

end TauCeti.GroupScheme
