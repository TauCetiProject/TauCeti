/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Direct images of line bundles along finite locally free morphisms

The direct image of a line bundle along a finite locally free morphism `f` has rank
`f.finrank`. In particular, the rank is independent of the line bundle, so determinants
of these direct images can be taken at a common rank.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- The ranks of the direct images of an invertible sheaf and the trivial line bundle along a
finite locally free morphism agree. -/
theorem rank_pushforward_eq_rank_pushforward_trivial (L : InvertibleSheaf X) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).rank =
      ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank := by
  ext y
  -- Compare ranks after base change to the residue fibre, where both lines are trivial.
  let g := Y.fromSpecResidueField y
  let f' := f.fiberToSpecResidueField y
  let g' := f.fiberι y
  let H : IsPullback g' f' f g := IsPullback.of_hasPullback f g
  have := f.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField y
  let L' := (pullback g').obj L
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp
    (LineBundleClass.eq_one_of_discreteTopology (LineBundleClass.mk L'))
  let e' : L' ≅ (pullback g').obj (trivial X) := ObjectProperty.isoMk _
    (e ≪≫ (trivialObjIsoUnit _).symm) ≪≫ (pullbackTrivialIso g').symm
  let h := FiniteLocallyFreeSheaf.pullbackPushforwardIso f H ((toFiniteLocallyFree X).obj L) ≪≫
    (FiniteLocallyFreeSheaf.pushforward f').mapIso (pullbackToFiniteLocallyFreeIso g' L) ≪≫
    (toFiniteLocallyFree _ ⋙ FiniteLocallyFreeSheaf.pushforward f').mapIso e' ≪≫
    ((FiniteLocallyFreeSheaf.pushforward f').mapIso
      (pullbackToFiniteLocallyFreeIso g' (trivial X))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackPushforwardIso f H
      ((toFiniteLocallyFree X).obj (trivial X))).symm
  have heq := FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso h)
  let z : Spec (.of (Y.residueField y)) := IsLocalRing.closedPoint _
  have hp := congrArg (fun r : LocallyConstant _ ℕ ↦ r z) heq
  have hr (E : FiniteLocallyFreeSheaf Y) :
      ((FiniteLocallyFreeSheaf.pullback g).obj E).rank z = E.rank y :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply g E z).trans
      (congrArg E.rank (Y.fromSpecResidueField_apply y z))
  exact (hr _).symm.trans (hp.trans (hr _))

/-- The direct image of a line bundle has rank the degree of the finite locally free morphism. -/
@[simp] theorem rank_pushforward_apply (L : InvertibleSheaf X) (y : Y) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj
      ((toFiniteLocallyFree X).obj L)).rank y = f.finrank y := by
  rw [rank_pushforward_eq_rank_pushforward_trivial f L]
  let e := (toFiniteLocallyFree X).mapIso (trivialIsoTensorUnit X) ≪≫
    (Functor.Monoidal.εIso (toFiniteLocallyFree X)).symm
  have h := FiniteLocallyFreeSheaf.rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    ((FiniteLocallyFreeSheaf.pushforward f).mapIso e))
  exact (congrArg (fun r : LocallyConstant Y ℕ ↦ r y) h).trans
    (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
