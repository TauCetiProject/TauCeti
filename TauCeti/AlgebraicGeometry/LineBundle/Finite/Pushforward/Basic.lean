/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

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

/-- The direct image of a line bundle has rank the degree of the finite locally free morphism. -/
@[simp] theorem rank_pushforward_apply (L : InvertibleSheaf X) (y : Y) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj
      ((toFiniteLocallyFree X).obj L)).rank y = f.finrank y := by
  rw [FiniteLocallyFreeSheaf.rank_pushforward_apply f y fun x _ ↦
    rank_toFiniteLocallyFree_apply L x, one_mul]

/-- The ranks of the direct images of an invertible sheaf and the trivial line bundle along a
finite locally free morphism agree. -/
theorem rank_pushforward_eq_rank_pushforward_trivial (L : InvertibleSheaf X) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).rank =
      ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank :=
  LocallyConstant.ext fun y ↦
    (rank_pushforward_apply f L y).trans (rank_pushforward_apply f (trivial X) y).symm

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
