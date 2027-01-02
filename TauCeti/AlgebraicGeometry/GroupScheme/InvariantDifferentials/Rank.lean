/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-!
# Invariant differentials of a smooth group scheme

For a smooth group scheme `G` over `S`, the module of invariant differentials `ω_{G/S}` is finite
locally free on `S`. If `G` is smooth of relative dimension `n`, its rank is `n` at every point. In
relative dimension one, as for an elliptic curve over `S`, it is an invertible sheaf.

## Main definitions

* `TauCeti.GroupScheme.invariantDifferentialsBundle G`: the module `ω_{G/S}` as a finite locally
  free sheaf.

## Main results

* `TauCeti.GroupScheme.isFiniteLocallyFree_invariantDifferentials`: `ω_{G/S}` is finite locally
  free.
* `TauCeti.GroupScheme.isVectorBundleOfRank_invariantDifferentials` and
  `TauCeti.GroupScheme.rank_invariantDifferentialsBundle_apply`: its rank is the relative dimension.
* `TauCeti.GroupScheme.isInvertible_invariantDifferentials`: it is invertible in relative dimension
  one.
-/

public section

open CategoryTheory MonObj AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- The module of invariant differentials of a smooth group scheme is finite locally free. -/
theorem isFiniteLocallyFree_invariantDifferentials [Smooth G.hom] :
    Modules.isFiniteLocallyFree S (invariantDifferentials G) :=
  (Modules.isFiniteLocallyFree S).prop_of_iso (invariantDifferentialsIso G)
    (Modules.isFiniteLocallyFree_pullback η[G].left
      G.hom.isFiniteLocallyFree_relativeDifferentials)

/-- The module of invariant differentials of a group scheme which is smooth of relative dimension
`n` is a vector bundle of rank `n`. -/
theorem isVectorBundleOfRank_invariantDifferentials (n : ℕ) [SmoothOfRelativeDimension n G.hom] :
    Modules.isVectorBundleOfRank S n (invariantDifferentials G) :=
  (Modules.isVectorBundleOfRank S n).prop_of_iso (invariantDifferentialsIso G)
    (Modules.isVectorBundleOfRank_pullback η[G].left
      (G.hom.isVectorBundleOfRank_relativeDifferentials n))

/-- The module of invariant differentials of a group scheme which is smooth of relative dimension
one is invertible. -/
theorem isInvertible_invariantDifferentials [SmoothOfRelativeDimension 1 G.hom] :
    SheafOfModules.isInvertible S (invariantDifferentials G) := by
  rw [← Modules.isVectorBundleOfRank_one]
  exact isVectorBundleOfRank_invariantDifferentials G 1

/-- The module of invariant differentials `ω_{G/S}` of a smooth group scheme, as a finite locally
free sheaf on `S`. -/
def invariantDifferentialsBundle [Smooth G.hom] : FiniteLocallyFreeSheaf S :=
  (FiniteLocallyFreeSheaf.pullback η[G].left).obj G.hom.relativeDifferentialsBundle

/-- The underlying sheaf of `invariantDifferentialsBundle G` is `ω_{G/S}`. -/
@[simp]
lemma invariantDifferentialsBundle_obj [Smooth G.hom] :
    (invariantDifferentialsBundle G).obj = invariantDifferentials G :=
  ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
    (congrArg (Modules.pullback η[G].left).obj G.hom.relativeDifferentialsBundle_obj)).trans
      (invariantDifferentials_def G).symm

/-- The rank of `ω_{G/S}` at a point `s` is the rank of `Ω_{G/S}` at the image of `s` under the unit
section. -/
theorem rank_invariantDifferentialsBundle_eq [Smooth G.hom] (s : S) :
    (invariantDifferentialsBundle G).rank s =
      G.hom.relativeDifferentialsBundle.rank (η[G].left s) :=
  FiniteLocallyFreeSheaf.rank_pullback_apply _ _ s

/-- **The rank of the invariant differentials** of a group scheme which is smooth of relative
dimension `n` is `n` at every point of the base. -/
theorem rank_invariantDifferentialsBundle_apply (n : ℕ) [SmoothOfRelativeDimension n G.hom]
    (s : S) :
    haveI := SmoothOfRelativeDimension.smooth n G.hom
    (invariantDifferentialsBundle G).rank s = n := by
  have := SmoothOfRelativeDimension.smooth n G.hom
  exact (rank_invariantDifferentialsBundle_eq G s).trans
    (G.hom.rank_relativeDifferentialsBundle_apply n _)

end TauCeti.GroupScheme
