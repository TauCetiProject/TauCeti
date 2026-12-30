/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pushforward.Determinant
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Degree
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-!
# Degree of the determinant of a finite direct image

For a finite locally free map of constant rank to a proper integral curve, the degree of the
direct-image determinant is the Euler characteristic on the source minus the rank times the
Euler characteristic of the target's structure sheaf. See
`InvertibleSheaf.eulerDegree_pushforwardDetFunctor_obj`.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

/-- The determinant of the direct image of a line bundle under a finite locally free map of
constant rank `n` to a proper integral curve has degree `χ(X, L) - n * χ(Y, 𝒪_Y)`. -/
theorem eulerDegree_pushforwardDetFunctor_obj (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {n : ℕ} (hn : ∀ y, f.finrank y = n)
    (L : InvertibleSheaf X) :
    ((pushforwardDetFunctor f).obj L).eulerDegree k =
      eulerCharBelow k X L.obj 2 - n * eulerCharBelow k Y (trivial Y).obj 2 := by
  let E : FiniteLocallyFreeSheaf.FixedRank Y n :=
    ⟨(FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L),
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
        (fun y ↦ (rank_pushforward_apply f L y).trans (hn y))⟩
  rw [pushforwardDetFunctor_obj, eulerDegree_congr k
    ((SheafOfModules.isInvertible Y).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant E)),
    ← FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj k E,
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def]
  have hE : E.obj.obj = (Scheme.Modules.pushforward f).obj L.obj :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj f ((toFiniteLocallyFree X).obj L)
  rw [hE, f.eulerCharBelow_pushforward_of_isAffineHom k L.obj 2]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
