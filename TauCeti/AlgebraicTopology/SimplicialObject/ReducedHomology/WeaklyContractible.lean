/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import TauCeti.AlgebraicTopology.SimplicialObject.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic

/-!
# The reduced homology of a weakly contractible simplicial pointed set

The reduced homology of a simplicial pointed set whose underlying simplicial set is weakly
contractible is zero, with coefficients in every ring.

## Main results

* `CategoryTheory.SimplicialObject.isZero_reducedHomology_of_isWeaklyContractible`: the reduced
  homology of a weakly contractible simplicial pointed set is zero.
-/

public section

open CategoryTheory Limits ModuleCat

universe u

namespace CategoryTheory.SimplicialObject

variable (k : Type u) [Ring k] (n : ℕ)

/-- The reduced homology of a weakly contractible simplicial pointed set `X` is zero. -/
theorem isZero_reducedHomology_of_isWeaklyContractible (X : SimplicialObject Pointed.{u})
    [SSet.IsWeaklyContractible (X ⋙ forget Pointed)] : IsZero ((reducedHomology k n).obj X) := by
  -- The map from `X` to its reduced chains sending a simplex to its generator is homotopic to a
  -- constant map, so the linear extensions of the two maps are homotopic. On the differences of a
  -- simplex and the basepoint they are the identity and zero.
  let M : SimplicialObject (ModuleCat.{u} k) := X ⋙ reducedFree k
  let f : X ⋙ forget Pointed ⟶ M ⋙ forget (ModuleCat k) :=
    { app m := ↾fun x ↦ reducedFreeMk (R := k) (X := X.obj m) x
      naturality m m' g := by
        ext x
        exact (reducedFree_map_mk (X.map g) x).symm }
  obtain ⟨z, ⟨H⟩⟩ := SSet.IsWeaklyContractible.exists_homotopy_const f
  let H' := ((H.toSimplicialObjectHomotopy.whiskerRight (free k)).postcomp
    (Functor.whiskerLeft M (adj k).counit)).precomp (Functor.whiskerLeft X (reducedFreeToFree k))
  have hcounit {m : SimplexCategoryᵒᵖ}
      (φ : (forget Pointed).obj (X.obj m) ⟶ (forget (ModuleCat k)).obj (M.obj m)) (x : X.obj m) :
      ((reducedFreeToFree k).app (X.obj m) ≫ (free k).map φ ≫ (adj k).counit.app (M.obj m)).hom
        (reducedFreeMk x) = (φ x - φ (X.obj m).point : M.obj m) := by
    rw [free_map_comp_adj_counit_app, reducedFreeToFree_app_comp_freeDesc_mk]
  have h := ((H'.congrLeft (f' := 0) ?_).congrRight (g' := 𝟙 M) ?_).map_homology_eq n
  · rw [Functor.map_zero, Functor.map_zero, Functor.map_id, Functor.map_id] at h
    exact (IsZero.iff_id_eq_zero _).2 h.symm
  · refine NatTrans.ext (funext fun m ↦ ?_)
    refine reducedFree_hom_ext fun x ↦ (hcounit _ x).trans ?_
    exact sub_self _
  · refine NatTrans.ext (funext fun m ↦ ?_)
    refine reducedFree_hom_ext fun x ↦ (hcounit _ x).trans ?_
    exact (congrArg _ (reducedFreeMk_point (R := k))).trans (sub_zero _)

end CategoryTheory.SimplicialObject
