/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import TauCeti.Algebra.Category.ModuleCat.Adjunctions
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
  have key (g : X ⋙ forget Pointed ⟶ M ⋙ forget (ModuleCat k)) {m : SimplexCategoryᵒᵖ}
      (x : X.obj m) :
      ((Functor.whiskerLeft X (reducedFreeToFree k) ≫
        ((whiskering _ _).obj (free k)).map g ≫ Functor.whiskerLeft M (adj k).counit).app m).hom
          (reducedFreeMk x) = (g.app m x - g.app m (X.obj m).point : M.obj m) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerLeft_app]
    -- By definition, the components of `((whiskering _ _).obj (free k)).map g` are the maps
    -- `(free k).map (g.app m)`.
    exact (congrArg (fun q ↦ ((reducedFreeToFree k).app (X.obj m) ≫ q).hom (reducedFreeMk x))
      (free_map_comp_adj_counit_app (g.app m))).trans
        (reducedFreeToFree_app_comp_freeDesc_mk (g.app m) x)
  have hconst {m : SimplexCategoryᵒᵖ} (x y : X.obj m) :
      (SSet.const z : X ⋙ forget Pointed ⟶ M ⋙ forget (ModuleCat k)).app m x =
        (SSet.const z : X ⋙ forget Pointed ⟶ M ⋙ forget (ModuleCat k)).app m y := rfl
  have hf {m : SimplexCategoryᵒᵖ} (x : X.obj m) : f.app m x = reducedFreeMk x := rfl
  have h := ((H'.congrLeft (f' := 0) ?_).congrRight (g' := 𝟙 M) ?_).map_homology_eq n
  · rw [Functor.map_zero, Functor.map_zero, Functor.map_id, Functor.map_id] at h
    exact (IsZero.iff_id_eq_zero _).2 h.symm
  · refine NatTrans.ext (funext fun m ↦ reducedFree_hom_ext fun x ↦ (key _ x).trans ?_)
    rw [hconst x (X.obj m).point, sub_self, NatTrans.app_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  · refine NatTrans.ext (funext fun m ↦ reducedFree_hom_ext fun x ↦ (key _ x).trans ?_)
    rw [hf, hf, reducedFreeMk_point, sub_zero, NatTrans.id_app]
    exact (ModuleCat.id_apply _ _).symm

end CategoryTheory.SimplicialObject
