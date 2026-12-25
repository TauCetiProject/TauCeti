/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Equivalences in the fibers of a map of simplicial sets

Let `p : X ⟶ S` be a map of simplicial sets and `t` a vertex of `S`. An edge of the fiber
`SSet.fiber p t` is an equivalence of the fiber as soon as its image in `X` has an inverse whose two
triangles lie over the degenerate `2`-simplex on `t`
(`SSet.Edge.isEquivalence_of_invStruct_map_fiber_ι`). The map `p` is arbitrary: this is the
criterion `SSet.Edge.isEquivalence_of_invStruct_map_ι` for subcomplexes, with membership in the
fiber expressed by the images in `S`.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An edge of the fiber of `p` over `t` has an inverse in the fiber as soon as its image in `X` has
an inverse whose two triangles lie over the degenerate `2`-simplex on `t`. -/
lemma isEquivalence_of_invStruct_map_fiber_ι {t : S _⦋0⦌} {y y' : (fiber p t : SSet) _⦋0⦌}
    {g : Edge y y'} (I : (g.map (fiber p t).ι).InvStruct)
    (h : p.app _ I.homInvId.simplex = S.σ 0 (S.σ 0 t))
    (h' : p.app _ I.invHomId.simplex = S.σ 0 (S.σ 0 t)) : g.IsEquivalence := by
  have hσσ (z : X _⦋2⦌) (hz : p.app _ z = S.σ 0 (S.σ 0 t)) : z ∈ (fiber p t).obj _ :=
    mem_fiber_of_app_eq_map _ _ z (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) (by
      rw [hz, op_comp, Functor.map_comp_apply]
      -- `S.σ 0` is `S.map (SimplexCategory.σ 0).op` by definition.
      rfl)
  exact g.isEquivalence_of_invStruct_map_ι I (hσσ _ h) (hσσ _ h')

end SSet.Edge
