/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful

/-!
# Fullness of the mixed ordinal interpretations

Every bottom-preserving finite-ordinal map is the interpretation of a cell
between mixed paths from `plus` to `minus`. Transpose the ordinal map, lift it
through the positive ordinal interpretation, and transpose the resulting cell
back. Cell reversal and finite-order adjoint duality give the corresponding
result for top-preserving maps and paths from `minus` to `plus`.

These are the surjectivity statements for the two mixed hom-category models.
They apply to arbitrary mixed paths, including the generating arrows, whose
ordinals have a single vertex.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Every bottom-preserving map between mixed ordinals is realized by a cell. -/
instance : botOrdinal.Full where
  map_surjective {p q} β := by
    obtain ⟨p, rfl⟩ := postcomp_f_obj_bijective.surjective p
    let δ := adjoinBotAdjunction.homEquiv (plusOrdinal.obj p) (botOrdinal.obj q)
      (eqToHom (botOrdinal_obj_comp_f p).symm ≫ β) ≫
        eqToHom (plusOrdinal_obj_comp_g q).symm
    let γ := plusOrdinal.preimage δ
    refine ⟨adjunction.homEquiv₂.symm γ, ?_⟩
    apply (cancel_epi (eqToHom (botOrdinal_obj_comp_f p).symm)).1
    apply (adjoinBotAdjunction.homEquiv _ _).injective
    apply (cancel_mono (eqToHom (plusOrdinal_obj_comp_g q).symm)).1
    have h := plusOrdinal_map_homEquiv₂ (adjunction.homEquiv₂.symm γ)
    rw [Equiv.apply_symm_apply, plusOrdinal.map_preimage] at h
    exact h.symm

/-- Every top-preserving map between mixed ordinals is realized by a cell. -/
instance : topOrdinal.Full := by
  have : botPreservingToTopPreservingOp.Full := by
    rw [← topBotIsoCat_inverse]
    infer_instance
  let F := dualHom minus plus ⋙ botOrdinal.op ⋙ botPreservingToTopPreservingOp.leftOp
  -- The top interpretation uses these same cell and finite-order reversals.
  have h : F = topOrdinal := by
    refine Functor.hext (fun _ ↦ rfl) ?_
    intro p q α
    exact HEq.rfl
  -- Specify the two factors: inference does not reduce the exchanged endpoints
  -- of dualHom while matching the bottom ordinal functor's source category.
  have hcomp : (botOrdinal.op ⋙ botPreservingToTopPreservingOp.leftOp).Full :=
    Functor.Full.comp (F := botOrdinal.op) (G := botPreservingToTopPreservingOp.leftOp)
  have : F.Full := @Functor.Full.comp _ _ _ _ _ _ _ _ inferInstance hcomp
  exact h ▸ this

end TauCeti.WalkingAdjunction
