/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.DisjointSum
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum.Basic

/-!
# Cut duality between endpoint gluing and disjoint ordinal sum

The cuts of two ordinals glued at an endpoint split into two disjoint blocks.
The cut map of a glued top-preserving map and bottom-preserving map is the
ordinal sum of their left and right adjoints, respectively. This identifies
endpoint gluing and disjoint ordinal sum through the cut and top/bottom
dualities, as an equality of functors including their action on morphisms.

Both factors may be the one-vertex ordinal. Its gluing vertex remains a single
vertex, whereas the chain of cuts has two vertices, one in each disjoint block.
These operations describe the two mixed compositions in the finite-ordinal
models of the walking adjunction.

The proof uses the characteristic Galois condition of the cut map and Robin
Carlier's ordinal sum in Mathlib, through its block evaluation formulas.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

namespace TauCeti.SimplexCategory.EndpointGluing

open CategoryTheory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.SimplexCategory _root_.AugmentedSimplexCategory

private theorem cut_map_left {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : Fin (X'.obj.len + 1)) :
    cutOrderHom (map f g).toOrderHom
        ⟨j.val, by dsimp only [len_mk]; omega⟩ =
      ⟨(f.hom.toOrderHom.leftAdjoint (TopPreserving.hom_toOrderHom_last f) j).val,
        by have := (f.hom.toOrderHom.leftAdjoint
          (TopPreserving.hom_toOrderHom_last f) j).isLt; dsimp only [len_mk]; omega⟩ := by
  symm
  apply (eq_cutOrderHom_apply_iff _ _ _).2
  intro i
  have hi_bound := i.isLt
  simp only [len_mk] at hi_bound
  by_cases hi : i.val ≤ X.obj.len
  · simp only [Fin.lt_def, Fin.val_castSucc]
    rw [map_toOrderHom_val_of_le f g i hi]
    have h := f.hom.toOrderHom.leftAdjoint_le_iff
      (TopPreserving.hom_toOrderHom_last f) (y := j) (x := ⟨i.val, by omega⟩)
    simp only [Fin.le_def] at h
    omega
  · simp only [Fin.lt_def, Fin.val_castSucc]
    rw [map_toOrderHom_val_of_ge f g i (by omega)]
    have hl := (f.hom.toOrderHom.leftAdjoint
      (TopPreserving.hom_toOrderHom_last f) j).isLt
    have hj := j.isLt
    omega

private theorem cut_map_right {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : Fin (Y'.obj.len + 1)) :
    cutOrderHom (map f g).toOrderHom
        ⟨X'.obj.len + 1 + j.val, by dsimp only [len_mk]; have := j.isLt; omega⟩ =
      ⟨X.obj.len + 1 +
        (g.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero g) j).val,
        by have := (g.hom.toOrderHom.rightAdjoint
          (BotPreserving.hom_toOrderHom_zero g) j).isLt; dsimp only [len_mk]; omega⟩ := by
  symm
  apply (eq_cutOrderHom_apply_iff _ _ _).2
  intro i
  have hi_bound := i.isLt
  simp only [len_mk] at hi_bound
  by_cases hi : i.val ≤ X.obj.len
  · simp only [Fin.lt_def, Fin.val_castSucc]
    rw [map_toOrderHom_val_of_le f g i hi]
    have hf := (f.hom.toOrderHom ⟨i.val, by omega⟩).isLt
    omega
  · simp only [Fin.lt_def, Fin.val_castSucc]
    rw [map_toOrderHom_val_of_ge f g i (by omega)]
    have h := g.hom.toOrderHom.le_rightAdjoint_iff
      (BotPreserving.hom_toOrderHom_zero g) (y := ⟨i.val - X.obj.len, by omega⟩)
      (x := j)
    simp only [Fin.le_def] at h
    omega

/-- The cut map of endpoint gluing is the disjoint sum of the left adjoint of
its top-preserving map and the right adjoint of its bottom-preserving map. -/
@[simp]
theorem cutOrderHom_map {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    cutOrderHom (map f g).toOrderHom =
      (botTopOrdinalSum.map
        (X := (⟨X'.obj⟩, ⟨Y'.obj⟩)) (Y := (⟨X.obj⟩, ⟨Y.obj⟩))
        (topPreservingOpToBotPreserving.map f.op,
        (botPreservingToTopPreservingOp.map g).unop)).hom.toOrderHom := by
  ext j : 2
  obtain ⟨j, rfl⟩ :=
    (Fin.rightInverse_cast (Nat.succ_add X'.obj.len (Y'.obj.len + 1))).surjective j
  induction j using Fin.addCases with
  | left j =>
    -- Compute the product projections and endpoint-category wrappers for block evaluation.
    erw [botTopOrdinalSum_map_hom, tensorHomOf_apply_castAdd]
    -- Fin.cast and the block injections have the constructor indices of cut_map_left.
    erw [cut_map_left f g j]
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_castAdd]
    -- The adjoint-map formula uses the original wide-subcategory endpoints.
    erw [topPreservingOpToBotPreserving_map_toOrderHom]
    rfl
  | right j =>
    -- Compute the product projections and endpoint-category wrappers for block evaluation.
    erw [botTopOrdinalSum_map_hom, tensorHomOf_apply_natAdd]
    -- Fin.cast and the block injections have the constructor indices of cut_map_right.
    erw [cut_map_right f g j]
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_natAdd]
    -- The adjoint-map formula uses the original wide-subcategory endpoints.
    erw [botPreservingToTopPreservingOp_map_toOrderHom]

/-- Taking cuts of endpoint gluing agrees with the disjoint ordinal sum of
finite-order adjoints. This is equality of the full functors, including at the
one-vertex ordinals. -/
theorem op_comp_inclusion_op_comp_cut :
    functor.op ⋙ inclusion.op ⋙ cut =
      (prodOpEquiv TopPreserving BotPreserving).functor ⋙
        topPreservingOpToBotPreserving.prod botPreservingToTopPreservingOp.leftOp ⋙
          botTopOrdinalSum := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro X Y h
  apply heq_of_eq
  apply EndpointPreserving.hom_ext'
  simp only [Functor.comp_map, Functor.op_map, cut_map_hom_toOrderHom,
    Quiver.Hom.unop_op, toOrderHom_inclusion_map]
  exact cutOrderHom_map h.unop.1 h.unop.2

/-- Undoing cuts recovers endpoint gluing from the disjoint ordinal sum of
adjoints. The equality includes the maps, rather than just the ordinal sizes. -/
theorem op_comp_inclusion_op :
    functor.op ⋙ inclusion.op =
      (prodOpEquiv TopPreserving BotPreserving).functor ⋙
        topPreservingOpToBotPreserving.prod botPreservingToTopPreservingOp.leftOp ⋙
          botTopOrdinalSum ⋙ uncut := by
  have h := congrArg (fun F ↦ F ⋙ uncut) op_comp_inclusion_op_comp_cut
  simpa only [Functor.assoc, cut_comp_uncut, Functor.comp_id] using h

end TauCeti.SimplexCategory.EndpointGluing
