/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.DisjointSum
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum

/-!
# Cut duality between endpoint gluing and disjoint ordinal sum

Taking chains of cuts dualizes endpoint gluing `EndpointGluing.functor` (`Δ_⊤ × Δ_⊥ ⥤ Δ`) to
disjoint ordinal sum `botTopOrdinalSum` (`Δ_⊥ × Δ_⊤ ⥤ Δ_∂`) via the finite-order Galois
adjoint duality `TopBotDuality`. Conversely, `botTopOrdinalSum` followed by `uncut` agrees with
endpoint gluing after applying the adjoint duality on each factor.

## References

* P. Gabriel and M. Zisman, *Calculus of fractions and homotopy theory*, chapter III, §1.1.
* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product in Mathlib, the Gabriel–Zisman cut functor
through `cutIsoCat`, and finite-order Galois adjoints.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.AugmentedSimplexCategory

private theorem endpointGluing_map_val_of_le
    {X X' : TopPreserving} {Y Y' : BotPreserving} (f : X ⟶ X') (g : Y ⟶ Y')
    (i : Fin (X.obj.len + Y.obj.len + 1)) (hi : i.val ≤ X.obj.len) :
    ((EndpointGluing.map f g).toOrderHom i).val =
      (f.hom.toOrderHom ⟨i.val, by omega⟩).val := by
  have h := congrArg (fun k ↦ (k.toOrderHom ⟨i.val, by omega⟩).val)
    (EndpointGluing.gluingInl_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInl_apply] at h
  have hi' : (⟨i.val, by omega⟩ : Fin (X.obj.len + Y.obj.len + 1)) = i := Fin.ext rfl
  simpa only [Fin.val_mk, hi'] using h

private theorem endpointGluing_map_val_of_gt
    {X X' : TopPreserving} {Y Y' : BotPreserving} (f : X ⟶ X') (g : Y ⟶ Y')
    (i : Fin (X.obj.len + Y.obj.len + 1)) (hi : X.obj.len < i.val) :
    ((EndpointGluing.map f g).toOrderHom i).val =
      X'.obj.len + (g.hom.toOrderHom ⟨i.val - X.obj.len, by omega⟩).val := by
  have h := congrArg (fun k ↦ (k.toOrderHom ⟨i.val - X.obj.len, by omega⟩).val)
    (EndpointGluing.gluingInr_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInr_apply] at h
  have hi' : (⟨X.obj.len + (i.val - X.obj.len), by omega⟩ :
      Fin (X.obj.len + Y.obj.len + 1)) = i := Fin.ext (by dsimp; omega)
  simpa only [Fin.val_mk, hi'] using h

private theorem cut_map_inclusion_endpointGluing_castAdd
    {X X' : TopPreserving} {Y Y' : BotPreserving} (f : X ⟶ X') (g : Y ⟶ Y')
    (j₁ : Fin (X'.obj.len + 1)) :
    cutOrderHom (EndpointGluing.map f g).toOrderHom
        ((j₁.castAdd (Y'.obj.len + 1)).cast (Nat.succ_add X'.obj.len (Y'.obj.len + 1))) =
      (((f.hom.toOrderHom.leftAdjoint (TopPreserving.hom_toOrderHom_last f) j₁).castAdd
        (Y.obj.len + 1)).cast (Nat.succ_add X.obj.len (Y.obj.len + 1))) := by
  refine ((eq_cutOrderHom_apply_iff _ _ _).2 fun i ↦ ?_).symm
  rw [Fin.lt_def, Fin.lt_def]
  simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]
  by_cases hi : i.val ≤ X.obj.len
  · -- Expose the underlying order hom across the wide-subcategory wrapper.
    erw [endpointGluing_map_val_of_le f g i hi]
    rw [← not_le, ← not_le]
    refine not_congr ?_
    simpa only [Fin.le_def, Fin.val_mk] using
      (f.hom.toOrderHom.leftAdjoint_le_iff (TopPreserving.hom_toOrderHom_last f)
        (y := j₁) (x := ⟨i.val, by omega⟩))
  · erw [endpointGluing_map_val_of_gt f g i (by omega)]
    have h₁ : (f.hom.toOrderHom.leftAdjoint (TopPreserving.hom_toOrderHom_last f) j₁).val <
        X.obj.len + 1 := Fin.isLt _
    have h₂ : j₁.val < X'.obj.len + 1 := Fin.isLt _
    omega

private theorem cut_map_inclusion_endpointGluing_natAdd
    {X X' : TopPreserving} {Y Y' : BotPreserving} (f : X ⟶ X') (g : Y ⟶ Y')
    (j₂ : Fin (Y'.obj.len + 1)) :
    cutOrderHom (EndpointGluing.map f g).toOrderHom
        ((j₂.natAdd (X'.obj.len + 1)).cast (Nat.succ_add X'.obj.len (Y'.obj.len + 1))) =
      (((g.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero g) j₂).natAdd
        (X.obj.len + 1)).cast (Nat.succ_add X.obj.len (Y.obj.len + 1))) := by
  refine ((eq_cutOrderHom_apply_iff _ _ _).2 fun i ↦ ?_).symm
  rw [Fin.lt_def, Fin.lt_def]
  simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
  by_cases hi : i.val ≤ X.obj.len
  · erw [endpointGluing_map_val_of_le f g i hi]
    have h₁ : (f.hom.toOrderHom ⟨i.val, by omega⟩).val < X'.obj.len + 1 := Fin.isLt _
    omega
  · have hiLt : i.val < X.obj.len + Y.obj.len + 1 := i.isLt
    erw [endpointGluing_map_val_of_gt f g i (by omega)]
    have hle : (⟨i.val - X.obj.len, by omega⟩ : Fin (Y.obj.len + 1)) ≤
        g.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero g) j₂ ↔
        g.hom.toOrderHom ⟨i.val - X.obj.len, by omega⟩ ≤ j₂ :=
      g.hom.toOrderHom.le_rightAdjoint_iff (BotPreserving.hom_toOrderHom_zero g)
    simp only [Fin.le_def] at hle
    omega

/-- Taking cuts of the endpoint gluing of a top-preserving ordinal and a bottom-preserving
ordinal preserves the glued block order and applies the top/bottom adjoint duality to each
factor. -/
theorem cut_obj_inclusion_endpointGluing (X : TopPreserving) (Y : BotPreserving) :
    cut.obj (op (inclusion.obj (EndpointGluing.functor.obj (X, Y)))) =
      botTopOrdinalSum.obj
        (topPreservingOpToBotPreserving.obj (op X),
          (botPreservingToTopPreservingOp.obj Y).unop) := (rfl)

/-- Taking cuts dualizes endpoint gluing of maps to disjoint ordinal sum via the
top/bottom Galois adjoint dualities. -/
theorem cut_map_inclusion_endpointGluing {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    cut.map (inclusion.map (EndpointGluing.map f g)).op =
      botTopOrdinalSum.map
        (X := (topPreservingOpToBotPreserving.obj (op X'),
          (botPreservingToTopPreservingOp.obj Y').unop))
        (Y := (topPreservingOpToBotPreserving.obj (op X),
          (botPreservingToTopPreservingOp.obj Y).unop))
        (topPreservingOpToBotPreserving.map f.op,
          (botPreservingToTopPreservingOp.map g).unop) := by
  apply EndpointPreserving.hom_ext'
  apply OrderHom.ext
  funext j
  simp only [cut_map_hom_toOrderHom, Quiver.Hom.unop_op, toOrderHom_inclusion_map,
    botTopOrdinalSum_map_hom]
  obtain ⟨j, rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add X'.obj.len (Y'.obj.len + 1))).surjective j
  induction j using Fin.addCases with
  | left j₁ =>
    -- Extended rewriting unfolds the dualized object dimensions inside `tensorHomOf`.
    erw [tensorHomOf_apply_castAdd]
    rw [topPreservingOpToBotPreserving_map_toOrderHom, Quiver.Hom.unop_op]
    exact cut_map_inclusion_endpointGluing_castAdd f g j₁
  | right j₂ =>
    erw [tensorHomOf_apply_natAdd]
    rw [botPreservingToTopPreservingOp_map_toOrderHom]
    exact cut_map_inclusion_endpointGluing_natAdd f g j₂

/-- Cut duality intertwines opposite endpoint gluing with disjoint ordinal sum via the
top/bottom adjoint dualities. -/
theorem endpointGluing_op_comp_cut :
    EndpointGluing.functor.op ⋙ inclusion.op ⋙ cut =
      (prodOpEquiv TopPreserving BotPreserving).functor ⋙
        topPreservingOpToBotPreserving.prod botPreservingToTopPreservingOp.leftOp ⋙
          botTopOrdinalSum :=
  CategoryTheory.Functor.hext (fun X ↦ cut_obj_inclusion_endpointGluing X.unop.1 X.unop.2)
    fun _ _ α ↦ heq_of_eq (cut_map_inclusion_endpointGluing α.unop.1 α.unop.2)

/-- Disjoint ordinal sum followed by `uncut` agrees with opposite endpoint gluing after
applying the top/bottom adjoint dualities. -/
theorem botTopOrdinalSum_comp_uncut :
    botTopOrdinalSum ⋙ uncut =
      botPreservingToTopPreservingOp.prod topPreservingOpToBotPreserving.rightOp ⋙
        (prodOpEquiv TopPreserving BotPreserving).inverse ⋙
          EndpointGluing.functor.op ⋙ inclusion.op := by
  apply cutIsoCat.comp_functor_injective
  rw [Functor.assoc, cutIsoCat_functor, uncut_comp_cut, Functor.comp_id,
    Functor.assoc, Functor.assoc, Functor.assoc, endpointGluing_op_comp_cut]
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
  have hL : (botPreservingToTopPreservingOp ⋙ topPreservingOpToBotPreserving).map f.1 = f.1 :=
    eq_of_heq (Functor.hcongr_hom
      botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving f.1)
  have hR : (topPreservingOpToBotPreserving.rightOp ⋙
      botPreservingToTopPreservingOp.leftOp).map f.2 = f.2 :=
    Quiver.Hom.op_inj (eq_of_heq (Functor.hcongr_hom
      topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp f.2.op))
  refine heq_of_eq ?_
  exact (congrArg (fun p ↦ botTopOrdinalSum.map p) (Prod.ext hL hR)).symm

end TauCeti.SimplexCategory
