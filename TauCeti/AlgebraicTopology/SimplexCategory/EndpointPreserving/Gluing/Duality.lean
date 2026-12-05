/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.OrdinalSum
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality

/-!
# Duality between bottom-preserving ordinal sum and interval gluing

Taking finite-order Galois right adjoints transforms right ordinal sum of a
bottom-preserving ordinal with an augmented ordinal into interval gluing of a
top-preserving ordinal with an endpoint-preserving interval, replacing the
augmented ordinal by its chain of cuts. The underlying bottom-preserving ordinal
sum restricts Robin Carlier's monoidal structure on `AugmentedSimplexCategory` in
Mathlib.

The identities hold on arbitrary augmented ordinals and morphisms, including
empty ordinals and augmentations, and package as an equality of functors
`(BotPreserving × AugmentedSimplexCategory)ᵒᵖ ⥤ TopPreserving`.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.SimplexCategory.EndpointGluing

open CategoryTheory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.SimplexCategory _root_.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- The object of `BotPreserving.ordinalSum` dualizes to `topInterval` on the dual
object and cut interval. -/
theorem botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval
    (X : BotPreserving) (A : AugmentedSimplexCategory) :
    (botPreservingToTopPreservingOp.obj (BotPreserving.ordinalSum.obj (X, A))).unop =
      topInterval.obj ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op A)) := by
  apply WideSubcategory.ext
  ext
  exact len_ordinalSumRightObj X.obj A

private theorem topPreserving_conj_eqToHom_val {X X' Y Y' : TopPreserving}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) (j : Fin (X'.obj.len + 1)) :
    ((eqToHom hX ≫ f ≫ eqToHom hY).hom.toOrderHom j).val =
      (f.hom.toOrderHom (j.cast (congrArg (fun Z ↦ Z.obj.len + 1) hX))).val := by
  subst hX hY
  simp

private theorem len_botPreservingToTopPreservingOp_obj (X : BotPreserving) :
    (botPreservingToTopPreservingOp.obj X).unop.obj.len = X.obj.len := by
  rw [botPreservingToTopPreservingOp_obj, unop_op]

private theorem val_cast_le_botPreservingToTopPreservingOp_len {Y : BotPreserving} {n m : ℕ}
    (j : Fin n) (h : n = m) :
    (j.cast h).val ≤ (botPreservingToTopPreservingOp.obj Y).unop.obj.len ↔ j.val ≤ Y.obj.len := by
  rw [Fin.val_cast, len_botPreservingToTopPreservingOp_obj]

private theorem botPreservingToTopPreservingOp_len_le_val_cast {Y : BotPreserving} {n m : ℕ}
    (j : Fin n) (h : n = m) :
    (botPreservingToTopPreservingOp.obj Y).unop.obj.len ≤ (j.cast h).val ↔ Y.obj.len ≤ j.val := by
  rw [Fin.val_cast, len_botPreservingToTopPreservingOp_obj]

private theorem botPreserving_ordinalSum_conj_eqToHom_val {X Y : BotPreserving}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (j : Fin ((BotPreserving.ordinalSum.obj (Y, B)).obj.len + 1)) :
    ((eqToHom (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval Y B) ≫
      topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
      eqToHom
        (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval X A).symm).hom.toOrderHom
      j).val =
      ((topInterval.map
        (X := ((botPreservingToTopPreservingOp.obj Y).unop, cut.obj (op B)))
        (Y := ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op A)))
        ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op)).hom.toOrderHom
        (j.cast (by simp only [BotPreserving.len_ordinalSum_obj, EndpointGluing.topInterval_obj,
          len_mk, len_botPreservingToTopPreservingOp_obj, cut_obj]))).val := by
  -- Passing `j` to `topPreserving_conj_eqToHom_val` uses the definitional equality
  -- `(botPreservingToTopPreservingOp.obj Z).unop.obj.len = Z.obj.len`.
  refine (topPreserving_conj_eqToHom_val _ _ _ j).trans ?_
  exact congrArg (fun x ↦ ((topInterval.map _).hom.toOrderHom x).val) (Fin.ext rfl)

private theorem galoisConnection_ordinalSum_topInterval_of_gt
    {X Y : BotPreserving} {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    {i : Fin ((BotPreserving.ordinalSum.obj (X, A)).obj.len + 1)}
    {j : Fin ((BotPreserving.ordinalSum.obj (Y, B)).obj.len + 1)}
    (hlti : X.obj.len < i.val) (hltj : Y.obj.len < j.val)
    (hjcast : (BotPreserving.ordinalSum.obj (Y, B)).obj.len + 1 =
      (topInterval.obj ((botPreservingToTopPreservingOp.obj Y).unop, cut.obj (op B))).obj.len + 1) :
    ((BotPreserving.ordinalSum.map (X := (X, A)) (Y := (Y, B))
        (f ×ₘ g)).hom.toOrderHom i).val ≤ j.val ↔
      i.val ≤ ((topInterval.map
        (X := ((botPreservingToTopPreservingOp.obj Y).unop, cut.obj (op B)))
        (Y := ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op A)))
        ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op)).hom.toOrderHom
        (j.cast hjcast)).val := by
  rw [BotPreserving.ordinalSum_map_toOrderHom_val_of_lt _ _ _ hlti,
    topInterval_map_toOrderHom_val_of_ge (botPreservingToTopPreservingOp.map f).unop
      (cut.map g.op) _ ((botPreservingToTopPreservingOp_len_le_val_cast j _).2 hltj.le)]
  simp only [len_botPreservingToTopPreservingOp_obj, Fin.val_cast,
    cut_map_hom_toOrderHom, Quiver.Hom.unop_op]
  have hilt := BotPreserving.val_lt_of_ordinalSum_obj i
  have hjlt := BotPreserving.val_lt_of_ordinalSum_obj j
  let i₁ : Fin A.card := ⟨i.val - (X.obj.len + 1), by omega⟩
  let j₁ : Fin (B.card + 1) := ⟨j.val - Y.obj.len, by omega⟩
  have hcut := castSucc_lt_cutOrderHom_iff (toOrderHom g) i₁ j₁
  simp only [Fin.lt_def, Fin.val_castSucc] at hcut
  have h1 : Y.obj.len + 1 + (toOrderHom g i₁).val ≤ j.val ↔ (toOrderHom g i₁).val < j₁.val := by
    dsimp only [j₁]; omega
  have h2 : i₁.val < (cutOrderHom (toOrderHom g) j₁).val ↔
      i.val ≤ X.obj.len + (cutOrderHom (toOrderHom g) j₁).val := by
    dsimp only [i₁]; omega
  exact h1.trans (hcut.symm.trans h2)

private theorem galoisConnection_ordinalSum_topInterval
    {X Y : BotPreserving} {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    GaloisConnection
      (BotPreserving.ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g)).hom.toOrderHom
      (eqToHom (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval Y B) ≫
        topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
          eqToHom
            (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval X
              A).symm).hom.toOrderHom := by
  intro i j
  rw [Fin.le_def]
  -- `Fin.le_def` on the RHS uses the definitional equality
  -- `(botPreservingToTopPreservingOp.obj Z).unop.obj.len = Z.obj.len`.
  refine Iff.trans ?_ Fin.le_def.symm
  rw [botPreserving_ordinalSum_conj_eqToHom_val]
  by_cases hi : i.val ≤ X.obj.len <;> by_cases hj : j.val ≤ Y.obj.len
  · rw [BotPreserving.ordinalSum_map_toOrderHom_val_of_le _ _ _ hi,
      topInterval_map_toOrderHom_val_of_le (botPreservingToTopPreservingOp.map f).unop
        (cut.map g.op) _ ((val_cast_le_botPreservingToTopPreservingOp_len j _).2 hj)]
    simp only [Fin.val_cast]
    rw [botPreservingToTopPreservingOp_map_toOrderHom]
    have h := (OrderHom.le_rightAdjoint_iff f.hom.toOrderHom
      (BotPreserving.hom_toOrderHom_zero f)
      (y := ⟨i.val, by omega⟩) (x := ⟨j.val, by omega⟩)).symm
    rw [Fin.le_def, Fin.le_def] at h
    exact h
  · have hlt : Y.obj.len < j.val := Nat.lt_of_not_le hj
    rw [BotPreserving.ordinalSum_map_toOrderHom_val_of_le _ _ _ hi,
      topInterval_map_toOrderHom_val_of_ge (botPreservingToTopPreservingOp.map f).unop
        (cut.map g.op) _ ((botPreservingToTopPreservingOp_len_le_val_cast j _).2 hlt.le)]
    rw [len_botPreservingToTopPreservingOp_obj]
    have hf := (f.hom.toOrderHom ⟨i.val, by omega⟩).isLt
    omega
  · have hlt : X.obj.len < i.val := Nat.lt_of_not_le hi
    rw [BotPreserving.ordinalSum_map_toOrderHom_val_of_lt _ _ _ hlt,
      topInterval_map_toOrderHom_val_of_le (botPreservingToTopPreservingOp.map f).unop
        (cut.map g.op) _ ((val_cast_le_botPreservingToTopPreservingOp_len j _).2 hj)]
    simp only [Fin.val_cast, botPreservingToTopPreservingOp_map_toOrderHom]
    have hlen := len_botPreservingToTopPreservingOp_obj X
    omega
  · exact galoisConnection_ordinalSum_topInterval_of_gt f g
      (Nat.lt_of_not_le hi) (Nat.lt_of_not_le hj) _

/-- Taking Galois right adjoints sends `BotPreserving.ordinalSum` to `topInterval`
applied to the dual map and the cut map. -/
theorem botPreservingToTopPreservingOp_map_ordinalSum_eq_topInterval
    {X Y : BotPreserving} {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g))).unop =
      eqToHom (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval Y B) ≫
        topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
          eqToHom (botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval X A).symm := by
  apply TopPreserving.hom_ext'
  rw [botPreservingToTopPreservingOp_map_toOrderHom]
  exact OrderHom.rightAdjoint_eq_of_galoisConnection _
    (galoisConnection_ordinalSum_topInterval f g)

/-- Dualizing `BotPreserving.ordinalSum` via `botPreservingToTopPreservingOp.leftOp` agrees
with `topInterval` composed with `botPreservingToTopPreservingOp.leftOp` and `cut`. -/
theorem ordinalSum_op_comp_botPreservingToTopPreservingOp_leftOp_eq_topInterval :
    BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp =
      (prodOpEquiv BotPreserving AugmentedSimplexCategory).functor ⋙
        botPreservingToTopPreservingOp.leftOp.prod cut ⋙ topInterval := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨X, A⟩⟩
    exact botPreservingToTopPreservingOp_obj_ordinalSum_eq_topInterval X A
  · rintro ⟨⟨X, A⟩⟩ ⟨⟨Y, B⟩⟩ f
    exact botPreservingToTopPreservingOp_map_ordinalSum_eq_topInterval f.unop.1 f.unop.2

end TauCeti.SimplexCategory.EndpointGluing
