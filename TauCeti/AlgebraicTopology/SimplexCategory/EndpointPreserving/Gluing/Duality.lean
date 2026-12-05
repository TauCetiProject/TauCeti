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
augmented ordinal by its chain of cuts. Conversely, taking left adjoints
transforms interval gluing into bottom-preserving ordinal sum through the
inverse cut functor.

The identities hold on arbitrary augmented ordinals and morphisms, including
empty ordinals and augmentations, and package as equalities of functors.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum monoidal structure on `AugmentedSimplexCategory`
and the existing finite-order adjoint and cut dualities.
-/

public noncomputable section

namespace TauCeti.SimplexCategory.EndpointGluing

open CategoryTheory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.SimplexCategory _root_.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- The object of `BotPreserving.ordinalSum` dualizes to `topInterval` on the dual
object and cut interval. -/
theorem botPreservingToTopPreservingOp_ordinalSum_obj
    (X : BotPreserving) (A : AugmentedSimplexCategory) :
    (botPreservingToTopPreservingOp.obj (BotPreserving.ordinalSum.obj (X, A))).unop =
      topInterval.obj ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op A)) := by
  apply WideSubcategory.ext
  ext
  exact len_ordinalSumRightObj X.obj A

private theorem topPreserving_conj_eqToHom_val {X X' Y Y' : TopPreserving}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) (j : Fin (X'.obj.len + 1)) :
    ((eqToHom hX ≫ f ≫ eqToHom hY).hom.toOrderHom j).val =
      (f.hom.toOrderHom (j.cast (by subst hX; rfl))).val := by
  subst hX hY
  simp

private theorem botPreserving_fin_le_conj_iff {X Y : BotPreserving}
    {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B)
    (i : Fin ((BotPreserving.ordinalSum.obj (X, A)).obj.len + 1))
    (j : Fin ((BotPreserving.ordinalSum.obj (Y, B)).obj.len + 1)) :
    (i ≤ (eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj Y B) ≫
      topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
      eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj X A).symm).hom.toOrderHom j) ↔
      i.val ≤ ((topInterval.map
        (X := ((botPreservingToTopPreservingOp.obj Y).unop, cut.obj (op B)))
        (Y := ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op A)))
        ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op)).hom.toOrderHom
        (j.cast (by simp [Nat.add_assoc]))).val := by
  -- Reduce the dual endpoint wrapper to compare underlying vertex indices.
  erw [Fin.le_def]
  exact iff_of_eq (congrArg (i.val ≤ ·) (topPreserving_conj_eqToHom_val _ _ _ j))

private theorem botPreserving_rightAdjoint_le_iff {X Y : BotPreserving} (f : X ⟶ Y)
    {a : ℕ} (ha : a < X.obj.len + 1) {b : ℕ} (hb : b < Y.obj.len + 1) :
    (f.hom.toOrderHom ⟨a, ha⟩).val ≤ b ↔
      a ≤ (f.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero f) ⟨b, hb⟩).val := by
  have h := (OrderHom.le_rightAdjoint_iff f.hom.toOrderHom
    (BotPreserving.hom_toOrderHom_zero f) (y := ⟨a, ha⟩) (x := ⟨b, hb⟩)).symm
  simpa only [Fin.le_def] using h

private theorem topInterval_map_val_le {X X' : TopPreserving} {I I' : EndpointPreserving}
    (f : X ⟶ X') (g : I ⟶ I') (j : Fin ((topInterval.obj (X, I)).obj.len + 1))
    (hj : j.val ≤ X.obj.len) :
    ((topInterval.map (X := (X, I)) (Y := (X', I')) (f, g)).hom.toOrderHom j).val =
      (f.hom.toOrderHom ⟨j.val, by omega⟩).val := by
  have h := congrArg (fun k ↦ (k.toOrderHom ⟨j.val, by omega⟩).val)
    (gluingInl_map f (Y := ⟨I.obj⟩) (Y' := ⟨I'.obj⟩)
      ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInl_apply] at h
  rw [← topInterval_map_hom] at h
  have hj' : (⟨j.val, by omega⟩ : Fin (X.obj.len + I.obj.len + 1)) = j := Fin.ext rfl
  rw [hj'] at h
  exact h

private theorem topInterval_map_val_gt {X X' : TopPreserving} {I I' : EndpointPreserving}
    (f : X ⟶ X') (g : I ⟶ I') (j : Fin ((topInterval.obj (X, I)).obj.len + 1))
    (hj : X.obj.len < j.val) :
    ((topInterval.map (X := (X, I)) (Y := (X', I')) (f, g)).hom.toOrderHom j).val =
      X'.obj.len + (g.hom.toOrderHom ⟨j.val - X.obj.len, by
        have := j.isLt; simp only [topInterval_obj, len_mk] at this; omega⟩).val := by
  have hjlt : j.val < X.obj.len + I.obj.len + 1 := by
    simpa only [topInterval_obj, len_mk] using j.isLt
  let j₀ : Fin (I.obj.len + 1) := ⟨j.val - X.obj.len, by omega⟩
  have h := congrArg (fun k ↦ (k.toOrderHom j₀).val)
    (gluingInr_map f (Y := ⟨I.obj⟩) (Y' := ⟨I'.obj⟩)
      ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInr_apply] at h
  rw [← topInterval_map_hom] at h
  have hj' : (⟨X.obj.len + j₀.val, by dsimp [j₀]; omega⟩ :
      Fin (X.obj.len + I.obj.len + 1)) = j := Fin.ext (by dsimp [j₀]; omega)
  rw [hj'] at h
  exact h

private theorem ordinalSum_map_of_val_le {X Y : BotPreserving}
    {A₀ B₀ : _root_.SimplexCategory} (f : X ⟶ Y)
    (g : WithInitial.of A₀ ⟶ WithInitial.of B₀)
    (i : Fin ((BotPreserving.ordinalSum.obj (X, .of A₀)).obj.len + 1))
    (hi : i.val ≤ X.obj.len) :
    ((BotPreserving.ordinalSum.map (X := (X, .of A₀)) (Y := (Y, .of B₀))
      (f ×ₘ g)).hom.toOrderHom i).val =
      (f.hom.toOrderHom ⟨i.val, by omega⟩).val := by
  simp only [BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_of]
  have h := congrArg Fin.val (tensorHomOf_apply_castAdd f.hom (WithInitial.down g)
    ⟨i.val, by omega⟩)
  have hi₀ : ((⟨i.val, by omega⟩ : Fin (X.obj.len + 1)).castAdd (A₀.len + 1)).cast
      (Nat.succ_add X.obj.len (A₀.len + 1)) = i := Fin.ext rfl
  rw [hi₀] at h
  exact h.trans (Fin.val_cast _ _)

private theorem ordinalSum_map_of_val_gt {X Y : BotPreserving}
    {A₀ B₀ : _root_.SimplexCategory} (f : X ⟶ Y)
    (g : WithInitial.of A₀ ⟶ WithInitial.of B₀)
    (i : Fin ((BotPreserving.ordinalSum.obj (X, .of A₀)).obj.len + 1))
    (hi : X.obj.len < i.val) :
    ((BotPreserving.ordinalSum.map (X := (X, .of A₀)) (Y := (Y, .of B₀))
      (f ×ₘ g)).hom.toOrderHom i).val =
      Y.obj.len + 1 + (toOrderHom g ⟨i.val - (X.obj.len + 1), by
        have hilt : i.val < X.obj.len + A₀.len + 1 + 1 := by
          simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using i.isLt
        rw [card_of]
        omega⟩).val := by
  have hilt : i.val < X.obj.len + A₀.len + 1 + 1 := by
    simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using i.isLt
  simp only [BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_of]
  let i₁ : Fin (A₀.len + 1) := ⟨i.val - (X.obj.len + 1), by omega⟩
  have h := congrArg Fin.val (tensorHomOf_apply_natAdd f.hom (WithInitial.down g) i₁)
  have hi₁ : (i₁.natAdd (X.obj.len + 1)).cast (Nat.succ_add X.obj.len (A₀.len + 1)) = i :=
    Fin.ext (by dsimp [i₁]; omega)
  rw [hi₁] at h
  simp only [Fin.val_cast, Fin.val_natAdd] at h
  erw [h, toOrderHom_of]
  dsimp [i₁]
  omega

private theorem galoisConnection_ordinalSum_topInterval_of_gt
    {X Y : BotPreserving} {A₀ B₀ : _root_.SimplexCategory} (f : X ⟶ Y)
    (g : WithInitial.of A₀ ⟶ WithInitial.of B₀)
    {i : Fin ((BotPreserving.ordinalSum.obj (X, .of A₀)).obj.len + 1)}
    {j : Fin ((BotPreserving.ordinalSum.obj (Y, .of B₀)).obj.len + 1)}
    (hlti : X.obj.len < i.val) (hltj : Y.obj.len < j.val) :
    ((BotPreserving.ordinalSum.map (X := (X, .of A₀)) (Y := (Y, .of B₀))
        (f ×ₘ g)).hom.toOrderHom i).val ≤ j.val ↔
      i.val ≤ ((topInterval.map
        (X := ((botPreservingToTopPreservingOp.obj Y).unop, cut.obj (op (.of B₀))))
        (Y := ((botPreservingToTopPreservingOp.obj X).unop, cut.obj (op (.of A₀))))
        ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op)).hom.toOrderHom
        (j.cast (by simp [Nat.add_assoc]))).val := by
  have _hilt : i.val < X.obj.len + A₀.len + 1 + 1 := by
    simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using i.isLt
  have _hjlt : j.val < Y.obj.len + B₀.len + 1 + 1 := by
    simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using j.isLt
  rw [ordinalSum_map_of_val_gt _ _ _ hlti,
    topInterval_map_val_gt (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
      (by simpa using hltj)]
  dsimp [botPreservingToTopPreservingOp]
  have hcut := castSucc_lt_cutOrderHom_iff (toOrderHom g)
    ⟨i.val - (X.obj.len + 1), by rw [card_of]; omega⟩
    ⟨j.val - Y.obj.len, by rw [card_of]; omega⟩
  simp only [Fin.lt_def, Fin.val_castSucc] at hcut
  have hcut_eq : ∀ (x : Fin (card (.of B₀) + 1)), x.val = j.val - Y.obj.len →
      (cutOrderHom (toOrderHom g) x).val =
        (cutOrderHom (toOrderHom g) ⟨j.val - Y.obj.len, by rw [card_of]; omega⟩).val :=
    fun x hx ↦ congrArg (fun y ↦ (cutOrderHom (toOrderHom g) y).val) (Fin.ext hx)
  have hto_eq : ∀ (x : Fin (card (.of A₀))), x.val = i.val - (X.obj.len + 1) →
      (toOrderHom g x).val =
        (toOrderHom g ⟨i.val - (X.obj.len + 1), by rw [card_of]; omega⟩).val :=
    fun x hx ↦ congrArg (fun y ↦ (toOrderHom g y).val) (Fin.ext hx)
  -- Normalize the Fin.cast in the cut argument and the `toOrderHom` proof witness.
  erw [hcut_eq _ (congrArg (· - Y.obj.len) (Fin.val_cast _ _)), hto_eq _ rfl]
  omega

private theorem galoisConnection_ordinalSum_topInterval_of
    {X Y : BotPreserving} {A₀ B₀ : _root_.SimplexCategory} (f : X ⟶ Y)
    (g : WithInitial.of A₀ ⟶ WithInitial.of B₀) :
    GaloisConnection
      (BotPreserving.ordinalSum.map (X := (X, .of A₀)) (Y := (Y, .of B₀))
        (f ×ₘ g)).hom.toOrderHom
      (eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj Y (.of B₀)) ≫
        topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
          eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj X
            (.of A₀)).symm).hom.toOrderHom := by
  intro i j
  have _hilt : i.val < X.obj.len + A₀.len + 1 + 1 := by
    simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using i.isLt
  have _hjlt : j.val < Y.obj.len + B₀.len + 1 + 1 := by
    simpa [BotPreserving.ordinalSum_obj, Nat.add_assoc] using j.isLt
  rw [Fin.le_def, botPreserving_fin_le_conj_iff]
  by_cases hi : i.val ≤ X.obj.len <;> by_cases hj : j.val ≤ Y.obj.len
  · rw [ordinalSum_map_of_val_le _ _ _ hi,
      topInterval_map_val_le (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
        (by simpa using hj)]
    simp only [Fin.val_cast]
    rw [botPreservingToTopPreservingOp_map_toOrderHom]
    exact botPreserving_rightAdjoint_le_iff f (by omega) (by omega)
  · have hlt : Y.obj.len < j.val := Nat.lt_of_not_le hj
    rw [ordinalSum_map_of_val_le _ _ _ hi,
      topInterval_map_val_gt (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
        (by simpa using hlt)]
    have hf := (f.hom.toOrderHom ⟨i.val, by omega⟩).isLt
    dsimp [botPreservingToTopPreservingOp]
    omega
  · have hlt : X.obj.len < i.val := Nat.lt_of_not_le hi
    rw [ordinalSum_map_of_val_gt _ _ _ hlt,
      topInterval_map_val_le (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
        (by simpa using hj)]
    have hfad := (f.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero f)
      ⟨j.val, by omega⟩).isLt
    dsimp [botPreservingToTopPreservingOp] at hfad ⊢
    omega
  · exact galoisConnection_ordinalSum_topInterval_of_gt f g
      (Nat.lt_of_not_le hi) (Nat.lt_of_not_le hj)

private theorem galoisConnection_ordinalSum_topInterval_fromStar
    {X Y : BotPreserving} {B₀ : _root_.SimplexCategory} (f : X ⟶ Y)
    (g : (.star : AugmentedSimplexCategory) ⟶ .of B₀) :
    GaloisConnection
      (BotPreserving.ordinalSum.map (X := (X, .star)) (Y := (Y, .of B₀))
        (f ×ₘ g)).hom.toOrderHom
      (eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj Y (.of B₀)) ≫
        topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
          eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj X .star).symm).hom.toOrderHom := by
  intro i j
  have hi : i.val < X.obj.len + 1 := by
    simpa [BotPreserving.ordinalSum_obj] using i.isLt
  rw [Fin.le_def, botPreserving_fin_le_conj_iff]
  simp only [BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_fromStar]
  have hL : ((f.hom ≫ inl' Y.obj B₀).toOrderHom i).val = (f.hom.toOrderHom i).val := by
    -- The left-summand inclusion preserves numerical vertex indices after ordinal-sum unfolding.
    erw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_eval]
    rfl
  -- Match the underlying ordinal-sum endpoint to rewrite the left inclusion.
  erw [hL]
  by_cases hj : j.val ≤ Y.obj.len
  · rw [topInterval_map_val_le (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
      (by simpa using hj)]
    simp only [Fin.val_cast]
    rw [botPreservingToTopPreservingOp_map_toOrderHom]
    exact botPreserving_rightAdjoint_le_iff f hi (by omega)
  · have hlt : Y.obj.len < j.val := Nat.lt_of_not_le hj
    rw [topInterval_map_val_gt (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
      (by simpa using hlt)]
    have := (f.hom.toOrderHom i).isLt
    dsimp [botPreservingToTopPreservingOp]
    omega

/-- Taking Galois right adjoints sends `BotPreserving.ordinalSum` to `topInterval`
applied to the dual map and the cut map. -/
theorem botPreservingToTopPreservingOp_map_ordinalSum_eq_topInterval
    {X Y : BotPreserving} {A B : AugmentedSimplexCategory} (f : X ⟶ Y) (g : A ⟶ B) :
    (botPreservingToTopPreservingOp.map
      (BotPreserving.ordinalSum.map (X := (X, A)) (Y := (Y, B)) (f ×ₘ g))).unop =
      eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj Y B) ≫
        topInterval.map ((botPreservingToTopPreservingOp.map f).unop, cut.map g.op) ≫
          eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj X A).symm := by
  apply TopPreserving.hom_ext'
  rw [botPreservingToTopPreservingOp_map_toOrderHom]
  refine OrderHom.rightAdjoint_eq_of_galoisConnection _ ?_
  cases A with
  | star =>
    cases B with
    | star =>
      intro i j
      have hj : j.val ≤ Y.obj.len := Nat.lt_succ_iff.mp (by
        simpa [BotPreserving.ordinalSum_obj] using j.isLt)
      -- Reduce the dual endpoint wrapper to rewrite the `Fin` inequality.
      rw [Fin.le_def]
      erw [botPreserving_fin_le_conj_iff]
      simp only [BotPreserving.ordinalSum_map_hom, ordinalSumRight_map_star]
      rw [topInterval_map_val_le (botPreservingToTopPreservingOp.map f).unop (cut.map g.op) _
        (by simpa using hj)]
      simp only [Fin.val_cast]
      rw [botPreservingToTopPreservingOp_map_toOrderHom]
      have hi : i.val < X.obj.len + 1 := by
        simpa [BotPreserving.ordinalSum_obj] using i.isLt
      exact botPreserving_rightAdjoint_le_iff f hi (by omega)
    | of B₀ => exact galoisConnection_ordinalSum_topInterval_fromStar f g
  | of A₀ =>
    cases B with
    | star => exact g.elim
    | of B₀ => exact galoisConnection_ordinalSum_topInterval_of f g

private theorem topInterval_map_heq {X X' Y Y' : TopPreserving} {I I' J J' : EndpointPreserving}
    (hX : X = X') (hY : Y = Y') (hI : I = I') (hJ : J = J')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : I ⟶ J} {g' : I' ⟶ J'}
    (hf : f ≍ f') (hg : g ≍ g') :
    topInterval.map (X := (X, I)) (Y := (Y, J)) (f, g) ≍
      topInterval.map (X := (X', I')) (Y := (Y', J')) (f', g') := by
  subst hX hY hI hJ
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

private theorem topPreservingOpToBotPreserving_map_heq {X X' Y Y' : TopPreserving}
    (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : f ≍ f') :
    topPreservingOpToBotPreserving.map f.op ≍ topPreservingOpToBotPreserving.map f'.op := by
  subst hX hY
  cases eq_of_heq hf
  rfl

/-- As functors `TopPreserving × AugmentedSimplexCategoryᵒᵖ ⥤ TopPreserving`,
dualizing `BotPreserving.ordinalSum` equals `topInterval` composed with `cut`. -/
theorem ordinalSum_op_comp_botPreservingToTopPreservingOp :
    topPreservingOpToBotPreserving.rightOp.prod (𝟭 AugmentedSimplexCategoryᵒᵖ) ⋙
        (prodOpEquiv BotPreserving AugmentedSimplexCategory).inverse ⋙
          BotPreserving.ordinalSum.op ⋙ botPreservingToTopPreservingOp.leftOp =
      (𝟭 TopPreserving).prod cut ⋙ topInterval := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨X, A⟩
    refine (botPreservingToTopPreservingOp_ordinalSum_obj _ A.unop).trans ?_
    simp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, op_unop]
    rfl
  · rintro ⟨X, A⟩ ⟨Y, B⟩ ⟨f, g⟩
    dsimp only [Functor.comp_obj, Functor.prod_obj, Functor.rightOp_obj, Functor.id_obj,
      Functor.leftOp_obj, prodOpEquiv_inverse_obj, Functor.op_obj,
      Functor.comp_map, Functor.prod_map, Functor.rightOp_map, Functor.id_map,
      Functor.leftOp_map, prodOpEquiv_inverse_map, Functor.op_map]
    have h0 : (BotPreserving.ordinalSum.map (Quiver.Hom.unop
        (Opposite.op ((topPreservingOpToBotPreserving.map f.op).op.unop ×ₘ g.unop)))).op.unop =
        BotPreserving.ordinalSum.map (topPreservingOpToBotPreserving.map f.op ×ₘ g.unop) := rfl
    rw [h0, botPreservingToTopPreservingOp_map_ordinalSum_eq_topInterval]
    have hf : (botPreservingToTopPreservingOp.map
        (topPreservingOpToBotPreserving.map f.op)).unop = f := by
      apply Quiver.Hom.op_inj
      exact eq_of_heq (Functor.hcongr_hom
        topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp f.op)
    apply eq_of_heq
    simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact topInterval_map_heq rfl rfl (congrArg cut.obj A.op_unop)
      (congrArg cut.obj B.op_unop) (heq_of_eq hf)
      (by simp only [Quiver.Hom.op_unop]; exact HEq.rfl)

/-- The object of `topInterval` dualizes to `BotPreserving.ordinalSum` on the dual
object and uncut ordinal. -/
theorem topPreservingOpToBotPreserving_topInterval_obj
    (X : TopPreserving) (I : EndpointPreserving) :
    topPreservingOpToBotPreserving.obj (op (topInterval.obj (X, I))) =
      BotPreserving.ordinalSum.obj
        (topPreservingOpToBotPreserving.obj (op X), (uncut.obj I).unop) := by
  apply WideSubcategory.ext
  ext
  simp [len_ordinalSumRightObj, TauCeti.AugmentedSimplexCategory.card_ofCard]

private theorem topInterval_uncut_heq
    {X Y : TopPreserving} {I J : EndpointPreserving} (f : X ⟶ Y) (g : I ⟶ J) :
    topPreservingOpToBotPreserving.map
      (eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj _ _) ≫
        topInterval.map
          (X := ((botPreservingToTopPreservingOp.obj
            (topPreservingOpToBotPreserving.obj (op X))).unop, cut.obj (op (uncut.obj I).unop)))
          (Y := ((botPreservingToTopPreservingOp.obj
            (topPreservingOpToBotPreserving.obj (op Y))).unop, cut.obj (op (uncut.obj J).unop)))
          ((botPreservingToTopPreservingOp.map (topPreservingOpToBotPreserving.map f.op)).unop,
            cut.map (uncut.map g).unop.op) ≫
        eqToHom (botPreservingToTopPreservingOp_ordinalSum_obj _ _).symm).op ≍
      topPreservingOpToBotPreserving.map
        (topInterval.map (X := (X, I)) (Y := (Y, J)) (f, g)).op := by
  have htop : (botPreservingToTopPreservingOp.map (topPreservingOpToBotPreserving.map f.op)).unop =
      f :=
    Quiver.Hom.op_inj (eq_of_heq (Functor.hcongr_hom
      topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp f.op))
  have hI' : cut.obj (op (uncut.obj I).unop) = I := by
    rw [op_unop]; exact Functor.congr_obj uncut_comp_cut I
  have hJ' : cut.obj (op (uncut.obj J).unop) = J := by
    rw [op_unop]; exact Functor.congr_obj uncut_comp_cut J
  have hR : topInterval.map
      (X := ((botPreservingToTopPreservingOp.obj (topPreservingOpToBotPreserving.obj (op X))).unop,
        cut.obj (op (uncut.obj I).unop)))
      (Y := ((botPreservingToTopPreservingOp.obj (topPreservingOpToBotPreserving.obj (op Y))).unop,
        cut.obj (op (uncut.obj J).unop)))
      ((botPreservingToTopPreservingOp.map (topPreservingOpToBotPreserving.map f.op)).unop,
        cut.map (uncut.map g).unop.op) ≍
      topInterval.map (X := (X, I)) (Y := (Y, J)) (f, g) :=
    topInterval_map_heq rfl rfl hI' hJ' (heq_of_eq htop)
      (by rw [Quiver.Hom.op_unop]; exact Functor.hcongr_hom uncut_comp_cut g)
  simp only [op_comp, Functor.map_comp, eqToHom_op, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact topPreservingOpToBotPreserving_map_heq
    (congrArg (fun K ↦ topInterval.obj (X, K)) hI')
    (congrArg (fun K ↦ topInterval.obj (Y, K)) hJ') hR

/-- Taking Galois left adjoints sends `topInterval` to `BotPreserving.ordinalSum`
applied to the dual map and the uncut map. -/
theorem topPreservingOpToBotPreserving_map_topInterval
    {X Y : TopPreserving} {I J : EndpointPreserving} (f : X ⟶ Y) (g : I ⟶ J) :
    topPreservingOpToBotPreserving.map (topInterval.map (X := (X, I)) (Y := (Y, J)) (f, g)).op =
      eqToHom (topPreservingOpToBotPreserving_topInterval_obj Y J) ≫
        BotPreserving.ordinalSum.map
          (topPreservingOpToBotPreserving.map f.op ×ₘ (uncut.map g).unop) ≫
          eqToHom (topPreservingOpToBotPreserving_topInterval_obj X I).symm := by
  have h := congrArg (fun k ↦ topPreservingOpToBotPreserving.map k.op)
    (botPreservingToTopPreservingOp_map_ordinalSum_eq_topInterval
      (topPreservingOpToBotPreserving.map f.op) (uncut.map g).unop)
  have hL : topPreservingOpToBotPreserving.map
      (botPreservingToTopPreservingOp.map (BotPreserving.ordinalSum.map
        (topPreservingOpToBotPreserving.map f.op ×ₘ (uncut.map g).unop))) ≍
      BotPreserving.ordinalSum.map
        (topPreservingOpToBotPreserving.map f.op ×ₘ (uncut.map g).unop) :=
    Functor.hcongr_hom botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving _
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [Quiver.Hom.op_unop] at h
  exact (topInterval_uncut_heq f g).symm.trans ((heq_of_eq h).symm.trans hL)

/-- Dualizing `topInterval` via `topPreservingOpToBotPreserving` agrees with
`BotPreserving.ordinalSum` composed with `uncut`. -/
theorem topInterval_op_comp_topPreservingOpToBotPreserving :
    topInterval.op ⋙ topPreservingOpToBotPreserving =
      (prodOpEquiv TopPreserving EndpointPreserving).functor ⋙
        topPreservingOpToBotPreserving.prod uncut.leftOp ⋙ BotPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨X, I⟩
    exact topPreservingOpToBotPreserving_topInterval_obj X I
  · rintro ⟨X, I⟩ ⟨Y, J⟩ f
    exact topPreservingOpToBotPreserving_map_topInterval f.unop.1 f.unop.2

end TauCeti.SimplexCategory.EndpointGluing
