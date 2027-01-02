/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum.Basic
import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex

/-!
# Finality of opposite ordinal sum

The opposite of ordinal sum on two copies of the simplex category induces a final map on
nerves (`isFinal_nerveMap_ordinalSum_op`). The same holds after lifting the simplex category to
any universe (`isFinal_nerveMap_liftedOrdinalSumOp`), which is the form used for diagrams in
large quasicategories.

Edgewise subdivision into `r + 1` blocks is subdivision into `r` blocks followed by an ordinal
sum. The results here are therefore the binary step for comparing geometric realization with
realization after edgewise subdivision (Nikolaus and Scholze, *On topological cyclic homology*,
Appendix B, Proposition B.19).
-/

open CategoryTheory CategoryTheory.Prod Opposite Simplicial AugmentedSimplexCategory

universe u

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

noncomputable section

namespace ordinalSum

/-
An object of the comma category of an ordinal `[n]` is a weakly increasing string in `[n]` with
a cut into two nonempty blocks. Prepend 0 to the first block and append n to the second. This
larger object maps naturally both to the original string and to the constant choice of the two
singleton blocks 0 and n. The resulting zigzag contracts the nerve of the comma category.
-/

private abbrev grow := vertexJoin.prod joinVertex

private def interior (X : SimplexCategory × SimplexCategory) : X ⟶ grow.obj X :=
  δ 0 ×ₘ joinVertexInl X.2

private def ends (X : SimplexCategory × SimplexCategory) : (⦋0⦌, ⦋0⦌) ⟶ grow.obj X :=
  const ⦋0⦌ _ 0 ×ₘ joinVertexInr X.2

private lemma interior_map {X Y : SimplexCategory × SimplexCategory} (f : X ⟶ Y) :
    interior X ≫ grow.map f = f ≫ interior Y := by
  exact Prod.ext (δ_zero_comp_vertexJoin_map f.1) (joinVertexInl_comp_joinVertex_map f.2)

private lemma ends_map {X Y : SimplexCategory × SimplexCategory} (f : X ⟶ Y) :
    ends X ≫ grow.map f = ends Y := by
  exact Prod.ext (const_zero_comp_vertexJoin_map f.1) (joinVertexInr_comp_joinVertex_map f.2)

private lemma len_grow_fst (X : SimplexCategory × SimplexCategory) :
    (grow.obj X).1.len = X.1.len + 1 :=
  congrArg len (vertexJoin_obj X.1)

private lemma len_grow_snd (X : SimplexCategory × SimplexCategory) :
    (grow.obj X).2.len = X.2.len + 1 :=
  congrArg len (joinVertex_obj X.2)

private lemma len_grow (X : SimplexCategory × SimplexCategory) :
    (ordinalSum.obj (grow.obj X)).len = (ordinalSum.obj X).len + 2 := by
  rw [len_ordinalSum_obj, len_ordinalSum_obj, len_grow_fst, len_grow_snd]
  omega

private lemma interior_val (X : SimplexCategory × SimplexCategory)
    (i : Fin ((ordinalSum.obj X).len + 1)) :
    ((ordinalSum.map (interior X)).toOrderHom i).val = i.val + 1 := by
  rw [ordinalSum_map]
  obtain ⟨i, rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add X.1.len (X.2.len + 1))).surjective i
  induction i using Fin.addCases
  · rename_i i
    exact congrArg Fin.val (tensorHomOf_apply_castAdd (δ (n := X.1.len) 0) (joinVertexInl X.2) i)
  · rename_i i
    refine (congrArg Fin.val
      (tensorHomOf_apply_natAdd (δ (n := X.1.len) 0) (joinVertexInl X.2) i)).trans ?_
    have h : ((joinVertexInl X.2).toOrderHom i).val = i.val :=
      congrArg Fin.val (joinVertexInl_apply X.2 i)
    rw [Fin.val_cast, Fin.val_natAdd, h, Fin.val_cast, Fin.val_natAdd, len_mk]
    omega

private lemma ends_zero (X : SimplexCategory × SimplexCategory) :
    ((ordinalSum.map (ends X)).toOrderHom 0).val = 0 := by
  rw [ordinalSum_map]
  exact congrArg Fin.val (tensorHomOf_apply_castAdd
    (const ⦋0⦌ (vertexJoin.obj X.1) 0) (joinVertexInr X.2) 0)

private lemma ends_one (X : SimplexCategory × SimplexCategory) :
    ((ordinalSum.map (ends X)).toOrderHom 1).val = (ordinalSum.obj (grow.obj X)).len := by
  rw [ordinalSum_map]
  have h := congrArg Fin.val (tensorHomOf_apply_natAdd
    (const ⦋0⦌ (vertexJoin.obj X.1) 0) (joinVertexInr X.2) 0)
  refine h.trans ?_
  have e : (joinVertexInr X.2).toOrderHom 0 = Fin.last (X.2.len + 1) := by
    obtain ⟨m⟩ := X.2
    rw [joinVertexInr_mk]
    rfl
  rw [Fin.val_cast, Fin.val_natAdd, e, Fin.val_last, len_ordinalSum_obj, len_grow_snd]
  exact Nat.add_right_comm _ _ _

private def pad {X : SimplexCategory × SimplexCategory} {n : SimplexCategory}
    (f : ordinalSum.obj X ⟶ n) : ordinalSum.obj (grow.obj X) ⟶ n :=
  mkHom
    { toFun := fun i ↦ if i.val = 0 then 0 else
        if h : i.val ≤ (ordinalSum.obj X).len + 1 then
          f.toOrderHom ⟨i.val - 1, by omega⟩
        else Fin.last _
      monotone' := by
        intro i j h
        simp only [Fin.le_def] at h
        dsimp only
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0]
          exact Fin.zero_le _
        rw [ite_eq_right h0, ite_eq_right (show j.val ≠ 0 by omega)]
        by_cases hj : j.val ≤ (ordinalSum.obj X).len + 1
        · rw [dite_eq_left (show i.val ≤ (ordinalSum.obj X).len + 1 by omega), dite_eq_left hj]
          exact f.toOrderHom.monotone (by rw [Fin.le_def]; dsimp; omega)
        · rw [dite_eq_right hj]
          exact Fin.le_last _ }

variable {X Y : SimplexCategory × SimplexCategory} {n : SimplexCategory}

private lemma pad_apply (f : ordinalSum.obj X ⟶ n)
    (i : Fin ((ordinalSum.obj (grow.obj X)).len + 1)) :
    (pad f).toOrderHom i = if i.val = 0 then 0 else
      if h : i.val ≤ (ordinalSum.obj X).len + 1 then
        f.toOrderHom ⟨i.val - 1, by omega⟩
      else Fin.last _ := rfl

private lemma interior_pad (f : ordinalSum.obj X ⟶ n) :
    ordinalSum.map (interior X) ≫ pad f = f := by
  ext i : 3
  rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  have h := interior_val X i
  rw [pad_apply, ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg f.toOrderHom (Fin.ext (by dsimp only; omega))

private lemma ends_pad (f : ordinalSum.obj X ⟶ n) :
    ordinalSum.map (ends X) ≫ pad f = diag n.len := by
  -- Fix the domain of the two vertices before rewriting. The sum of the singleton
  -- ordinals is ⦋1⦌ only after unfolding, and diag sends 0 and 1 to the endpoints.
  refine Hom.ext_one_left _ _ ?_ ?_
  · change (ordinalSum.map (ends X) ≫ pad f).toOrderHom 0 = 0
    rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      pad_apply, ite_eq_left (ends_zero X)]
  · change (ordinalSum.map (ends X) ≫ pad f).toOrderHom 1 = Fin.last _
    rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    have h := ends_one X
    have h' := len_grow X
    rw [pad_apply, ite_eq_right (by omega), dite_eq_right (by omega)]

private lemma pad_ext {f g : ordinalSum.obj (grow.obj X) ⟶ n}
    (hi : ordinalSum.map (interior X) ≫ f = ordinalSum.map (interior X) ≫ g)
    (he : ordinalSum.map (ends X) ≫ f = ordinalSum.map (ends X) ≫ g) : f = g := by
  ext i : 3
  have h := len_grow X
  by_cases hi₀ : i.val = 0
  · rw [show i = (ordinalSum.map (ends X)).toOrderHom 0 from
      Fin.ext (hi₀.trans (ends_zero X).symm)]
    exact congrArg (fun k ↦ Hom.toOrderHom k 0) he
  by_cases hil : i.val = (ordinalSum.obj (grow.obj X)).len
  · rw [show i = (ordinalSum.map (ends X)).toOrderHom 1 from
      Fin.ext (hil.trans (ends_one X).symm)]
    exact congrArg (fun k ↦ Hom.toOrderHom k 1) he
  let j : Fin ((ordinalSum.obj X).len + 1) := ⟨i.val - 1, by omega⟩
  rw [show i = (ordinalSum.map (interior X)).toOrderHom j from Fin.ext (by
    rw [interior_val]; dsimp [j]; omega)]
  exact congrArg (fun k ↦ Hom.toOrderHom k j) hi

private lemma map_pad (f : X ⟶ Y) (g : ordinalSum.obj Y ⟶ n) :
    ordinalSum.map (grow.map f) ≫ pad g = pad (ordinalSum.map f ≫ g) := by
  apply pad_ext
  · rw [← Category.assoc, ← Functor.map_comp, interior_map, Functor.map_comp, Category.assoc,
      interior_pad, interior_pad]
  · rw [← Category.assoc, ← Functor.map_comp, ends_map, ends_pad, ends_pad]

private def enlarge (t : SimplexCategoryᵒᵖ) :
    StructuredArrow t ordinalSum.op ⥤ StructuredArrow t ordinalSum.op where
  obj A := StructuredArrow.mk (Y := op (grow.obj A.right.unop)) (pad A.hom.unop).op
  map {A B} f := StructuredArrow.homMk (grow.map f.right.unop).op (by
    apply Quiver.Hom.unop_inj
    -- Removing the opposite reverses composition in the comma square.
    change ordinalSum.map (grow.map f.right.unop) ≫ pad A.hom.unop = pad B.hom.unop
    have h : ordinalSum.map f.right.unop ≫ A.hom.unop = B.hom.unop :=
      congrArg Quiver.Hom.unop (StructuredArrow.w f)
    rw [map_pad, h])
  map_id A := by
    apply StructuredArrow.hom_ext
    exact congrArg Quiver.Hom.op (grow.map_id A.right.unop)
  map_comp f g := by
    apply StructuredArrow.hom_ext
    exact congrArg Quiver.Hom.op (grow.map_comp g.right.unop f.right.unop)

private def forgetEnds (t : SimplexCategoryᵒᵖ) : enlarge t ⟶ 𝟭 _ where
  app A := StructuredArrow.homMk (interior A.right.unop).op
    (congrArg Quiver.Hom.op (interior_pad A.hom.unop))
  naturality _ _ f := by
    apply StructuredArrow.hom_ext
    exact congrArg Quiver.Hom.op (interior_map f.right.unop)

private def extremes (t : SimplexCategoryᵒᵖ) : StructuredArrow t ordinalSum.op :=
  StructuredArrow.mk (Y := op (⦋0⦌, ⦋0⦌)) (diag t.unop.len).op

private def keepEnds (t : SimplexCategoryᵒᵖ) :
    enlarge t ⟶ (Functor.const _).obj (extremes t) where
  app A := StructuredArrow.homMk (ends A.right.unop).op
    (congrArg Quiver.Hom.op (ends_pad A.hom.unop))
  naturality A _ f := by
    apply StructuredArrow.hom_ext
    exact (congrArg Quiver.Hom.op (ends_map f.right.unop)).trans
      (Category.comp_id (ends A.right.unop).op).symm

end ordinalSum

/-- The opposite ordinal sum functor induces a final map of nerves. -/
public theorem isFinal_nerveMap_ordinalSum_op : SSet.IsFinal (nerveMap ordinalSum.op) := by
  rw [Functor.isFinal_nerveMap_iff]
  intro t
  exact Zigzag.isWeaklyContractible_nerve
    (Zigzag.of_inv_hom (ordinalSum.forgetEnds t) (ordinalSum.keepEnds t))

/-- Opposite ordinal sum on a pair of lifted simplex categories. -/
public noncomputable def liftedOrdinalSumOp :
    AsSmall.{u} SimplexCategoryᵒᵖ × AsSmall.{u} SimplexCategoryᵒᵖ ⥤
      AsSmall.{u} SimplexCategoryᵒᵖ :=
  AsSmall.down.prod AsSmall.down ⋙ (prodOpEquiv SimplexCategory SimplexCategory).inverse ⋙
    ordinalSum.op ⋙ AsSmall.up

public lemma liftedOrdinalSumOp_def :
    liftedOrdinalSumOp.{u} =
      AsSmall.down.prod AsSmall.down ⋙ (prodOpEquiv SimplexCategory SimplexCategory).inverse ⋙
        ordinalSum.op ⋙ AsSmall.up := (rfl)

/-- The opposite ordinal sum is final on nerves in every universe. -/
public theorem isFinal_nerveMap_liftedOrdinalSumOp :
    SSet.IsFinal (nerveMap liftedOrdinalSumOp.{u}) := by
  rw [Functor.isFinal_nerveMap_iff]
  intro t
  let e := (AsSmall.equiv.{0, 0, u} (C := SimplexCategoryᵒᵖ)).symm
  let p := (e.prod e).trans (prodOpEquiv SimplexCategory SimplexCategory).symm
  -- Lift followed by descent is definitionally the identity on objects and arrows.
  let i : liftedOrdinalSumOp ⋙ e.functor ≅ p.functor ⋙ ordinalSum.op := eqToIso rfl
  let x := e.functor.obj t
  let D : StructuredArrow t liftedOrdinalSumOp ⥤ StructuredArrow x ordinalSum.op :=
    StructuredArrow.map₂ (F := p.functor) (G := e.functor) (𝟙 x) i.hom
  let E := D.asEquivalence
  let α : (D ⋙ ordinalSum.enlarge x) ⋙ E.inverse ⟶ 𝟭 _ :=
    Functor.whiskerRight (Functor.whiskerLeft D (ordinalSum.forgetEnds x)) E.inverse ≫
      E.unitIso.inv
  let β : (D ⋙ ordinalSum.enlarge x) ⋙ E.inverse ⟶
      (Functor.const _).obj (E.inverse.obj (ordinalSum.extremes x)) :=
    Functor.whiskerRight (Functor.whiskerLeft D (ordinalSum.keepEnds x)) E.inverse ≫
      (Functor.constComp _ (ordinalSum.extremes x) E.inverse).hom
  exact Zigzag.isWeaklyContractible_nerve (Zigzag.of_inv_hom α β)

end

end TauCeti.SimplexCategory
