/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.OplaxLax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Doctrinal adjunction for double categories

By the doctrinal adjunction construction for double categories (Grandis–Paré [GP04, §3.3(a)] for the
mate correspondence and the dual of [GP04, Theorem 3.6] for the construction from underlying
adjoints), given a prelax adjunction `adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor` where
`G : LaxDoubleFunctor E D` is lax, taking mates of `G.mapUnitNatTrans` and `G.mapCompNatTrans`
endows `F` with a canonical oplax double functor structure
`OplaxDoubleFunctor.ofLaxRightAdjoint G adj` such that `adj` upgrades to an oplax–lax adjunction
`OplaxLaxAdjunction.ofLaxRightAdjoint G adj`. Moreover, this oplax structure is unique
(`OplaxDoubleFunctor.eq_ofLaxRightAdjoint`).

When both inverse-mate natural transformations are invertible (`IsIso` instances on
`(mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans` and
`(mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans`), `F` upgrades to a pseudo double functor
`PseudoDoubleFunctor.ofLaxRightAdjoint G adj`
(`PseudoDoubleFunctor.exists_toOplax_eq_ofLaxRightAdjoint_iff`). Callers can install those two local
`IsIso` instances (for instance via `have : IsIso ... := ...`) using
`isIso_mateEquiv_symm_mapUnitNatTrans` or `isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit`
and `isIso_mateEquiv_symm_mapCompNatTrans` whenever `G` has invertible unit and composition
comparisons (`G.IsNormal` and invertible `G.mapComp` cells) and the corresponding adjunction units
and counits are isomorphisms.

## Main declarations

* `TauCeti.OplaxDoubleFunctor.ofLaxRightAdjoint`: canonical oplax double functor structure on the
  left adjoint of a lax double functor, characterized by `ofLaxRightAdjoint_mapUnit`,
  `ofLaxRightAdjoint_mapComp`, `ofLaxRightAdjoint_mapUnitNatTrans`, and
  `ofLaxRightAdjoint_mapCompNatTrans`.
* `TauCeti.OplaxLaxAdjunction.ofLaxRightAdjoint`: canonical oplax–lax adjunction extending `adj`.
* `TauCeti.OplaxDoubleFunctor.eq_ofLaxRightAdjoint`: uniqueness of the oplax structure on the left
  adjoint in an oplax–lax adjunction.
* `TauCeti.PseudoDoubleFunctor.ofLaxRightAdjoint` and
  `TauCeti.PseudoDoubleFunctor.exists_toOplax_eq_ofLaxRightAdjoint_iff`: upgrade to a pseudo double
  functor iff both inverse-mate natural transformations are isomorphisms (requiring those two
  `IsIso` instances in scope).
* `TauCeti.isIso_mateEquiv_symm_mapUnitNatTrans`,
  `TauCeti.isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit`, and
  `TauCeti.isIso_mateEquiv_symm_mapCompNatTrans`: criteria installing the two `IsIso` instances when
  `G` has invertible unit/composition comparisons and the relevant adjunction units and counits are
  isomorphisms.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §3.3(a), Theorem 3.6.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-! ### Extraction of globular comparisons from inverse mates -/

section Frame

private theorem mateEquiv_symm_map_eq_id {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adjA : L ⊣ R)
    {F : PrelaxDoubleFunctor D E} {G : PrelaxDoubleFunctor E D} (adj : PrelaxAdjunction F G)
    {U_A : A ⥤ LooseArrow D} {U_B : B ⥤ LooseArrow E}
    (α : R ⋙ U_A ⟶ U_B ⋙ G.mapLooseArrow)
    (P : LooseArrow E ⥤ E) (a : A) {x : D}
    (h₀ : P.obj (F.mapLooseArrow.obj (U_A.obj a)) = F.obj x)
    (h₁ : P.obj (F.mapLooseArrow.obj (U_A.obj (R.obj (L.obj a)))) = F.obj (G.obj (F.obj x)))
    (h₂ : P.obj (F.mapLooseArrow.obj (G.mapLooseArrow.obj (U_B.obj (L.obj a)))) =
      F.obj (G.obj (F.obj x)))
    (h₃ : P.obj (U_B.obj (L.obj a)) = F.obj x)
    (hu : P.map (F.mapLooseArrow.map (U_A.map (adjA.unit.app a))) ≍ F.map (adj.adj₀.unit.app x))
    (hα : P.map (F.mapLooseArrow.map (α.app (L.obj a))) ≍ 𝟙 (F.obj (G.obj (F.obj x))))
    (hε : P.map (adj.adj₁.counit.app (U_B.obj (L.obj a))) ≍ adj.adj₀.counit.app (F.obj x)) :
    P.map (((mateEquiv adjA adj.adj₁).symm α).app a) ≍ 𝟙 (F.obj x) := by
  have hu' : P.map (F.mapLooseArrow.map (U_A.map (adjA.unit.app a))) =
      eqToHom h₀ ≫ F.map (adj.adj₀.unit.app x) ≫ eqToHom h₁.symm :=
    (conj_eqToHom_iff_heq' _ _ h₀ h₁.symm).mpr hu
  have hα' : P.map (F.mapLooseArrow.map (α.app (L.obj a))) = eqToHom h₁ ≫ eqToHom h₂.symm := by
    simpa only [Category.id_comp] using (conj_eqToHom_iff_heq' _ _ h₁ h₂.symm).mpr hα
  have hε' : P.map (adj.adj₁.counit.app (U_B.obj (L.obj a))) =
      eqToHom h₂ ≫ adj.adj₀.counit.app (F.obj x) ≫ eqToHom h₃.symm :=
    (conj_eqToHom_iff_heq' _ _ h₂ h₃.symm).mpr hε
  have hcomp : P.map (((mateEquiv adjA adj.adj₁).symm α).app a) = eqToHom h₀ ≫ eqToHom h₃.symm := by
    simp only [mateEquiv_symm_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map,
      Functor.map_comp, Functor.map_id, Category.id_comp]
    rw [hu', hα', hε']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      adj.adj₀.left_triangle_components_assoc]
    have hP : P.map (𝟙 (U_B.obj (L.obj a))) = 𝟙 (P.obj (U_B.obj (L.obj a))) := P.map_id _
    simp [hP, eqToHom_trans]
  rw [hcomp, eqToHom_trans]
  exact (conj_eqToHom_iff_heq' (eqToHom (h₀.trans h₃.symm)) (𝟙 (F.obj x)) h₀ h₃.symm).mp
    (by simp)

/-- The left tight frame of the inverse mate of `G.mapUnitNatTrans` at `a` is the identity. -/
theorem mateEquiv_symm_mapUnitNatTrans_app_left_eq_id {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).left = 𝟙 (F.obj a) :=
  eq_of_heq <| mateEquiv_symm_map_eq_id adj.adj₀ adj G.mapUnitNatTrans (src E) a
    rfl rfl rfl rfl HEq.rfl
    (heq_of_eq (by simp only [src_map, PrelaxDoubleFunctor.mapLooseArrow_map,
      LaxDoubleFunctor.mapUnitNatTrans_app]; exact F.map_id _))
    (heq_of_eq (adj.adj₁_counit_app_left _))

/-- The right tight frame of the inverse mate of `G.mapUnitNatTrans` at `a` is the identity. -/
theorem mateEquiv_symm_mapUnitNatTrans_app_right_eq_id {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).right = 𝟙 (F.obj a) :=
  eq_of_heq <| mateEquiv_symm_map_eq_id adj.adj₀ adj G.mapUnitNatTrans (tgt E) a
    rfl rfl rfl rfl HEq.rfl
    (heq_of_eq (by simp only [tgt_map, PrelaxDoubleFunctor.mapLooseArrow_map,
      LaxDoubleFunctor.mapUnitNatTrans_app]; exact F.map_id _))
    (heq_of_eq (adj.adj₁_counit_app_right _))

/-- The left tight frame of the inverse mate of `G.mapCompNatTrans` at `X` is the identity. -/
theorem mateEquiv_symm_mapCompNatTrans_app_left_eq_id {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (X : LooseArrow.ComposablePair D) :
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app X).left = 𝟙 (F.obj X.left) :=
  eq_of_heq <| mateEquiv_symm_map_eq_id adj.adjPair adj G.mapCompNatTrans (src E) X
    rfl rfl rfl rfl
    (by simp only [src_map, hcompFunctor_map, PrelaxAdjunction.adjPair_unit_app]; exact HEq.rfl)
    (heq_of_eq (by simp only [src_map, PrelaxDoubleFunctor.mapLooseArrow_map,
      LaxDoubleFunctor.mapCompNatTrans_app]; exact F.map_id _))
    (heq_of_eq (adj.adj₁_counit_app_left _))

/-- The right tight frame of the inverse mate of `G.mapCompNatTrans` at `X` is the identity. -/
theorem mateEquiv_symm_mapCompNatTrans_app_right_eq_id {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (X : LooseArrow.ComposablePair D) :
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app X).right =
      𝟙 (F.obj X.right) :=
  eq_of_heq <| mateEquiv_symm_map_eq_id adj.adjPair adj G.mapCompNatTrans (tgt E) X
    rfl rfl rfl rfl
    (by simp only [tgt_map, hcompFunctor_map, PrelaxAdjunction.adjPair_unit_app]; exact HEq.rfl)
    (heq_of_eq (by simp only [tgt_map, PrelaxDoubleFunctor.mapLooseArrow_map,
      LaxDoubleFunctor.mapCompNatTrans_app]; exact F.map_id _))
    (heq_of_eq (adj.adj₁_counit_app_right _))

end Frame

section Helpers

private def symmMapUnit {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    Globular (F.mapLoose (looseId a)) (looseId (F.obj a)) :=
  (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).cell.cast
    (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a)
    (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a)

private def symmMapComp {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular (F.mapLoose (m ⊙ n)) (F.mapLoose m ⊙ F.mapLoose n) :=
  (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app ⟨a, b, c, m, n⟩).cell.cast
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj ⟨a, b, c, m, n⟩)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj ⟨a, b, c, m, n⟩)

private theorem ofLaxRightAdjoint_mapUnit_naturality {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a c : D} (f : a ⟶ c) :
    vcomp (F.mapCell (unitCell f)) (symmMapUnit G adj c) (Category.comp_id _) (Category.comp_id _) =
      vcomp (symmMapUnit G adj a) (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _) :=
  eq_of_heq <| LooseArrow.Hom.vcomp_heq_of_comp_eq
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).naturality f)
    rfl rfl HEq.rfl (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj c)
    (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj c) (Cell.cast_heq _ _ _).symm
    (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a)
    (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a)
    (Cell.cast_heq _ _ _).symm rfl rfl HEq.rfl
    (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)

private theorem ofLaxRightAdjoint_mapComp_naturality {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp (F.mapCell (hcomp α β)) (symmMapComp G adj n n')
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (symmMapComp G adj m m') (hcomp (F.mapCell α) (F.mapCell β))
        (Category.id_comp _) (Category.id_comp _) := by
  let φ : (⟨a, b, c, m, m'⟩ : LooseArrow.ComposablePair D) ⟶ ⟨a', b', c', n, n'⟩ :=
    ⟨f, g, h, α, β⟩
  exact eq_of_heq <| LooseArrow.Hom.vcomp_heq_of_comp_eq
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).naturality φ)
    rfl rfl HEq.rfl (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj ⟨a', b', c', n, n'⟩)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj ⟨a', b', c', n, n'⟩)
    (Cell.cast_heq _ _ _).symm
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj ⟨a, b, c, m, m'⟩)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj ⟨a, b, c, m, m'⟩)
    (Cell.cast_heq _ _ _).symm
    rfl rfl HEq.rfl
    (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)

private theorem adjPair_unit_comp_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (P : LooseArrow.ComposablePair D)
    {m₁ : Loose (F.obj P.left) (F.obj P.mid)} {m₂ : Loose (F.obj P.mid) (F.obj P.right)}
    (c₁ : Globular (F.mapLoose P.fstLoose) m₁) (c₂ : Globular (F.mapLoose P.sndLoose) m₂)
    {n₁ : Loose (G.obj (F.obj P.left)) (G.obj (F.obj P.mid))}
    {n₂ : Loose (G.obj (F.obj P.mid)) (G.obj (F.obj P.right))}
    (η : P ⟶ ⟨G.obj (F.obj P.left), G.obj (F.obj P.mid), G.obj (F.obj P.right), n₁, n₂⟩)
    (d₁ : Globular n₁ (G.mapLoose m₁)) (d₂ : Globular n₂ (G.mapLoose m₂))
    (hl : η.left = adj.unit.app P.left) (hm : η.mid = adj.unit.app P.mid)
    (hr : η.right = adj.unit.app P.right)
    (hfst : vcomp (adj.unit.appLoose P.fstLoose) (G.mapCell c₁) rfl rfl ≍
      vcomp η.fstCell d₁ rfl rfl)
    (hsnd : vcomp (adj.unit.appLoose P.sndLoose) (G.mapCell c₂) rfl rfl ≍
      vcomp η.sndCell d₂ rfl rfl) :
    adj.adjPair.unit.app P ≫ G.mapComposablePair.map (⟨𝟙 _, 𝟙 _, 𝟙 _, c₁, c₂⟩ :
        F.mapComposablePair.obj P ⟶ ⟨F.obj P.left, F.obj P.mid, F.obj P.right, m₁, m₂⟩) =
      η ≫ ⟨𝟙 (G.obj (F.obj P.left)), 𝟙 (G.obj (F.obj P.mid)), 𝟙 (G.obj (F.obj P.right)),
        d₁, d₂⟩ := by
  have h₀ {a : D} {f g : a ⟶ G.obj (F.obj a)} (hfg : f = g) :
      f ≫ G.map (𝟙 (F.obj a)) = g ≫ 𝟙 (G.obj (F.obj a)) := by
    rw [hfg, G.map_id, Category.comp_id]
  refine LooseArrow.ComposablePair.Hom.ext' ?_ ?_ ?_ ?_ ?_
  · rw [LooseArrow.ComposablePair.comp_left, LooseArrow.ComposablePair.comp_left,
      PrelaxAdjunction.adjPair_unit_app, PrelaxDoubleFunctor.mapComposablePair_map]
    exact h₀ hl.symm
  · rw [LooseArrow.ComposablePair.comp_mid, LooseArrow.ComposablePair.comp_mid,
      PrelaxAdjunction.adjPair_unit_app, PrelaxDoubleFunctor.mapComposablePair_map]
    exact h₀ hm.symm
  · rw [LooseArrow.ComposablePair.comp_right, LooseArrow.ComposablePair.comp_right,
      PrelaxAdjunction.adjPair_unit_app, PrelaxDoubleFunctor.mapComposablePair_map]
    exact h₀ hr.symm
  · rw [LooseArrow.ComposablePair.comp_fstCell, PrelaxAdjunction.adjPair_unit_app,
      PrelaxDoubleFunctor.mapComposablePair_map]
    exact hfst
  · rw [LooseArrow.ComposablePair.comp_sndCell, PrelaxAdjunction.adjPair_unit_app,
      PrelaxDoubleFunctor.mapComposablePair_map]
    exact hsnd

private theorem vcomp_unit_mapCell_id_heq {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) {a b : D} {m : Loose a b}
    {f : a ⟶ G.obj (F.obj a)} {g : b ⟶ G.obj (F.obj b)}
    {γ : Cell m (G.mapLoose (F.mapLoose m)) f g}
    (hl : f = adj.unit.app a) (hr : g = adj.unit.app b) (hc : γ ≍ adj.unit.appLoose m) :
    vcomp (adj.unit.appLoose m) (G.mapCell (cellId (F.mapLoose m))) rfl rfl ≍
      vcomp γ (cellId (G.mapLoose (F.mapLoose m))) rfl rfl :=
  PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl hl.symm hr.symm
    (G.map_id _) (G.map_id _) hc.symm
    ((heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_id _)).trans (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl

private theorem vcomp_unit_symmMapUnit_heq {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D)
    {f : a ⟶ G.obj (F.obj a)} (hf : f = adj.unit.app a) :
    vcomp (adj.unit.appLoose (looseId a)) (G.mapCell (symmMapUnit G adj a)) rfl rfl ≍
      vcomp (unitCell f) (G.mapUnit (F.obj a)) rfl rfl := by
  have hm := unit_mateEquiv_symm adj.adj₀ adj.adj₁ G.mapUnitNatTrans a
  dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
    unit_obj] at hm
  rw [unit_map, LaxDoubleFunctor.mapUnitNatTrans_app] at hm
  refine LooseArrow.Hom.vcomp_heq_of_comp_eq hm.symm (adj.adj₁_unit_app_left _)
    (adj.adj₁_unit_app_right _)
    (Cell.cast_heq _ _ _).symm
    (congrArg G.map (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a))
    (congrArg G.map (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a))
    ((Cell.cast_heq _ _ _).symm.trans (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm))
    hf.symm hf.symm (congr_arg_heq unitCell hf.symm) rfl rfl HEq.rfl rfl rfl rfl rfl

private theorem vcomp_unit_symmMapComp_heq {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (adj.unit.appLoose (m ⊙ n)) (G.mapCell (symmMapComp G adj m n)) rfl rfl ≍
      vcomp (hcomp (adj.unit.appLoose m) (adj.unit.appLoose n))
        (G.mapComp (F.mapLoose m) (F.mapLoose n)) rfl rfl := by
  let P : LooseArrow.ComposablePair D := ⟨a, b, c, m, n⟩
  have hm := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans P
  dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
    hcompFunctor_obj] at hm
  rw [PrelaxAdjunction.adjPair_unit_app, hcompFunctor_map,
    LaxDoubleFunctor.mapCompNatTrans_app] at hm
  refine LooseArrow.Hom.vcomp_heq_of_comp_eq hm.symm (adj.adj₁_unit_app_left _)
    (adj.adj₁_unit_app_right _)
    (Cell.cast_heq _ _ _).symm
    (congrArg G.map (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj P))
    (congrArg G.map (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj P))
    ((Cell.cast_heq _ _ _).symm.trans (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm))
    rfl rfl HEq.rfl rfl rfl HEq.rfl rfl rfl rfl rfl

private theorem leftUnitor_unit_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (X : LooseArrow D) :
    let φ : (F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ⟶
        (leftUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapUnit G adj X.src, cellId (F.mapLoose X.loose)⟩
    adj.adjPair.unit.app ((leftUnitorPair D).obj X) ≫ G.mapComposablePair.map φ =
      (leftUnitorPair D).map (adj.adj₁.unit.app X) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapUnit (F.obj X.src), cellId (G.mapLoose (F.mapLoose X.loose))⟩ :
          (leftUnitorPair D).obj ((F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ⟶
            G.mapComposablePair.obj ((leftUnitorPair E).obj (F.mapLooseArrow.obj X))) :=
  adjPair_unit_comp_factor G adj ((leftUnitorPair D).obj X)
    (symmMapUnit G adj X.src) (cellId (F.mapLoose X.loose))
    ((leftUnitorPair D).map (adj.adj₁.unit.app X))
    (G.mapUnit (F.obj X.src)) (cellId (G.mapLoose (F.mapLoose X.loose)))
    (adj.adj₁_unit_app_left X) (adj.adj₁_unit_app_left X) (adj.adj₁_unit_app_right X)
    (vcomp_unit_symmMapUnit_heq G adj X.src (adj.adj₁_unit_app_left X))
    (vcomp_unit_mapCell_id_heq G adj (adj.adj₁_unit_app_left X) (adj.adj₁_unit_app_right X)
      (Cell.cast_heq (adj.adj₁.unit.app X).cell _ _).symm)

private theorem rightUnitor_unit_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (X : LooseArrow D) :
    let φ : (F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ⟶
        (rightUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose X.loose), symmMapUnit G adj X.tgt⟩
    adj.adjPair.unit.app ((rightUnitorPair D).obj X) ≫ G.mapComposablePair.map φ =
      (rightUnitorPair D).map (adj.adj₁.unit.app X) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose X.loose)), G.mapUnit (F.obj X.tgt)⟩ :
          (rightUnitorPair D).obj ((F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ⟶
            G.mapComposablePair.obj ((rightUnitorPair E).obj (F.mapLooseArrow.obj X))) :=
  adjPair_unit_comp_factor G adj ((rightUnitorPair D).obj X)
    (cellId (F.mapLoose X.loose)) (symmMapUnit G adj X.tgt)
    ((rightUnitorPair D).map (adj.adj₁.unit.app X))
    (cellId (G.mapLoose (F.mapLoose X.loose))) (G.mapUnit (F.obj X.tgt))
    (adj.adj₁_unit_app_left X) (adj.adj₁_unit_app_right X) (adj.adj₁_unit_app_right X)
    (vcomp_unit_mapCell_id_heq G adj (adj.adj₁_unit_app_left X) (adj.adj₁_unit_app_right X)
      (Cell.cast_heq (adj.adj₁.unit.app X).cell _ _).symm)
    (vcomp_unit_symmMapUnit_heq G adj X.tgt (adj.adj₁_unit_app_right X))

private theorem unit_comp_map_symmMapComp_comp_hcomp {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {P : LooseArrow.ComposablePair D} {Q : LooseArrow.ComposablePair E}
    (φ : F.mapComposablePair.obj P ⟶ Q) :
    adj.adj₁.unit.app ((hcompFunctor D).obj P) ≫
        G.mapLooseArrow.map (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app P) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φ) =
      (hcompFunctor D).map (adj.adjPair.unit.app P ≫ G.mapComposablePair.map φ) ≫
        G.mapCompNatTrans.app Q := by
  have hmu := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans P
  have hnat := G.mapCompNatTrans.naturality φ
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hmu hnat
  rw [← reassoc_of% hmu, ← hnat, ← Functor.map_comp_assoc]

private theorem ofLaxRightAdjoint_unitor_hom {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (UD : LooseArrow D ⥤ LooseArrow.ComposablePair D)
    (UE : LooseArrow E ⥤ LooseArrow.ComposablePair E)
    (uD : UD ⋙ hcompFunctor D ≅ 𝟭 (LooseArrow D))
    (uE : UE ⋙ hcompFunctor E ≅ 𝟭 (LooseArrow E))
    (X : LooseArrow D)
    (φ : F.mapComposablePair.obj (UD.obj X) ⟶ UE.obj (F.mapLooseArrow.obj X))
    (ψ : UD.obj ((F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ⟶
      G.mapComposablePair.obj (UE.obj (F.mapLooseArrow.obj X)))
    (hfactor : adj.adjPair.unit.app (UD.obj X) ≫ G.mapComposablePair.map φ =
      UD.map (adj.adj₁.unit.app X) ≫ ψ)
    (hlax : (hcompFunctor D).map ψ ≫
        G.mapCompNatTrans.app (UE.obj (F.mapLooseArrow.obj X)) ≫
        G.mapLooseArrow.map (uE.hom.app (F.mapLooseArrow.obj X)) =
      uD.hom.app (G.mapLooseArrow.obj (F.mapLooseArrow.obj X))) :
    ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app (UD.obj X) ≫
        (hcompFunctor E).map φ ≫ uE.hom.app (F.mapLooseArrow.obj X) =
      F.mapLooseArrow.map (uD.hom.app X) := by
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  apply (adj.adj₁.homEquiv ((UD ⋙ hcompFunctor D).obj X) (F.mapLooseArrow.obj X)).injective
  calc
    (adj.adj₁.homEquiv _ _) (μ.app (UD.obj X) ≫ (hcompFunctor E).map φ ≫
        uE.hom.app (F.mapLooseArrow.obj X))
      = adj.adj₁.unit.app ((hcompFunctor D).obj (UD.obj X)) ≫
          G.mapLooseArrow.map (μ.app (UD.obj X)) ≫
          G.mapLooseArrow.map ((hcompFunctor E).map φ) ≫
          G.mapLooseArrow.map (uE.hom.app (F.mapLooseArrow.obj X)) := by
        simp only [Adjunction.homEquiv_unit, Functor.comp_obj, Functor.map_comp]
    _ = (hcompFunctor D).map (adj.adjPair.unit.app (UD.obj X) ≫ G.mapComposablePair.map φ) ≫
          G.mapCompNatTrans.app (UE.obj (F.mapLooseArrow.obj X)) ≫
          G.mapLooseArrow.map (uE.hom.app (F.mapLooseArrow.obj X)) := by
        rw [← reassoc_of% (unit_comp_map_symmMapComp_comp_hcomp G adj φ)]
    _ = (hcompFunctor D).map (UD.map (adj.adj₁.unit.app X)) ≫ (hcompFunctor D).map ψ ≫
          G.mapCompNatTrans.app (UE.obj (F.mapLooseArrow.obj X)) ≫
          G.mapLooseArrow.map (uE.hom.app (F.mapLooseArrow.obj X)) := by
        rw [hfactor, Functor.map_comp_assoc]
    _ = (hcompFunctor D).map (UD.map (adj.adj₁.unit.app X)) ≫
          uD.hom.app (G.mapLooseArrow.obj (F.mapLooseArrow.obj X)) := by
        rw [hlax]
    _ = (adj.adj₁.homEquiv _ _) (F.mapLooseArrow.map (uD.hom.app X)) := by
        simp only [Adjunction.homEquiv_unit, Functor.comp_obj]
        exact (uD.hom.naturality (adj.adj₁.unit.app X)).trans
          (adj.adj₁.unit.naturality (uD.hom.app X))

private theorem ofLaxRightAdjoint_mapUnit_left {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b : D} (m : Loose a b) :
    Globular.comp (symmMapComp G adj (looseId a) m)
        (Globular.comp (Globular.whiskerRight (symmMapUnit G adj a) (F.mapLoose m))
          (leftUnitor (F.mapLoose m))) =
      F.mapGlobular (leftUnitor m) := by
  let X : LooseArrow D := ⟨a, b, m⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φ : (F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ⟶
      (leftUnitorPair E).obj (F.mapLooseArrow.obj X) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapUnit G adj a, cellId (F.mapLoose m)⟩
  have hhom := ofLaxRightAdjoint_unitor_hom G adj (leftUnitorPair D) (leftUnitorPair E)
    (leftUnitorNatIso D) (leftUnitorNatIso E) X φ _ (leftUnitor_unit_factor G adj X)
    (G.mapUnit_left_hom (F.mapLooseArrow.obj X))
  have hL := LooseArrow.Hom.comp_comp_cell_heq
    (symmMapComp G adj (looseId a) m)
    (Globular.whiskerRight (symmMapUnit G adj a) (F.mapLoose m))
    (leftUnitor (F.mapLoose m))
    (μ.app ((leftUnitorPair D).obj X)) ((hcompFunctor E).map φ)
    ((leftUnitorNatIso E).hom.app (F.mapLooseArrow.obj X))
    (Cell.cast_heq _ _ _).symm (by rw [hcompFunctor_map, Globular.whiskerRight_def]; rfl)
    (by rw [leftUnitorNatIso_hom_app]; rfl)
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj _)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj _)
    rfl rfl (by rw [leftUnitorNatIso_hom_app]; rfl) (by rw [leftUnitorNatIso_hom_app]; rfl)
  have hR : (F.mapLooseArrow.map ((leftUnitorNatIso D).hom.app X)).cell ≍
      F.mapGlobular (leftUnitor m) := by
    rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]
    exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell hhom).trans hR))

private theorem ofLaxRightAdjoint_mapUnit_right {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b : D} (m : Loose a b) :
    Globular.comp (symmMapComp G adj m (looseId b))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (symmMapUnit G adj b))
          (rightUnitor (F.mapLoose m))) =
      F.mapGlobular (rightUnitor m) := by
  let X : LooseArrow D := ⟨a, b, m⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φ : (F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ⟶
      (rightUnitorPair E).obj (F.mapLooseArrow.obj X) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose m), symmMapUnit G adj b⟩
  have hhom := ofLaxRightAdjoint_unitor_hom G adj (rightUnitorPair D) (rightUnitorPair E)
    (rightUnitorNatIso D) (rightUnitorNatIso E) X φ _ (rightUnitor_unit_factor G adj X)
    (G.mapUnit_right_hom (F.mapLooseArrow.obj X))
  have hL := LooseArrow.Hom.comp_comp_cell_heq
    (symmMapComp G adj m (looseId b))
    (Globular.whiskerLeft (F.mapLoose m) (symmMapUnit G adj b))
    (rightUnitor (F.mapLoose m))
    (μ.app ((rightUnitorPair D).obj X)) ((hcompFunctor E).map φ)
    ((rightUnitorNatIso E).hom.app (F.mapLooseArrow.obj X))
    (Cell.cast_heq _ _ _).symm (by rw [hcompFunctor_map, Globular.whiskerLeft_def]; rfl)
    (by rw [rightUnitorNatIso_hom_app]; rfl)
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj _)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj _)
    rfl rfl (by rw [rightUnitorNatIso_hom_app]; rfl) (by rw [rightUnitorNatIso_hom_app]; rfl)
  have hR : (F.mapLooseArrow.map ((rightUnitorNatIso D).hom.app X)).cell ≍
      F.mapGlobular (rightUnitor m) := by
    rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]
    exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell hhom).trans hR))

private theorem pairRight_comp_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (T : LooseArrow.ComposableTriple D) :
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    adj.adjPair.unit.app ((pairRight D).obj T) ≫ G.mapComposablePair.map φR =
      (pairRight D).map (adj.adjTriple.unit.app T) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose T.fstLoose)),
          G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose)⟩ :
          (pairRight D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairRight E).obj (F.mapComposableTriple.obj T))) :=
  adjPair_unit_comp_factor G adj ((pairRight D).obj T)
    (cellId (F.mapLoose T.fstLoose)) (symmMapComp G adj T.sndLoose T.thdLoose)
    ((pairRight D).map (adj.adjTriple.unit.app T))
    (cellId (G.mapLoose (F.mapLoose T.fstLoose)))
    (G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose))
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]
        exact vcomp_unit_mapCell_id_heq G adj rfl rfl HEq.rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]
        exact vcomp_unit_symmMapComp_heq G adj T.sndLoose T.thdLoose)

private theorem pairLeft_comp_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (T : LooseArrow.ComposableTriple D) :
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    adj.adjPair.unit.app ((pairLeft D).obj T) ≫ G.mapComposablePair.map φL =
      (pairLeft D).map (adj.adjTriple.unit.app T) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapComp (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose),
          cellId (G.mapLoose (F.mapLoose T.thdLoose))⟩ :
          (pairLeft D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairLeft E).obj (F.mapComposableTriple.obj T))) :=
  adjPair_unit_comp_factor G adj ((pairLeft D).obj T)
    (symmMapComp G adj T.fstLoose T.sndLoose) (cellId (F.mapLoose T.thdLoose))
    ((pairLeft D).map (adj.adjTriple.unit.app T))
    (G.mapComp (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose))
    (cellId (G.mapLoose (F.mapLoose T.thdLoose)))
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]; rfl)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]
        exact vcomp_unit_symmMapComp_heq G adj T.fstLoose T.sndLoose)
    (by rw [PrelaxAdjunction.adjTriple_unit_app]
        exact vcomp_unit_mapCell_id_heq G adj rfl rfl HEq.rfl)

private theorem ofLaxRightAdjoint_mapComp_assoc_hom_L {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    adj.adj₁.unit.app ((hcompFunctor D).obj ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map (F.mapLooseArrow.map ((associatorNatIso D).hom.app T)) ≫
        G.mapLooseArrow.map (μ.app ((pairRight D).obj T)) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φR) =
      (hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫
        (associatorNatIso D).hom.app (G.mapComposableTriple.obj (F.mapComposableTriple.obj T)) ≫
        (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose T.fstLoose)),
          G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose)⟩ :
          (pairRight D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairRight E).obj (F.mapComposableTriple.obj T))) ≫
        G.mapCompNatTrans.app ((pairRight E).obj (F.mapComposableTriple.obj T)) := by
  intro μ φR
  have hnatA := adj.adj₁.unit.naturality ((associatorNatIso D).hom.app T)
  have hnatAssoc := (associatorNatIso D).hom.naturality (adj.adjTriple.unit.app T)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
    at hnatA hnatAssoc
  calc
    adj.adj₁.unit.app ((hcompFunctor D).obj ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map (F.mapLooseArrow.map ((associatorNatIso D).hom.app T)) ≫
        G.mapLooseArrow.map (μ.app ((pairRight D).obj T)) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φR)
      = (associatorNatIso D).hom.app T ≫
          adj.adj₁.unit.app ((hcompFunctor D).obj ((pairRight D).obj T)) ≫
          G.mapLooseArrow.map (μ.app ((pairRight D).obj T)) ≫
          G.mapLooseArrow.map ((hcompFunctor E).map φR) := by
        rw [← reassoc_of% hnatA]
    _ = (associatorNatIso D).hom.app T ≫
          (hcompFunctor D).map ((pairRight D).map (adj.adjTriple.unit.app T)) ≫
          (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose T.fstLoose)),
            G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose)⟩ :
            (pairRight D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
              G.mapComposablePair.obj ((pairRight E).obj (F.mapComposableTriple.obj T))) ≫
          G.mapCompNatTrans.app ((pairRight E).obj (F.mapComposableTriple.obj T)) := by
        rw [unit_comp_map_symmMapComp_comp_hcomp G adj φR, pairRight_comp_factor G adj T,
          Functor.map_comp_assoc]
    _ = _ := by
        rw [← reassoc_of% hnatAssoc]

private theorem ofLaxRightAdjoint_mapComp_assoc_hom_R {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    adj.adj₁.unit.app ((hcompFunctor D).obj ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map (μ.app ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φL) ≫
        G.mapLooseArrow.map ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T)) =
      (hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫
        (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _,
          G.mapComp (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose),
          cellId (G.mapLoose (F.mapLoose T.thdLoose))⟩ :
          (pairLeft D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairLeft E).obj (F.mapComposableTriple.obj T))) ≫
        G.mapCompNatTrans.app ((pairLeft E).obj (F.mapComposableTriple.obj T)) ≫
        G.mapLooseArrow.map ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T)) := by
  intro μ φL
  rw [reassoc_of% (unit_comp_map_symmMapComp_comp_hcomp G adj φL),
    pairLeft_comp_factor G adj T, Functor.map_comp_assoc]

private theorem ofLaxRightAdjoint_mapComp_assoc_hom {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    F.mapLooseArrow.map ((associatorNatIso D).hom.app T) ≫
        μ.app ((pairRight D).obj T) ≫ (hcompFunctor E).map φR =
      μ.app ((pairLeft D).obj T) ≫ (hcompFunctor E).map φL ≫
        (associatorNatIso E).hom.app (F.mapComposableTriple.obj T) := by
  intro μ φR φL
  apply (adj.adj₁.homEquiv ((pairLeft D ⋙ hcompFunctor D).obj T)
    ((F.mapComposableTriple ⋙ pairRight E ⋙ hcompFunctor E).obj T)).injective
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, G.mapLooseArrow.map_comp]
  exact (ofLaxRightAdjoint_mapComp_assoc_hom_L G adj T).trans
    ((congrArg ((hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫ ·)
      (G.mapComp_assoc_hom (F.mapComposableTriple.obj T))).trans
      (ofLaxRightAdjoint_mapComp_assoc_hom_R G adj T).symm)

private theorem ofLaxRightAdjoint_mapComp_assoc {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp (F.mapGlobular (associator m n p))
        (Globular.comp (symmMapComp G adj m (n ⊙ p))
          (Globular.whiskerLeft (F.mapLoose m) (symmMapComp G adj n p))) =
      Globular.comp (symmMapComp G adj (m ⊙ n) p)
        (Globular.comp (Globular.whiskerRight (symmMapComp G adj m n) (F.mapLoose p))
          (associator (F.mapLoose m) (F.mapLoose n) (F.mapLoose p))) := by
  let T : LooseArrow.ComposableTriple D := ⟨a, b, c, d, m, n, p⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
      (pairRight E).obj (F.mapComposableTriple.obj T) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose m), symmMapComp G adj n p⟩
  let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
      (pairLeft E).obj (F.mapComposableTriple.obj T) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj m n, cellId (F.mapLoose p)⟩
  have hL := LooseArrow.Hom.comp_comp_cell_heq
    (F.mapGlobular (associator m n p)) (symmMapComp G adj m (n ⊙ p))
    (Globular.whiskerLeft (F.mapLoose m) (symmMapComp G adj n p))
    (F.mapLooseArrow.map ((associatorNatIso D).hom.app T))
    (μ.app ((pairRight D).obj T)) ((hcompFunctor E).map φR)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]
        exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _))
    (Cell.cast_heq _ _ _).symm (by rw [hcompFunctor_map, Globular.whiskerLeft_def]; rfl)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id a)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id d)
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj _)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj _) rfl rfl
  have hR := LooseArrow.Hom.comp_comp_cell_heq
    (symmMapComp G adj (m ⊙ n) p)
    (Globular.whiskerRight (symmMapComp G adj m n) (F.mapLoose p))
    (associator (F.mapLoose m) (F.mapLoose n) (F.mapLoose p))
    (μ.app ((pairLeft D).obj T)) ((hcompFunctor E).map φL)
    ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T))
    (Cell.cast_heq _ _ _).symm (by rw [hcompFunctor_map, Globular.whiskerRight_def]; rfl)
    (by rw [associatorNatIso_hom_app]; rfl)
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj _)
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj _)
    rfl rfl (by rw [associatorNatIso_hom_app]; rfl) (by rw [associatorNatIso_hom_app]; rfl)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell
    (ofLaxRightAdjoint_mapComp_assoc_hom G adj T)).trans hR))

end Helpers

/-! ### Doctrinal construction and uniqueness -/

/-- By doctrinal adjunction, a prelax left adjoint to a lax double functor `G` inherits a
canonical oplax double functor structure whose comparison cells are the inverse mates of `G`'s
lax comparisons. -/
-- Exposed so `toPrelaxDoubleFunctor`, `obj`, and `mapLoose` reduce in the dependent types of
-- `ofLaxRightAdjoint_mapUnit`, `ofLaxRightAdjoint_mapComp`, `ofLaxRightAdjoint_mapUnitNatTrans`,
-- `ofLaxRightAdjoint_mapCompNatTrans`, and
-- `OplaxLaxAdjunction.ofLaxRightAdjoint_toPrelaxAdjunction`.
@[expose] def OplaxDoubleFunctor.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    OplaxDoubleFunctor D E where
  __ := F
  -- Inline the casts from `symmMapUnit`/`symmMapComp` because Lean 4's module system rejects
  -- private definitions inside `@[expose]` bodies, while exposing helpers would duplicate
  -- `.mapUnit`/`.mapComp`.
  mapUnit a := (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).cell.cast
    (by exact mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a)
    (by exact mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a)
  mapComp m n := (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app
    ⟨_, _, _, m, n⟩).cell.cast
      (by exact mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj ⟨_, _, _, m, n⟩)
      (by exact mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj ⟨_, _, _, m, n⟩)
  mapUnit_naturality f := by exact ofLaxRightAdjoint_mapUnit_naturality G adj f
  mapComp_naturality α β := by exact ofLaxRightAdjoint_mapComp_naturality G adj α β
  mapComp_assoc m n p := by exact ofLaxRightAdjoint_mapComp_assoc G adj m n p
  mapUnit_left m := by exact ofLaxRightAdjoint_mapUnit_left G adj m
  mapUnit_right m := by exact ofLaxRightAdjoint_mapUnit_right G adj m

@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).toPrelaxDoubleFunctor = F := (rfl)

/-- The unit comparison cell of `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` at `a` is the
inverse mate of `G.mapUnitNatTrans` at `a`, cast along the identity tight frames. -/
@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnit {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapUnit a =
      (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).cell.cast
        (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a)
        (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a) :=
  (rfl)

/-- The composition comparison cell of `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` on `(m, n)` is
the inverse mate of `G.mapCompNatTrans` at `⟨a, b, c, m, n⟩`, cast along the identity tight
frames. -/
@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapComp {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapComp m n =
      (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app ⟨a, b, c, m, n⟩).cell.cast
        (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj ⟨a, b, c, m, n⟩)
        (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj ⟨a, b, c, m, n⟩) :=
  (rfl)

/-- The bundled unit comparison natural transformation of
`OplaxDoubleFunctor.ofLaxRightAdjoint G adj` equals the inverse mate
`(mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans`. -/
@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapUnitNatTrans =
      (mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans := by
  apply NatTrans.ext
  funext a
  rw [OplaxDoubleFunctor.mapUnitNatTrans_app]
  refine LooseArrow.Hom.ext'
    (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id G adj a).symm
    (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id G adj a).symm ?_
  rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnit]
  exact Cell.cast_heq _ _ _

/-- The bundled composition comparison natural transformation of
`OplaxDoubleFunctor.ofLaxRightAdjoint G adj` equals the inverse mate
`(mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans`. -/
@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapCompNatTrans =
      (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans := by
  apply NatTrans.ext
  funext X
  rw [OplaxDoubleFunctor.mapCompNatTrans_app]
  refine LooseArrow.Hom.ext'
    (mateEquiv_symm_mapCompNatTrans_app_left_eq_id G adj X).symm
    (mateEquiv_symm_mapCompNatTrans_app_right_eq_id G adj X).symm ?_
  rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapComp]
  exact Cell.cast_heq _ _ _

/-- The canonical oplax–lax adjunction witnessing `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` as
left adjoint to `G`. -/
def OplaxLaxAdjunction.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    OplaxLaxAdjunction (OplaxDoubleFunctor.ofLaxRightAdjoint G adj) G where
  toPrelaxAdjunction := adj
  mateEquiv_mapUnitNatTrans := by
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans]
    exact (mateEquiv adj.adj₀ adj.adj₁).apply_symm_apply G.mapUnitNatTrans
  mateEquiv_mapCompNatTrans := by
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans]
    exact (mateEquiv adj.adjPair adj.adj₁).apply_symm_apply G.mapCompNatTrans

@[simp]
theorem OplaxLaxAdjunction.ofLaxRightAdjoint_toPrelaxAdjunction {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxLaxAdjunction.ofLaxRightAdjoint G adj).toPrelaxAdjunction = adj := (rfl)

/-- The oplax structure on the left adjoint of an oplax–lax adjunction is uniquely determined by
the lax structure on the right adjoint and the underlying prelax adjunction. -/
theorem OplaxDoubleFunctor.eq_ofLaxRightAdjoint {F : OplaxDoubleFunctor D E}
    {G : LaxDoubleFunctor E D} (adj : OplaxLaxAdjunction F G) :
    F = OplaxDoubleFunctor.ofLaxRightAdjoint G adj.toPrelaxAdjunction := by
  refine OplaxDoubleFunctor.hext rfl ?_ ?_
  · intro a
    have hcell := congr_arg_heq
      (fun τ : (unit D ⋙ F.mapLooseArrow ⟶ F.toFunctor ⋙ unit E) => (τ.app a).cell)
      adj.mateEquiv_symm_mapUnitNatTrans.symm
    rw [OplaxDoubleFunctor.mapUnitNatTrans_app] at hcell
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnit]
    exact hcell.trans (Cell.cast_heq _ _ _).symm
  · intro a b c m n
    have hcell := congr_arg_heq
      (fun τ : (hcompFunctor D ⋙ F.mapLooseArrow ⟶ F.mapComposablePair ⋙ hcompFunctor E) =>
        (τ.app ⟨a, b, c, m, n⟩).cell)
      adj.mateEquiv_symm_mapCompNatTrans.symm
    rw [OplaxDoubleFunctor.mapCompNatTrans_app] at hcell
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapComp]
    exact hcell.trans (Cell.cast_heq _ _ _).symm

/-! ### Invertibility criteria and pseudo left adjoints -/

/-- The doctrinal oplax functor `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` is normal iff the
inverse mate of `G.mapUnitNatTrans` is an isomorphism. -/
theorem OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).IsNormal ↔
      IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) := by
  rw [← OplaxDoubleFunctor.isIso_mapUnitNatTrans_iff,
    OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans]
  exact Iff.rfl

/-- Every composition comparison cell of `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` is
invertible iff the inverse mate of `G.mapCompNatTrans` is an isomorphism. -/
theorem OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (∀ {a b c : D} (m : Loose a b) (n : Loose b c),
        IsIsoCell ((OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapComp m n)) ↔
      IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans) := by
  rw [← OplaxDoubleFunctor.isIso_mapCompNatTrans_iff,
    OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans]
  exact Iff.rfl

/-- Given `IsIso` instances for the inverse mates of `G.mapUnitNatTrans` and `G.mapCompNatTrans`,
upgrade a prelax left adjoint `F` to a pseudo double functor
`PseudoDoubleFunctor.ofLaxRightAdjoint G adj`. Callers can install those two local `IsIso`
instances using `isIso_mateEquiv_symm_mapUnitNatTrans` /
`isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit` and
`isIso_mateEquiv_symm_mapCompNatTrans`. -/
noncomputable def PseudoDoubleFunctor.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    PseudoDoubleFunctor D E :=
  @PseudoDoubleFunctor.ofOplax _ _ _ _ _ _ (OplaxDoubleFunctor.ofLaxRightAdjoint G adj)
    ((OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff G adj).mpr hUnit)
    ((OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff G adj).mpr hComp)

@[simp]
theorem PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    (PseudoDoubleFunctor.ofLaxRightAdjoint G adj).toPrelaxDoubleFunctor = F := (rfl)

@[simp]
theorem PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    (PseudoDoubleFunctor.ofLaxRightAdjoint G adj).toOplax =
      OplaxDoubleFunctor.ofLaxRightAdjoint G adj :=
  @PseudoDoubleFunctor.toOplax_ofOplax _ _ _ _ _ _ (OplaxDoubleFunctor.ofLaxRightAdjoint G adj)
    ((OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff G adj).mpr hUnit)
    ((OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff G adj).mpr hComp)

/-- The doctrinal oplax left adjoint `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` lifts to a
pseudo double functor iff both inverse-mate comparison natural transformations are
isomorphisms. -/
theorem PseudoDoubleFunctor.exists_toOplax_eq_ofLaxRightAdjoint_iff
    {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (∃ Fp : PseudoDoubleFunctor D E,
        Fp.toOplax = OplaxDoubleFunctor.ofLaxRightAdjoint G adj) ↔
      IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) ∧
        IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans) := by
  constructor
  · rintro ⟨Fp, hFp⟩
    exact ⟨(OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff G adj).mp
        (by rw [← hFp]; infer_instance),
      (OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff G adj).mp
        (fun m n => by rw [← hFp]; infer_instance)⟩
  · rintro ⟨hUnit, hComp⟩
    exact ⟨PseudoDoubleFunctor.ofLaxRightAdjoint G adj,
      PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax G adj⟩

/-! ### Automatic invertibility for invertible comparisons of `G` and equivalences -/

section IsIso

/-- When `adj₀.unit` and `adj₁.counit` are isomorphisms and `G` is normal, the inverse mate
giving the unit comparison of `OplaxDoubleFunctor.ofLaxRightAdjoint` is an isomorphism. -/
theorem isIso_mateEquiv_symm_mapUnitNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso adj.adj₀.unit] [IsIso adj.adj₁.counit] [G.IsNormal] :
    IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) :=
  have : IsIso G.mapUnitNatTrans := G.isIso_mapUnitNatTrans_iff.mpr inferInstance
  Adjunction.isIso_mateEquiv_symm adj.adj₀ adj.adj₁ G.mapUnitNatTrans

/-- When `adj₁.unit` and `adj₁.counit` are isomorphisms and `G` is normal, the inverse mate
giving the unit comparison of `OplaxDoubleFunctor.ofLaxRightAdjoint` is an isomorphism
(deriving invertibility of `adj₀.unit` from `adj₁.unit`). -/
theorem isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso adj.adj₁.unit] [IsIso adj.adj₁.counit] [G.IsNormal] :
    IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) :=
  have : IsIso adj.adj₀.unit := adj.isIso_adj₀_unit_of_isIso_adj₁_unit
  isIso_mateEquiv_symm_mapUnitNatTrans G adj

/-- When `adj₁.unit` and `adj₁.counit` are isomorphisms and `G.mapComp` cells are invertible, the
inverse mate giving the composition comparison of `OplaxDoubleFunctor.ofLaxRightAdjoint` is an
isomorphism. -/
theorem isIso_mateEquiv_symm_mapCompNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso adj.adj₁.unit] [IsIso adj.adj₁.counit]
    [hG : ∀ {a b c : E} (m : Loose a b) (n : Loose b c), IsIsoCell (G.mapComp m n)] :
    IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans) :=
  have : IsIso adj.adjPair.unit := adj.isIso_adjPair_unit
  have : IsIso G.mapCompNatTrans := G.isIso_mapCompNatTrans_iff.mpr hG
  Adjunction.isIso_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans

end IsIso

end

end TauCeti
