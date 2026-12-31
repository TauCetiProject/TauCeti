/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Weak

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Univ
import TauCeti.Algebra.Category.Grp.Products
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FilteredColimit
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Comma.Arrow.SmallModel
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cyclic
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

/-!
# Global dimension bounds from cardinality

Let `C` be a preadditive category whose total arrow type has cardinality at most `ℵₙ` (in the
universe `max u v`). Then:

* every flat left module `F : ModCat.{v} C` with `#(F(X)) ≤ ℵₙ` for all `X : C` has projective
  dimension at most `n + 1` (`TauCeti.ModCat.Flat.hasProjectiveDimensionLE_of_mk_le_aleph`), by
  presenting `F` as the filtered colimit of a small model of `FiniteFreeOver F` of size at most
  `ℵₙ` (Lazard–Govorov) and applying Osofsky's bound on filtered colimits;
* by dimension shifting along a canonical projective presentation, every module `M` of flat
  dimension at most `d` with `#(M(X)) ≤ ℵₙ` for all `X` has projective dimension at most
  `d + n + 1` (`TauCeti.ModCat.hasProjectiveDimensionLE_of_hasFlatDimensionLE_of_mk_le_aleph`);
* applying this to the cyclic quotients of representables gives
  `gldim (ModCat C) ≤ wgldim C + (n + 1)`
  (`TauCeti.ModCat.globalDimension_le_weakGlobalDimension_add_of_mk_arrow_le_aleph`) and hence
  `gldim (ModCat C) ≤ gldim (ModCat Cᵒᵖ) + (n + 1)`
  (`TauCeti.ModCat.globalDimension_le_globalDimension_op_add_of_mk_arrow_le_aleph`).

## References

* B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968), 315–322,
  Corollary 1.6, p. 320, and Theorem 2.3, pp. 320–321.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorem 4.8, p. 438.
-/

public section

universe v u

open CategoryTheory Limits Opposite Cardinal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace TauCeti.ModCat

section Smallness

variable {C : Type u} [Category.{v} C]

/-- A category with at most `ℵₙ` arrows (in `max u v`) has `v`-small arrow type. -/
private theorem small_arrow_of_mk_arrow_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) : Small.{v} (Arrow C) :=
  Cardinal.small_of_lift_mk_le_lift (c := Cardinal.aleph.{v} n) (by
    rw [Cardinal.lift_aleph, Ordinal.lift_natCast, Cardinal.lift_id'.{v, max u v}]
    exact hC)

/-- Each hom-set of a category with at most `ℵₙ` arrows has cardinality at most `ℵₙ` (in `v`). -/
private theorem mk_hom_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) (X Y : C) :
    #(X ⟶ Y) ≤ Cardinal.aleph.{v} n := by
  have hlift : Cardinal.lift.{max u v} #(X ⟶ Y) ≤
      Cardinal.lift.{max u v} (Cardinal.aleph.{v} n) := by
    rw [Cardinal.lift_aleph, Ordinal.lift_natCast]
    have h := Cardinal.lift_mk_le_lift_mk_of_injective (Arrow.mk_injective X Y)
    rw [Cardinal.lift_id'.{v, max u v}] at h
    exact h.trans hC
  exact Cardinal.lift_le.1 hlift

/-- The `v`-shrunk object type of a category with at most `ℵₙ` arrows has cardinality at most
`ℵₙ`. -/
private theorem mk_shrink_obj_le_aleph {n : ℕ} [Small.{v} C]
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) :
    #(Shrink.{v} C) ≤ Cardinal.aleph.{v} n := by
  have h : HasCardinalLT (Shrink.{v} C) (Order.succ (Cardinal.aleph.{v} n)) := by
    rw [← hasCardinalLT_iff_of_equiv (equivShrink C)]
    apply hasCardinalLT_of_hasCardinalLT_arrow
    rw [HasCardinalLT, Cardinal.lift_succ, Order.lt_succ_iff, Cardinal.lift_aleph,
      Ordinal.lift_natCast, Cardinal.lift_id'.{v, max u v}]
    exact hC
  rwa [hasCardinalLT_iff_cardinal_mk_lt, Order.lt_succ_iff] at h

/-- The cardinality of a sigma type of size at most `ℵₙ` with fibres of size at most `ℵₙ` is at
most `ℵₙ`. -/
private lemma mk_sigma_le_aleph {n : ℕ} {α : Type v} {β : α → Type v}
    (hα : #α ≤ Cardinal.aleph.{v} n) (hβ : ∀ i, #(β i) ≤ Cardinal.aleph.{v} n) :
    #(Σ i, β i) ≤ Cardinal.aleph.{v} n := by
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans <|
    Cardinal.mul_le_of_le (aleph0_le_aleph _) hα (ciSup_le' hβ)

/-- The cardinality of a finite product of types of cardinality at most `ℵₙ` is at most `ℵₙ`. -/
private lemma mk_pi_fin_le_aleph {n k : ℕ} {α : Fin k → Type v}
    (hα : ∀ i, #(α i) ≤ Cardinal.aleph.{v} n) :
    #(∀ i, α i) ≤ Cardinal.aleph.{v} n := by
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ Cardinal.aleph.{v} n) hα).trans ?_
  rw [Cardinal.prod_const, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
  exact Cardinal.power_nat_le (aleph0_le_aleph _)

end Smallness

section FiniteYonedaOver

variable {C : Type u} [Category.{v} C] [Preadditive C] [Small.{v} C]

/-- An explicit `v`-small model of the category of finite free modules over `F`: objects are
tuples `(k, X, x)` with `X : Fin k → Shrink.{v} C` and `x i : F(X i)`. -/
private structure FiniteYonedaOver (F : ModCat.{v} C) : Type v where
  len : ℕ
  obj : Fin len → Shrink.{v} C
  val : ∀ i : Fin len, F.obj.obj (op ((equivShrink.{v} C).symm (obj i)))

/-- The underlying finite free module `∐ i, Hom(-, X i)` of an object of `FiniteYonedaOver F`. -/
private noncomputable abbrev FiniteYonedaOver.modObj {F : ModCat.{v} C}
    (p : FiniteYonedaOver F) : ModCat.{v} C :=
  ∐ fun i : Fin p.len ↦ (yoneda C).obj ((equivShrink.{v} C).symm (p.obj i))

/-- The corresponding object of `FiniteFreeOver F`. -/
private noncomputable abbrev FiniteYonedaOver.toFiniteFreeOver {F : ModCat.{v} C}
    (p : FiniteYonedaOver F) : FiniteFreeOver F :=
  CostructuredArrow.mk
    (Y := ObjectProperty.FullSubcategory.mk p.modObj (isFiniteFree_coproduct_yoneda _))
    (Sigma.desc fun i ↦ yonedaHomEquiv.symm (p.val i))

/-- The `v`-small category structure on `FiniteYonedaOver F` induced from `FiniteFreeOver F` with
shrunk homs. -/
private abbrev FiniteYonedaOverCat (F : ModCat.{v} C) : Type v :=
  InducedCategory (ShrinkHoms (FiniteFreeOver F))
    fun p : FiniteYonedaOver F ↦ ShrinkHoms.toShrinkHoms p.toFiniteFreeOver

/-- The inclusion equivalence `FiniteYonedaOverCat F ⥤ FiniteFreeOver F`. -/
private noncomputable abbrev finiteYonedaOverIncl [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    FiniteYonedaOverCat F ⥤ FiniteFreeOver F :=
  inducedFunctor _ ⋙ ShrinkHoms.inverse _

private instance [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    (finiteYonedaOverIncl F).EssSurj where
  mem_essImage t := by
    obtain ⟨k, Y, ⟨e⟩⟩ := isFiniteFree_def.mp t.left.property
    let p : FiniteYonedaOver F :=
      { len := k
        obj := fun i ↦ equivShrink.{v} C (Y i)
        val := fun i ↦ yonedaHomEquiv
          ((yoneda C).map (eqToHom ((equivShrink.{v} C).symm_apply_apply (Y i))) ≫
            Sigma.ι (fun j : Fin k ↦ (yoneda C).obj (Y j)) i ≫ e.inv ≫ t.hom) }
    let hY (j : Fin k) : (equivShrink.{v} C).symm (p.obj j) = Y j :=
      (equivShrink.{v} C).symm_apply_apply (Y j)
    let eY : p.modObj ≅ ∐ fun i : Fin k ↦ (yoneda C).obj (Y i) :=
      Sigma.mapIso fun j ↦ (yoneda C).mapIso (eqToIso (hY j))
    have hcomm : (eY.hom ≫ e.inv) ≫ t.hom = p.toFiniteFreeOver.hom :=
      Sigma.hom_ext _ _ fun i ↦ by
        simp only [FiniteYonedaOver.toFiniteFreeOver, CostructuredArrow.mk_hom_eq_self,
          Sigma.ι_comp_desc, eY, Category.assoc, Sigma.ι_mapIso_hom_assoc,
          Functor.mapIso_hom, eqToIso.hom]
        exact (yonedaHomEquiv.symm_apply_apply _).symm
    exact ⟨p, ⟨CostructuredArrow.isoMk (ObjectProperty.isoMk _ (eY ≪≫ e.symm)) hcomm⟩⟩

private instance [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    (finiteYonedaOverIncl F).IsEquivalence where

private noncomputable def finiteYonedaOverEquiv [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    FiniteYonedaOverCat F ≌ FiniteFreeOver F :=
  (finiteYonedaOverIncl F).asEquivalence

/-- Bound the number of objects of `FiniteYonedaOver F` by `ℵₙ`. -/
private theorem mk_finiteYonedaOver_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (F : ModCat.{v} C) (hF : ∀ X : C, #(F.obj.obj (op X)) ≤ Cardinal.aleph.{v} n) :
    #(FiniteYonedaOver F) ≤ Cardinal.aleph.{v} n := by
  let α : Type v := Σ X : Shrink.{v} C, F.obj.obj (op ((equivShrink.{v} C).symm X))
  have hα : #α ≤ Cardinal.aleph.{v} n :=
    mk_sigma_le_aleph (mk_shrink_obj_le_aleph hC) fun X ↦ hF _
  let e : FiniteYonedaOver F ≃ Σ k, Fin k → α :=
    { toFun p := ⟨p.len, fun i ↦ ⟨p.obj i, p.val i⟩⟩
      invFun f := ⟨f.1, fun i ↦ (f.2 i).1, fun i ↦ (f.2 i).2⟩ }
  rw [Cardinal.mk_congr (e.trans List.equivSigmaTuple.symm)]
  exact (Cardinal.mk_list_le_max α).trans (max_le (aleph0_le_aleph _) hα)

/-- Bound the number of morphisms in each hom-set of `FiniteYonedaOverCat F` by `ℵₙ`. -/
private theorem mk_hom_finiteYonedaOver_le_aleph [EssentiallySmall.{v} C] {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (F : ModCat.{v} C) (p q : FiniteYonedaOverCat F) :
    #(p ⟶ q) ≤ Cardinal.aleph.{v} n := by
  let Y (r : FiniteYonedaOver F) (i : Fin r.len) : C := (equivShrink.{v} C).symm (r.obj i)
  let e (r : FiniteYonedaOver F) : r.modObj ≅ ⨁ fun i ↦ (yoneda C).obj (Y r i) :=
    (biproduct.isoCoproduct _).symm
  let encode : (p.modObj ⟶ q.modObj) ≃ ∀ i j, Y p i ⟶ Y q j :=
    ((e p).homCongr (e q)).trans <| biproduct.matrixEquiv.trans <|
      .piCongrRight fun _ ↦ .piCongrRight fun _ ↦ yonedaHomEquiv.toEquiv
  have hinj : Function.Injective fun f : p ⟶ q ↦
      encode ((finiteYonedaOverIncl F).map f).left.hom := fun f g h ↦
    (finiteYonedaOverIncl F).map_injective <| CostructuredArrow.hom_ext _ _ <|
      ObjectProperty.hom_ext _ (encode.injective h)
  exact (Cardinal.mk_le_of_injective hinj).trans
    (mk_pi_fin_le_aleph fun i ↦ mk_pi_fin_le_aleph fun j ↦ mk_hom_le_aleph hC _ _)

/-- Bound the total number of arrows of `FiniteYonedaOverCat F` by `ℵₙ`. -/
private theorem mk_arrow_finiteYonedaOver_le_aleph [EssentiallySmall.{v} C] {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (F : ModCat.{v} C) (hF : ∀ X : C, #(F.obj.obj (op X)) ≤ Cardinal.aleph.{v} n) :
    #(Arrow (FiniteYonedaOverCat F)) ≤ Cardinal.aleph.{v} n := by
  rw [Cardinal.mk_congr (Arrow.equivSigma (FiniteYonedaOverCat F))]
  have hobj := mk_finiteYonedaOver_le_aleph hC F hF
  exact mk_sigma_le_aleph hobj fun p ↦
    mk_sigma_le_aleph hobj fun q ↦ mk_hom_finiteYonedaOver_le_aleph hC F p q

end FiniteYonedaOver

section ModCatBounds

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A flat module `F` over a preadditive category with at most `ℵₙ` arrows, whose values all have
cardinality at most `ℵₙ`, has projective dimension at most `n + 1`. -/
theorem Flat.hasProjectiveDimensionLE_of_mk_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (F : ModCat.{v} C) [F.Flat] (hF : ∀ X : C, #(F.obj.obj (op X)) ≤ Cardinal.aleph.{v} n) :
    HasProjectiveDimensionLE F (n + 1) := by
  have := small_arrow_of_mk_arrow_le_aleph hC
  have := small_of_small_arrow.{v} C
  have := essentiallySmall_of_small_arrow.{v} C
  have : IsFiltered (FiniteYonedaOverCat F) :=
    IsFiltered.of_equivalence (finiteYonedaOverEquiv F).symm
  have hArrow : #(Arrow (FiniteYonedaOverCat F)) ≤ Cardinal.aleph.{v} n :=
    mk_arrow_finiteYonedaOver_le_aleph hC F hF
  let G := finiteYonedaOverIncl F ⋙ CostructuredArrow.proj (isFiniteFree C).ι F ⋙
    (isFiniteFree C).ι
  let c₀ := (Functor.LeftExtension.mk (𝟭 _) (isFiniteFree C).ι.rightUnitor.inv).coconeAt F
  have hc₀ : IsColimit c₀ := (Functor.denseAtEquiv (isFiniteFree C).ι F) Flat.denseAtIsFiniteFreeι
  have hc : IsColimit (c₀.whisker (finiteYonedaOverIncl F)) :=
    (Functor.Final.isColimitWhiskerEquiv (finiteYonedaOverIncl F) c₀).symm hc₀
  have hproj (p : FiniteYonedaOverCat F) : HasProjectiveDimensionLE (G.obj p) 0 :=
    (projective_iff_hasProjectiveDimensionLE_zero _).1
      (projective_of_isFiniteFree p.toFiniteFreeOver.left.property)
  have hpd := IsGrothendieckAbelian.hasProjectiveDimensionLE_of_isColimit_of_mk_arrow_le_aleph
    n 0 hArrow G hc hproj
  change HasProjectiveDimensionLE F (0 + n + 1) at hpd
  rwa [zero_add] at hpd

/-- A monomorphism in `ModCat C` is injective at every object. -/
private theorem injective_app_of_mono {M N : ModCat.{v} C} (f : M ⟶ N) [Mono f] (Y : C) :
    Function.Injective (f.hom.app (op Y)) := by
  let E := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι ⋙ (evaluation _ _).obj (op Y)
  have : Mono (E.map f) := E.map_mono f
  exact (AddCommGrpCat.mono_iff_injective _).1 this

open scoped DirectSum in
/-- Bound the value cardinality of a coproduct of representables indexed by at most `ℵₙ` terms. -/
private theorem mk_coproduct_yoneda_eval_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    {α : Type v} (hα : #α ≤ Cardinal.aleph.{v} n) (Z : α → C) (Y : C) :
    #((∐ fun i : α ↦ (yoneda C).obj (Z i)).obj.obj (op Y)) ≤ Cardinal.aleph.{v} n := by
  classical
  let E := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι ⋙ (evaluation _ _).obj (op Y)
  have hcol := isColimitCofanMkObjOfIsColimit E (fun i : α ↦ (yoneda C).obj (Z i)) _
    (coproductIsCoproduct _)
  let eG : E.obj (∐ fun i : α ↦ (yoneda C).obj (Z i)) ≅
      AddCommGrpCat.of (⨁ i : α, E.obj ((yoneda C).obj (Z i))) :=
    hcol.coconePointUniqueUpToIso
      (AddCommGrpCat.directSumCofanIsColimit fun i : α ↦ E.obj ((yoneda C).obj (Z i)))
  change #(E.obj (∐ fun i : α ↦ (yoneda C).obj (Z i))) ≤ Cardinal.aleph.{v} n
  rw [Cardinal.mk_congr eG.addCommGroupIsoToAddEquiv.toEquiv]
  let g : List (Σ i : α, E.obj ((yoneda C).obj (Z i))) →
      ⨁ i : α, E.obj ((yoneda C).obj (Z i)) :=
    fun l ↦ (l.map fun s ↦
      DirectSum.of (fun i : α ↦ E.obj ((yoneda C).obj (Z i))) s.1 s.2).sum
  have hg : Function.Surjective g := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨[], rfl⟩
    | of i f => exact ⟨[⟨i, f⟩], by simp [g]⟩
    | add a b ha hb =>
      obtain ⟨la, rfl⟩ := ha
      obtain ⟨lb, rfl⟩ := hb
      exact ⟨la ++ lb, by simp [g]⟩
  have hσ : #(Σ i : α, E.obj ((yoneda C).obj (Z i))) ≤ Cardinal.aleph.{v} n :=
    mk_sigma_le_aleph hα fun i ↦ mk_hom_le_aleph hC Y (Z i)
  refine (Cardinal.mk_le_of_surjective hg).trans ?_
  exact (Cardinal.mk_list_le_max _).trans (max_le (aleph0_le_aleph _) hσ)

/-- Every module `M` over a preadditive category with at most `ℵₙ` arrows, whose values all have
cardinality at most `ℵₙ`, admits an epimorphism from a projective module with values of cardinality
at most `ℵₙ`. -/
private theorem exists_projective_epi_of_mk_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (M : ModCat.{v} C) (hM : ∀ X : C, #(M.obj.obj (op X)) ≤ Cardinal.aleph.{v} n) :
    ∃ (P : ModCat.{v} C) (π : P ⟶ M),
      Projective P ∧ Epi π ∧ ∀ Y : C, #(P.obj.obj (op Y)) ≤ Cardinal.aleph.{v} n := by
  have := small_arrow_of_mk_arrow_le_aleph hC
  have := small_of_small_arrow.{v} C
  let α : Type v := Σ X : Shrink.{v} C, M.obj.obj (op ((equivShrink.{v} C).symm X))
  have hα : #α ≤ Cardinal.aleph.{v} n :=
    mk_sigma_le_aleph (mk_shrink_obj_le_aleph hC) fun X ↦ hM _
  let Z : α → C := fun p ↦ (equivShrink.{v} C).symm p.1
  let P : ModCat.{v} C := ∐ fun p : α ↦ (yoneda C).obj (Z p)
  let π : P ⟶ M := Sigma.desc fun p ↦ yonedaHomEquiv.symm p.2
  have hsurj (Y : C) : Function.Surjective (π.hom.app (op Y)) := fun y ↦ by
    let X : Shrink.{v} C := equivShrink.{v} C Y
    have hY : (equivShrink.{v} C).symm X = Y := (equivShrink.{v} C).symm_apply_apply Y
    let y' : M.obj.obj (op ((equivShrink.{v} C).symm X)) :=
      (M.obj.map (eqToHom (congrArg op hY.symm))).hom y
    refine ⟨(Sigma.ι (fun p : α ↦ (yoneda C).obj (Z p)) ⟨X, y'⟩).hom.app (op Y)
      (eqToHom hY.symm), ?_⟩
    change ((Sigma.ι (fun p : α ↦ (yoneda C).obj (Z p)) ⟨X, y'⟩ ≫ π).hom.app (op Y))
      (eqToHom hY.symm) = y
    rw [show (Sigma.ι (fun p : α ↦ (yoneda C).obj (Z p)) ⟨X, y'⟩ ≫ π) =
        yonedaHomEquiv.symm y' from Sigma.ι_comp_desc _ _,
      yonedaHomEquiv_symm_hom_app_apply]
    simp [y']
  have : Epi π := by
    have (X : Cᵒᵖ) : Epi (((additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.map π).app X) :=
      (AddCommGrpCat.epi_iff_surjective _).2 (hsurj X.unop)
    exact (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.epi_of_epi_map (NatTrans.epi_of_epi_app _)
  exact ⟨P, π, Projective.of_isColimit_cofan (coproductIsCoproduct _), inferInstance,
    mk_coproduct_yoneda_eval_le_aleph hC hα Z⟩

/-- A module of flat dimension at most `d` over a preadditive category with at most `ℵₙ` arrows,
whose values all have cardinality at most `ℵₙ`, has projective dimension at most `d + n + 1`. -/
theorem hasProjectiveDimensionLE_of_hasFlatDimensionLE_of_mk_le_aleph [EssentiallySmall.{v} C]
    {n d : ℕ} (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n)
    (M : ModCat.{v} C) (hM : ∀ X : C, #(M.obj.obj (op X)) ≤ Cardinal.aleph.{v} n)
    [M.HasFlatDimensionLE d] :
    HasProjectiveDimensionLE M (d + n + 1) := by
  induction d generalizing M with
  | zero =>
    have : M.Flat := (flat_iff_hasFlatDimensionLE_zero M).2 inferInstance
    simpa only [zero_add] using Flat.hasProjectiveDimensionLE_of_mk_le_aleph hC M hM
  | succ d ih =>
    obtain ⟨P, π, hP_proj, hπ_epi, hP_card⟩ := exists_projective_epi_of_mk_le_aleph hC M hM
    have : P.Flat := inferInstance
    have hK_card (Y : C) : #((kernel π).obj.obj (op Y)) ≤ Cardinal.aleph.{v} n :=
      (Cardinal.mk_le_of_injective (injective_app_of_mono (kernel.ι π) Y)).trans (hP_card Y)
    have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have : (kernel π).HasFlatDimensionLE d :=
      (hS.hasFlatDimensionLT_X₃_iff d).1 inferInstance
    have hK_pd : HasProjectiveDimensionLE (kernel π) (d + n + 1) :=
      ih (kernel π) hK_card
    have hP_lt : HasProjectiveDimensionLT P (d + n + 3) :=
      hasProjectiveDimensionLT_of_ge P 1 (d + n + 3) (by omega)
    have hM_pd : HasProjectiveDimensionLT M (d + n + 2 + 1) :=
      hS.hasProjectiveDimensionLT_X₃ (d + n + 2) hK_pd hP_lt
    exact hasProjectiveDimensionLT_of_ge M (d + n + 2 + 1) (d + 1 + n + 1 + 1) (by omega)

/-- **Osofsky's bound comparing global and weak global dimension.** If a preadditive category `C`
has at most `ℵₙ` arrows, then `gldim (ModCat C) ≤ wgldim C + (n + 1)`. -/
theorem globalDimension_le_weakGlobalDimension_add_of_mk_arrow_le_aleph
    [EssentiallySmall.{v} C] {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) :
    Abelian.globalDimension (ModCat.{v} C) ≤ weakGlobalDimension C + (n + 1 : ℕ) := by
  induction hw : weakGlobalDimension C using WithBot.recBotCoe with
  | bot =>
    have hzero : ∀ X : C, IsZero X := (weakGlobalDimension_eq_bot_iff C).1 hw
    have : Abelian.globalDimension (ModCat.{v} C) = ⊥ :=
      (Abelian.globalDimension_eq_bot_iff _).2 fun M ↦
        IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) M
          (Functor.isZero M.obj fun X ↦ M.obj.map_isZero (hzero X.unop).op)
    simp [this]
  | coe d =>
    cases d with
    | top => exact le_top
    | coe d =>
      rw [show ((d : ℕ∞) : WithBot ℕ∞) + (n + 1 : ℕ) = ((d + n + 1 : ℕ) : WithBot ℕ∞) by
        push_cast; ring]
      refine (globalDimension_le_iff_cyclic C (d + n + 1)).2 fun X I ↦ ?_
      have : (cokernel I.arrow).HasFlatDimensionLE d :=
        (weakGlobalDimension_le_iff_hasFlatDimensionLE C d).1 hw.le _
      have hcard (Y : C) : #((cokernel I.arrow).obj.obj (op Y)) ≤ Cardinal.aleph.{v} n :=
        (Cardinal.mk_le_of_surjective (surjective_hom_app_of_epi (cokernel.π I.arrow) (op Y))).trans
          (mk_hom_le_aleph hC Y X)
      exact hasProjectiveDimensionLE_of_hasFlatDimensionLE_of_mk_le_aleph hC _ hcard

/-- **Osofsky's bound comparing left and right global dimension.** If a preadditive category `C`
has at most `ℵₙ` arrows, then `gldim (ModCat C) ≤ gldim (ModCat Cᵒᵖ) + (n + 1)`. -/
theorem globalDimension_le_globalDimension_op_add_of_mk_arrow_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) :
    Abelian.globalDimension (ModCat.{v} C) ≤
      Abelian.globalDimension (ModCat.{v} Cᵒᵖ) + (n + 1 : ℕ) := by
  have := small_arrow_of_mk_arrow_le_aleph hC
  have := essentiallySmall_of_small_arrow.{v} C
  refine (globalDimension_le_weakGlobalDimension_add_of_mk_arrow_le_aleph hC).trans ?_
  rw [← weakGlobalDimension_op]
  gcongr
  exact weakGlobalDimension_le_globalDimension Cᵒᵖ

end ModCatBounds

end TauCeti.ModCat
