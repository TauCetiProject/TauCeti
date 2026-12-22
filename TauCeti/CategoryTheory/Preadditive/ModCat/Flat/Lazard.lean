/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Factorization
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Functor.LocallySmall

/-!
# The Lazard–Govorov presentation of flat modules

For a module `F` over a preadditive category, the category of maps from finite sums
of representables to `F` is filtered precisely when `F` is flat. If `F` is flat and
the source category is essentially small in the morphism universe, this category
admits a small model and its tautological diagram presents `F` as a filtered colimit.
The empty sum provides an object of the diagram even if the source category is empty.
Conversely, a small filtered colimit of finite free modules is flat, with no smallness
hypothesis on the source category.

The finite-free factorization argument is the categorical analogue of Lazard's
*Autour de la platitude*, Chapter I, Theorem 1.2. The category of maps to a module is
the finite-sum version of Crawley-Boevey's category of elements in *Locally finitely
presented additive categories*, §1.2, Lemma 1 and §1.3, Theorem. The colimit is checked
pointwise, by the elementwise criterion for filtered colimits of abelian groups.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite

attribute [local instance] Abelian.hasFiniteBiproducts

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {F : ModCat.{v} C}

/-- Maps from finite free modules to `F`, with morphisms the commuting triangles over `F`.
Use `CostructuredArrow.mk` and `CostructuredArrow.homMk` with finite free modules bundled in
`(isFiniteFree C).FullSubcategory`. -/
abbrev FiniteFreeOver (F : ModCat.{v} C) :=
  CostructuredArrow (isFiniteFree C).ι F

/-- The arrow from the empty sum of representables gives an object over every module. -/
instance (F : ModCat.{v} C) : Nonempty (FiniteFreeOver F) :=
  ⟨CostructuredArrow.mk (Y := ⟨_, isFiniteFree_biproduct_yoneda (Fin.elim0 : Fin 0 → C)⟩) 0⟩

/-- For a flat module `F`, the category `FiniteFreeOver F` is filtered. -/
instance (F : ModCat.{v} C) [F.Flat] : IsFiltered (FiniteFreeOver F) where
  cocone_objs i j := by
    have hW := isFiniteFree_biprod i.left.property j.left.property
    let k : FiniteFreeOver F :=
      CostructuredArrow.mk (Y := ObjectProperty.FullSubcategory.mk _ hW)
        (biprod.desc i.hom j.hom)
    refine ⟨k, CostructuredArrow.homMk (ObjectProperty.homMk biprod.inl) ?_,
      CostructuredArrow.homMk (ObjectProperty.homMk biprod.inr) ?_, trivial⟩
    · simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, k,
        CostructuredArrow.mk_hom_eq_self, biprod.inl_desc]
    · simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, k,
        CostructuredArrow.mk_hom_eq_self, biprod.inr_desc]
  cocone_maps {i j} f g := by
    have h : (f.left.hom - g.left.hom) ≫ j.hom = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      simpa only [ObjectProperty.ι_map] using
        (CostructuredArrow.w f).trans (CostructuredArrow.w g).symm
    obtain ⟨W, hW, a, b, hab, ha⟩ :=
      Flat.exists_factorization_of_comp_eq_zero i.left.property j.left.property _ j.hom h
    let k : FiniteFreeOver F := CostructuredArrow.mk (Y := ObjectProperty.FullSubcategory.mk W hW) b
    refine ⟨k, CostructuredArrow.homMk (ObjectProperty.homMk a) ?_, ?_⟩
    · simpa only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, k,
        CostructuredArrow.mk_hom_eq_self] using hab
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      CostructuredArrow.homMk_left, ObjectProperty.homMk_hom, Preadditive.sub_comp,
      sub_eq_zero] using ha

/-- Equational flatness is equivalent to filteredness of the maps from finite free modules. -/
theorem flat_iff_isFiltered_finiteFreeOver : F.Flat ↔ IsFiltered (FiniteFreeOver F) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ flat_iff_forall_exists_factorization.mpr ?_⟩
  intro P hP f
  obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hP
  let i : FiniteFreeOver F := CostructuredArrow.mk (Y := ⟨U, hU⟩) 0
  let j : FiniteFreeOver F := CostructuredArrow.mk (Y := ⟨V, hV⟩) (p ≫ f)
  let a : i ⟶ j := CostructuredArrow.homMk (ObjectProperty.homMk d) (by
    simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, i, j,
      CostructuredArrow.mk_hom_eq_self, ← Category.assoc, hp, zero_comp])
  let b : i ⟶ j := CostructuredArrow.homMk (ObjectProperty.homMk 0) (by
    simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, i,
      CostructuredArrow.mk_hom_eq_self, zero_comp])
  obtain ⟨k, g, hg⟩ := IsFilteredOrEmpty.cocone_maps a b
  have hz : d ≫ g.left.hom = 0 := by
    simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      a, b, CostructuredArrow.homMk_left, ObjectProperty.homMk_hom, zero_comp]
      using congrArg (fun t : i ⟶ k ↦ t.left.hom) hg
  obtain ⟨q, hq⟩ := CokernelCofork.IsColimit.desc' hc g.left.hom hz
  refine ⟨k.left.obj, k.left.property, q, k.hom, Cofork.IsColimit.hom_ext hc ?_⟩
  have hq' : p ≫ q = g.left.hom := by simpa only [CokernelCofork.π_ofπ] using hq
  simpa only [ObjectProperty.ι_map, j, CostructuredArrow.mk_hom_eq_self, CokernelCofork.π_ofπ,
    reassoc_of% hq'] using CostructuredArrow.w g

/-- The category of finite free modules over a module is essentially small in the morphism
universe whenever the source category is. -/
instance essentiallySmall_finiteFreeOver (F : ModCat.{v} C) [EssentiallySmall.{v} C] :
    EssentiallySmall.{v} (FiniteFreeOver F) :=
  inferInstanceAs (EssentiallySmall (CostructuredArrow (isFiniteFree C).ι F))

private def isColimit_eval_finiteFreeOver [F.Flat] (X : C) :
    IsColimit (((additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι ⋙ (evaluation _ _).obj (op X)).mapCocone
      ((Functor.LeftExtension.mk (𝟭 _) (isFiniteFree C).ι.rightUnitor.inv).coconeAt F)) := by
  let E := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι ⋙ (evaluation _ _).obj (op X)
  let c := (Functor.LeftExtension.mk (𝟭 _) (isFiniteFree C).ι.rightUnitor.inv).coconeAt F
  have leg (i : FiniteFreeOver F) (x : E.obj i.left.obj) :
      ((E.mapCocone c).ι.app i).hom x = i.hom.hom.app (op X) x := by
    have h : c.ι.app i = i.hom := by
      simp only [c, Functor.LeftExtension.coconeAt_ι_app, Functor.LeftExtension.mk_hom,
        Functor.LeftExtension.mk_right, Functor.rightUnitor_inv_app, Functor.id_map]
      exact Category.id_comp _
    simp only [Functor.mapCocone_ι_app, h, E, Functor.comp_map, ObjectProperty.ι_map,
      evaluation_obj_map]
  have hY := isFiniteFree_yoneda_obj X
  refine TauCeti.AddCommGrpCat.isColimitOfJointlySurjective (E.mapCocone c) ?_ ?_
  · -- Every element comes from the identity generator of a representable.
    intro x
    let p : (yoneda C).obj X ⟶ F := yonedaHomEquiv.symm x
    let i : FiniteFreeOver F := CostructuredArrow.mk (Y := ObjectProperty.FullSubcategory.mk _ hY) p
    let generator : E.obj ((yoneda C).obj X) := 𝟙 X
    refine ⟨i, generator, (leg i generator).trans ?_⟩
    simp only [i, CostructuredArrow.mk_hom_eq_self, generator]
    rw [← yonedaHomEquiv_apply]
    exact yonedaHomEquiv.apply_symm_apply x
  · -- Equal images give a span over `F` out of the representable at `X`.
    intro i j x y h
    rw [leg, leg] at h
    let p : (yoneda C).obj X ⟶ i.left.obj := yonedaHomEquiv.symm x
    let q : (yoneda C).obj X ⟶ j.left.obj := yonedaHomEquiv.symm y
    have w : p ≫ i.hom = q ≫ j.hom := by
      apply yonedaHomEquiv.injective
      simpa only [yonedaHomEquiv_comp, p, q, AddEquiv.apply_symm_apply] using h
    let k : FiniteFreeOver F := CostructuredArrow.mk (Y := ⟨_, hY⟩) (p ≫ i.hom)
    let a : k ⟶ i := CostructuredArrow.homMk (ObjectProperty.homMk p) (by
      simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, k,
        CostructuredArrow.mk_hom_eq_self])
    let b : k ⟶ j := CostructuredArrow.homMk (ObjectProperty.homMk q) (by
      simpa only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, k,
        CostructuredArrow.mk_hom_eq_self] using w.symm)
    obtain ⟨l, f, g, hfg⟩ := IsFiltered.span a b
    have he : p ≫ f.left.hom = q ≫ g.left.hom := by
      simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
        a, b, CostructuredArrow.homMk_left, ObjectProperty.homMk_hom]
        using congrArg (fun t : k ⟶ l ↦ t.left.hom) hfg
    refine ⟨l, f, g, ?_⟩
    simpa only [E, Functor.comp_map, CostructuredArrow.proj_map, ObjectProperty.ι_map,
      evaluation_obj_map, yonedaHomEquiv_comp, p, q,
      AddEquiv.apply_symm_apply] using congrArg yonedaHomEquiv he

/-- For a flat module `F`, the tautological cocone over `FiniteFreeOver F` is colimiting. -/
def Flat.denseAtIsFiniteFreeι [F.Flat] :
    (isFiniteFree C).ι.DenseAt F := by
  refine (Functor.denseAtEquiv (isFiniteFree C).ι F).symm ?_
  apply isColimitOfReflects (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  apply evaluationJointlyReflectsColimits
  intro X
  exact isColimit_eval_finiteFreeOver X.unop

/-- A flat module over an essentially small preadditive category is a small filtered colimit of
finite free modules. -/
theorem Flat.ind_isFiniteFree [EssentiallySmall.{v} C] [F.Flat] :
    (isFiniteFree C).ind.{v} F :=
  ObjectProperty.of_essentiallySmall_index
    (J := FiniteFreeOver F) ⟨_, _, Flat.denseAtIsFiniteFreeι⟩ fun i ↦ i.left.property

/-- A small filtered colimit of finite free modules is flat. -/
theorem flat_of_ind_isFiniteFree (hF : (isFiniteFree C).ind.{v} F) : F.Flat := by
  obtain ⟨J, _, _, pres, h⟩ := hF
  have (j : J) : (pres.diag.obj j).Flat := flat_of_isFiniteFree (h j)
  exact Flat.of_isColimit pres.isColimit

/-- Over an essentially small preadditive category, a module is flat exactly when it is a small
filtered colimit of finite free modules. -/
theorem flat_iff_ind_isFiniteFree [EssentiallySmall.{v} C] :
    F.Flat ↔ (isFiniteFree C).ind.{v} F :=
  ⟨fun _ ↦ Flat.ind_isFiniteFree, flat_of_ind_isFiniteFree⟩

end TauCeti.ModCat
