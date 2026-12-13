/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.CategoryTheory.Yoneda

/-!
# The Picard scheme of a finite morphism

Every line bundle on the pullback of a finite morphism is Zariski locally trivial
over the test scheme. Thus the fppf relative Picard sheaf is zero and is represented
by the identity scheme over the base. This includes the identity morphism and
the fold map from a finite disjoint union of copies of the base.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

private theorem pullback_class_eq_one_on_open {T : Over S} (W : T.left.Opens)
    (a : LineBundleClass (pullback T.hom f))
    (ha : LineBundleClass.pullback ((pullback.fst T.hom f) ⁻¹ᵁ W).ι a = 1) :
    LineBundleClass.pullback ((Over.pullback f).map
        (Over.homMk W.ι : Over.mk (W.ι ≫ T.hom) ⟶ T)).left a = 1 := by
  let g : Over.mk (W.ι ≫ T.hom) ⟶ T := Over.homMk W.ι
  have h : IsPullback ((Over.pullback f).map g).left
      (pullback.fst (W.ι ≫ T.hom) f) (pullback.fst T.hom f) W.ι :=
    Over.isPullback_pullback_map_left f g
  have he := (congrArg (h.isoPullback.hom ≫ ·)
    (pullbackRestrictIsoRestrict_hom_ι (pullback.fst T.hom f) W)).trans h.isoPullback_hom_fst
  rw [← he, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, ha,
    LineBundleClass.pullback_one, LineBundleClass.pullback_one]

variable [IsFinite f]

/-- Every section of the relative Picard presheaf of a finite morphism maps to zero in
its fppf sheafification. -/
theorem relativePicardToFppfSheaf_app_eq_zero_of_isFinite (T : (Over S)ᵒᵖ)
    (a : (relativePicardAddPresheaf f).obj T) : (relativePicardToFppfSheaf f).app T a = 0 := by
  obtain ⟨L, rfl⟩ := relativePicardAddPresheafMk_surjective f T a
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective L
  choose W hW hL using M.exists_preimage_trivialization_of_isFinite (pullback.fst T.unop.hom f)
  let 𝒰 := T.unop.left.openCoverOfIsOpenCover W
    (IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hW x⟩))
  let g (i : T.unop.left) : Over.mk ((W i).ι ≫ T.unop.hom) ⟶ T.unop :=
    Over.homMk (W i).ι
  have hg : Sieve.ofArrows (fun i ↦ (W i).toScheme) (fun i ↦ (g i).left) ∈
      Scheme.fppfTopology T.unop.left :=
    Scheme.zariskiTopology_le_fppfTopology _ 𝒰.mem_grothendieckTopology
  have hF := (relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat)
  apply (hF.isSheafFor_ofArrows_over g hg).isSeparatedFor.ext
  rintro _ _ ⟨i⟩
  have hp : LineBundleClass.pullback ((Over.pullback f).map (g i).op.unop).left
      (LineBundleClass.mk M) = 1 :=
    pullback_class_eq_one_on_open f (W i) (LineBundleClass.mk M) (hL i)
  let a := relativePicardAddPresheafMk f T (LineBundleClass.mk M)
  have ha : (relativePicardAddPresheaf f).map (g i).op a = 0 := by
    dsimp only [a]
    rw [relativePicardAddPresheaf_map_mk, hp, relativePicardAddPresheafMk_one]
  -- Restriction of the underlying set-valued presheaf applies the same additive map.
  change (relativePicardFppfSheaf f).obj.map (g i).op ((relativePicardToFppfSheaf f).app T a) =
      (relativePicardFppfSheaf f).obj.map (g i).op 0
  have hn := ConcreteCategory.congr_hom ((relativePicardToFppfSheaf f).naturality (g i).op) a
  simpa only [ConcreteCategory.comp_apply, op_unop, ha, map_zero] using hn.symm

/-- All sections of the relative Picard fppf sheaf of a finite morphism vanish. -/
theorem relativePicardFppfSheaf_obj_eq_zero_of_isFinite (T : (Over S)ᵒᵖ)
    (a : (relativePicardFppfSheaf f).obj.obj T) : a = 0 := by
  have hzero : relativePicardToFppfSheaf f = 0 := by
    ext U b
    exact relativePicardToFppfSheaf_app_eq_zero_of_isFinite f U b
  have hid : 𝟙 (relativePicardFppfSheaf f) = 0 := by
    apply (relativePicardFppfSheafHomEquiv f _).injective
    simp [relativePicardFppfSheafHomEquiv_apply, hzero]
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hid) T) a
  simpa only [ObjectProperty.FullSubcategory.id_hom, ObjectProperty.zero_hom, NatTrans.id_app,
    zero_app, ConcreteCategory.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using happ

/-- The trivial relative Picard sheaf of a finite morphism is represented by the identity scheme
over the base. -/
def relativePicardFppfSheafRepresentableByOfIsFinite :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (Over.mk (𝟙 S)) := by
  let P := (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat
  letI uniqueSections (T : (Over S)ᵒᵖ) : Unique (P.obj T) :=
    { default := (0 : (relativePicardFppfSheaf f).obj.obj T)
      uniq := relativePicardFppfSheaf_obj_eq_zero_of_isFinite f T }
  exact Functor.RepresentableBy.ofIsTerminal P Over.mkIdTerminal

/-- A finite morphism has a Picard scheme. -/
instance instHasPicardSchemeOfIsFinite : HasPicardScheme f :=
  (relativePicardFppfSheafRepresentableByOfIsFinite f).isRepresentable

/-- The Picard scheme of a finite morphism is the base. -/
def picardSchemeIsoBaseOfIsFinite :
    Over.mk (𝟙 S) ≅ picardScheme f :=
  picardSchemeIsoOfRepresentableBy f (relativePicardFppfSheafRepresentableByOfIsFinite f)

end

end TauCeti.AlgebraicGeometry
