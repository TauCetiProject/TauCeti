/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Whiskering
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Picard
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Relative Picard sections over limits

For a quasi-compact quasi-separated morphism of schemes, the relative Picard presheaf
sends a cofiltered limit with affine transitions and a quasi-compact quasi-separated
stage to a filtered colimit. The comparison uses the pointwise cokernel of the absolute
Picard groups of the test schemes and their base changes. Absolute continuity is supplied
by `IsLimit.isColimitLineBundleClassFunctor`, using
`IsLimit.exists_lineBundleClass_pullback_eq` and
`IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`.
The comparison for rigidified classes uses `rigidifiedPicardFunctorIso`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S)

private abbrev basePicard : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} :=
  (Over.forget S).op ⋙ lineBundleClassFunctor

private abbrev fiberPicard : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} :=
  (Over.pullback f ⋙ Over.forget X).op ⋙ lineBundleClassFunctor

private def basePicardToFiber : basePicard (S := S) ⟶ fiberPicard f where
  app T := (lineBundleClassFunctorObjIso (op T.unop.left)).hom ≫
    CommGrpCat.ofHom (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)) ≫
      (lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)).inv
  naturality {T T'} g := by
    let e := lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T'.unop).left)
    apply (cancel_mono e.hom).mp
    simp only [Functor.comp_map, Functor.op_map, Over.forget_map, Category.assoc, e,
      Iso.inv_hom_id, Category.comp_id]
    rw [lineBundleClassFunctor_map_hom_assoc g.unop.left.op,
      lineBundleClassFunctor_map_hom ((Over.pullback f).map g.unop).left.op,
      Iso.inv_hom_id_assoc]
    apply CommGrpCat.ext
    intro a
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
      LineBundleClass.pullbackHom_apply, Quiver.Hom.unop_op]
    exact (lineBundleClass_pullback_fst_naturality f g.unop _).symm

private def fiberPicardToRelative : fiberPicard f ⟶ relativePicardPresheaf f where
  app T := (lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)).hom ≫
    CommGrpCat.ofHom (QuotientGroup.mk' (LineBundleClass.pullbackHom
      (pullback.fst T.unop.hom f)).range)
  naturality {T T'} g := by
    let e := lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)
    let q : CommGrpCat.of (LineBundleClass (pullback T'.unop.hom f)) ⟶
        (relativePicardPresheaf f).obj T' :=
      CommGrpCat.ofHom (QuotientGroup.mk' (LineBundleClass.pullbackHom
        (pullback.fst T'.unop.hom f)).range)
    -- Identify the left composite with the projection after the absolute pullback.
    change (fiberPicard f).map g ≫
      (lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T'.unop).left)).hom ≫ q = _
    simp only [fiberPicard, Functor.comp_map, Functor.op_map, Over.forget_map]
    rw [lineBundleClassFunctor_map_hom_assoc ((Over.pullback f).map g.unop).left.op]
    apply CommGrpCat.ext
    intro a
    -- On representatives, the composite is the quotient of the pulled-back class.
    change (QuotientGroup.mk (LineBundleClass.pullbackHom
      ((Over.pullback f).map g.unop).left (e.hom a)) : (relativePicardPresheaf f).obj T') =
      (relativePicardPresheaf f).map g (QuotientGroup.mk (e.hom a))
    rw [LineBundleClass.pullbackHom_apply]
    exact (relativePicardPresheaf_map_mk f g (e.hom a)).symm

private theorem fiberPicardToRelative_app_apply (T : (Over S)ᵒᵖ)
    (a : (fiberPicard f).obj T) :
    (fiberPicardToRelative f).app T a =
      QuotientGroup.mk ((lineBundleClassFunctorObjIso
        (op ((Over.pullback f).obj T.unop).left)).hom a) := by
  rfl

private theorem basePicardToFiber_app_apply (T : (Over S)ᵒᵖ)
    (a : (basePicard (S := S)).obj T) :
    (lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)).hom
        ((basePicardToFiber f).app T a) =
      LineBundleClass.pullback (pullback.fst T.unop.hom f)
        ((lineBundleClassFunctorObjIso (op T.unop.left)).hom a) := by
  simp only [basePicardToFiber, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply,
    ConcreteCategory.hom_ofHom, LineBundleClass.pullbackHom_apply]

private abbrev basePicardAdd (S : Scheme.{u}) :=
  basePicard (S := S) ⋙ CommGrpCat.toAddCommGrp

private abbrev fiberPicardAdd :=
  fiberPicard f ⋙ CommGrpCat.toAddCommGrp

private abbrev basePicardToFiberAdd :=
  Functor.whiskerRight (basePicardToFiber f) commGroupAddCommGroupEquivalence.functor

private abbrev fiberPicardToRelativeAdd :=
  Functor.whiskerRight (fiberPicardToRelative f) commGroupAddCommGroupEquivalence.functor

private theorem picard_comp_eq_zero (T : (Over S)ᵒᵖ) :
    (basePicardToFiberAdd f).app T ≫ (fiberPicardToRelativeAdd f).app T = 0 := by
  ext a
  apply Additive.toMul.injective
  -- Expose the source carrier of the additive image for the pointwise pullback formula.
  change Additive ((basePicard (S := S)).obj T) at a
  -- The additive maps are the two multiplicative maps with tagged carriers.
  change (fiberPicardToRelative f).app T ((basePicardToFiber f).app T a.toMul) = 1
  rw [fiberPicardToRelative_app_apply, basePicardToFiber_app_apply]
  exact (QuotientGroup.eq_one_iff _).mpr
    (MonoidHom.mem_range.mpr ⟨_, LineBundleClass.pullbackHom_apply _ _⟩)

private theorem picard_range_eq_ker (T : (Over S)ᵒᵖ) :
    ((basePicardToFiberAdd f).app T).hom.range = ((fiberPicardToRelativeAdd f).app T).hom.ker := by
  ext x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  -- The fiber group of the additive diagram has the tagged absolute Picard carrier.
  change Additive ((fiberPicard f).obj T) at x
  -- Transport the quotient's zero condition across the additive tag.
  change (∃ a, (basePicardToFiber f).app T a = x.toMul) ↔
    (fiberPicardToRelative f).app T x.toMul = 1
  rw [fiberPicardToRelative_app_apply]
  let e := lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)
  let e₀ := lineBundleClassFunctorObjIso (op T.unop.left)
  have hq : ((QuotientGroup.mk (e.hom x.toMul) :
      LineBundleClass (pullback T.unop.hom f) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.unop.hom f)).range) = 1) ↔
      ∃ a, LineBundleClass.pullback (pullback.fst T.unop.hom f) a = e.hom x.toMul := by
    rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
    simp only [LineBundleClass.pullbackHom_apply]
  refine Iff.trans ?_ hq.symm
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e₀.hom a, (basePicardToFiber_app_apply f T a).symm.trans
      (congrArg (fun z ↦ e.hom z) ha)⟩
  · rintro ⟨a, ha⟩
    refine ⟨e₀.inv a, (CommGrpCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    rw [basePicardToFiber_app_apply]
    simpa [e₀] using ha

private theorem picard_projection_surjective (T : (Over S)ᵒᵖ) :
    Function.Surjective ((fiberPicardToRelativeAdd f).app T).hom := by
  intro x
  -- Use the tagged carrier explicitly to compare the quotient representatives.
  change Additive ((relativePicardPresheaf f).obj T) at x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
  let e := lineBundleClassFunctorObjIso (op ((Over.pullback f).obj T.unop).left)
  refine ⟨Additive.ofMul (e.inv a), Additive.toMul.injective ?_⟩
  -- The image of the tagged representative is its relative quotient class.
  change (fiberPicardToRelative f).app T (e.inv a) = x.toMul
  rw [fiberPicardToRelative_app_apply]
  exact (congrArg QuotientGroup.mk (e.inv_hom_id_apply a)).trans ha

private def relativePicardCokernel (T : (Over S)ᵒᵖ) :
    IsColimit (CokernelCofork.ofπ ((fiberPicardToRelativeAdd f).app T)
      (picard_comp_eq_zero f T)) := by
  let a := (basePicardToFiberAdd f).app T
  let p := (fiberPicardToRelativeAdd f).app T
  let e := (QuotientAddGroup.quotientAddEquivOfEq (picard_range_eq_ker f T)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective p.hom (picard_projection_surjective f T))
  refine IsColimit.ofIsoColimit (AddCommGrpCat.cokernelIsColimit a)
    (Cofork.ext e.toAddCommGrpIso ?_)
  ext x
  -- The quotient identification intertwines the two quotient maps on representatives.
  change e (QuotientAddGroup.mk x) = p.hom x
  simp only [e, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact QuotientAddGroup.kerLift_mk p.hom x

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

variable {S X : Scheme.{u}} (f : X ⟶ S) [hqc : QuasiCompact f] [hqs : QuasiSeparated f]
  {I : Type u} [SmallCategory I] [hI : IsCofiltered I] {D : I ⥤ Over S} {c : Cone D}
  [hD : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]

/-- For a quasi-compact quasi-separated family, the relative Picard presheaf sends a
cofiltered limit with affine transitions and a quasi-compact quasi-separated stage to a colimit. -/
def isColimitRelativePicardPresheaf (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    IsColimit ((relativePicardPresheaf f).mapCocone c.op) := by
  have : IsConnected I := IsCofiltered.isConnected I
  have {i j : I} (g : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget S).map g) :=
    inferInstanceAs (IsAffineHom (D.map g).left)
  have {i j : I} (g : i ⟶ j) : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
    inferInstanceAs (IsAffineHom ((Over.pullback f).map (D.map g)).left)
  letI : CompactSpace ((D ⋙ Over.forget S).obj i₀) :=
    inferInstanceAs (CompactSpace (D.obj i₀).left)
  letI : QuasiSeparatedSpace ((D ⋙ Over.forget S).obj i₀) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i₀).left)
  letI : CompactSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i₀) :=
    inferInstanceAs (CompactSpace ((Over.pullback f).obj (D.obj i₀)).left)
  letI : QuasiSeparatedSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i₀) :=
    inferInstanceAs (QuasiSeparatedSpace ((Over.pullback f).obj (D.obj i₀)).left)
  let hS := isLimitOfPreserves (Over.forget S) hc
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) hc
  let hF : IsColimit ((basePicardAdd S).mapCocone c.op) :=
    isColimitOfPreserves commGroupAddCommGroupEquivalence.functor
      (hS.isColimitLineBundleClassFunctor i₀)
  let hG : IsColimit ((fiberPicardAdd f).mapCocone c.op) :=
    isColimitOfPreserves commGroupAddCommGroupEquivalence.functor
      (hX.isColimitLineBundleClassFunctor i₀)
  apply isColimitOfReflects commGroupAddCommGroupEquivalence.functor
  exact TauCeti.isColimitOfIsColimitCokernelCofork
    (α := Functor.whiskerLeft D.op (basePicardToFiberAdd f))
    (π := Functor.whiskerLeft D.op (fiberPicardToRelativeAdd f))
    (fun i ↦ relativePicardCokernel f (D.op.obj i)) hF hG
    (fun i ↦ (basePicardToFiberAdd f).naturality (c.op.ι.app i))
    (fun i ↦ (fiberPicardToRelativeAdd f).naturality (c.op.ι.app i))
    (relativePicardCokernel f (Opposite.op c.pt))

/-- When a quasi-compact quasi-separated family has a section, rigidified Picard classes
preserve the same colimit as relative Picard classes. -/
def isColimitRigidifiedPicardFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsColimit ((rigidifiedPicardFunctor f x₀ hx₀).mapCocone c.op) :=
  IsColimit.mapCoconeEquiv (rigidifiedPicardFunctorIso f x₀ hx₀).symm
    (hc.isColimitRelativePicardPresheaf f i₀)

include hqc hqs hI hD in
/-- Relative Picard classes preserve the colimit opposite a cofiltered diagram with affine
transitions and one quasi-compact quasi-separated stage. -/
theorem preservesColimitRelativePicardPresheaf (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    PreservesColimit D.op (relativePicardPresheaf f) :=
  preservesColimit_of_preserves_colimit_cocone hc.op (hc.isColimitRelativePicardPresheaf f i₀)

include hqc hqs hI hD in
/-- With a section of the family, the rigidified Picard functor preserves the same colimit. -/
theorem preservesColimitRigidifiedPicardFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    PreservesColimit D.op (rigidifiedPicardFunctor f x₀ hx₀) :=
  preservesColimit_of_preserves_colimit_cocone hc.op
    (hc.isColimitRigidifiedPicardFunctor f i₀ x₀ hx₀)

include hqc hqs hI hD in
/-- For a quasi-compact quasi-separated family, relative Picard classes on a cofiltered limit
with affine transitions and a quasi-compact quasi-separated stage come from a stage. -/
theorem exists_relativePicardPresheaf_map_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (a : (relativePicardPresheaf f).obj (Opposite.op c.pt)) :
    ∃ (i : I) (b : (relativePicardPresheaf f).obj (Opposite.op (D.obj i))),
      (relativePicardPresheaf f).map (c.π.app i).op b = a := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget CommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1}
      (forget CommGrpCat.{u + 1})
  obtain ⟨i, b, hb⟩ := Concrete.isColimit_exists_rep (D.op ⋙ relativePicardPresheaf f)
    (hc.isColimitRelativePicardPresheaf f i₀) a
  exact ⟨i.unop, b, hb⟩

include hqc hqs hI hD in
/-- For a quasi-compact quasi-separated family and a cofiltered diagram with affine transitions
and a quasi-compact quasi-separated stage, classes equal on the limit agree at a common stage. -/
theorem exists_relativePicardPresheaf_map_eq_map_of_limit_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] {i j : I}
    {a : (relativePicardPresheaf f).obj (Opposite.op (D.obj i))}
    {b : (relativePicardPresheaf f).obj (Opposite.op (D.obj j))}
    (hab : (relativePicardPresheaf f).map (c.π.app i).op a =
      (relativePicardPresheaf f).map (c.π.app j).op b) :
    ∃ (k : I) (g : k ⟶ i) (h : k ⟶ j),
      (relativePicardPresheaf f).map (D.map g).op a =
        (relativePicardPresheaf f).map (D.map h).op b := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget CommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1}
      (forget CommGrpCat.{u + 1})
  obtain ⟨k, g, h, he⟩ := Concrete.isColimit_exists_of_rep_eq (D.op ⋙ relativePicardPresheaf f)
    (hc.isColimitRelativePicardPresheaf f i₀) a b hab
  exact ⟨k.unop, g.unop, h.unop, he⟩

end CategoryTheory.Limits.IsLimit
