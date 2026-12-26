/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Degree
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Divisor
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Nonspecial divisors in the relative Picard fppf sheaf

For a smooth proper geometrically connected curve over a field, the nonspecial divisors of
degree the genus form an open chart of the Picard fppf sheaf. This requires neither a rational
point nor a representing scheme for the Picard sheaf. A local line-bundle representative detects
the rank-one nonspecial locus; the local loci agree on overlaps and commute with base change.

`exists_isPullback_nonspecialAbelMap` represents the inverse image of the chart along any
section by this open. `isPullback_nonspecialDivisorSchemeι` identifies the pullback along the
Abel morphism on the Hilbert scheme with its existing nonspecial open subscheme.
`isOpenImmersion_nonspecialDivisorSchemeι_comp_abelMorphismOfDegree` realizes
this chart in the represented degree-genus Picard component.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Representing the Picard cohomology chart by a
  Hilbert open][ChartRepresentability].

The rank-one chart follows these constructions; the fppf descent argument here uses Tau Ceti's
relative Picard sheaf and is new to this development.

[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

/-- Distinct maps to the nonspecial Hilbert chart remain distinct in the Picard fppf sheaf,
without assuming a rational point on the curve. -/
theorem relativePicardToFppfSheafOfMul_map_nonspecialDivisorClass_injective
    (T : Over (Spec (.of k))) :
    Function.Injective fun a : T ⟶ nonspecialDivisorScheme k X ↦
      (relativePicardToFppfSheafOfMul f).app (op T)
        ((relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X)) := by
  intro a b hab
  obtain ⟨R, hR, h⟩ := exists_covering_of_relativePicardToFppfSheafOfMul_app_eq f hab
  have hs := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology.over (Spec (.of k))) (yoneda.obj (nonspecialDivisorScheme k X))
  refine (hs.isSeparated _ hR).ext (t₁ := a) (t₂ := b) ?_
  intro U g hg
  simp only [yoneda_obj_map, Quiver.Hom.unop_op, TypeCat.ofHom_apply]
  apply map_nonspecialDivisorClass_injective k X U
  simpa only [op_comp, Functor.map_comp, CommGrpCat.comp_apply] using h g hg

/-- The Abel morphism from the nonspecial chart to the sheaf of relative Picard classes. -/
noncomputable def nonspecialAbelMap :
    yoneda.obj (nonspecialDivisorScheme k X) ⋙ uliftFunctor.{u + 1} ⟶
    (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  uliftYonedaEquiv.symm ((relativePicardToFppfSheafOfMul f).app _ (nonspecialDivisorClass k X))

/-- The nonspecial Abel map gives the fppf image of the pulled-back universal divisor class. -/
-- Evaluate the chart before simplifying the coerced functor application.
@[simp↓]
theorem nonspecialAbelMap_app_apply {T : Over (Spec (.of k))}
    (a : T ⟶ nonspecialDivisorScheme k X) :
    (nonspecialAbelMap k X).app (op T) (ULift.up a) =
      (relativePicardToFppfSheafOfMul f).app (op T)
        ((relativePicardPresheaf f).map a.op (nonspecialDivisorClass k X)) := by
  rw [nonspecialAbelMap, uliftYonedaEquiv_symm_apply_app]
  -- Yoneda evaluation uses the underlying map of sheaf sections.
  change (relativePicardFppfSheaf f).obj.map a.op _ = _
  rw [relativePicardToFppfSheafOfMul_app_map]

instance : Mono (nonspecialAbelMap k X) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨T⟩
  rw [mono_iff_injective]
  rintro ⟨a⟩ ⟨b⟩ h
  apply congrArg ULift.up
  apply relativePicardToFppfSheafOfMul_map_nonspecialDivisorClass_injective k X T
  rwa [nonspecialAbelMap_app_apply, nonspecialAbelMap_app_apply] at h

/-- A Picard section admitting nonspecial divisors fppf locally comes from a global divisor.
The Abel image of the chart needs no further sheafification. -/
theorem range_nonspecialAbelMap_eq_sheafify :
    Subfunctor.range (nonspecialAbelMap k X) =
      (Subfunctor.range (nonspecialAbelMap k X)).sheafify
        (Scheme.fppfTopology.over (Spec (.of k))) := by
  have hs := (relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat)
  apply Subfunctor.eq_sheafify _ hs
  apply Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange (nonspecialAbelMap k X)))
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

section Locus

variable {S Y : Scheme.{u}} (p : Y ⟶ S) [QuasiCompact p] [QuasiSeparated p]

private theorem locus_eq_of_image_eq {T : Over S}
    {x y : (relativePicardPresheaf p).obj (op T)}
    (h : (relativePicardToFppfSheafOfMul p).app (op T) x =
      (relativePicardToFppfSheafOfMul p).app (op T) y) :
    relativePicardRankOneNonspecialLocus p x = relativePicardRankOneNonspecialLocus p y := by
  obtain ⟨R, hR, hxy⟩ := exists_covering_of_relativePicardToFppfSheafOfMul_app_eq p h
  rw [GrothendieckTopology.mem_over_iff] at hR
  ext t
  obtain ⟨V, a, ha, v, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
  let g : Over.mk (a ≫ T.hom) ⟶ T := Over.homMk a
  rw [Sieve.overEquiv_iff] at ha
  have hl := congrArg (relativePicardRankOneNonspecialLocus p) (hxy g ha)
  rw [relativePicardRankOneNonspecialLocus_map, relativePicardRankOneNonspecialLocus_map] at hl
  exact Set.ext_iff.mp hl v

/-- The rank-one nonspecial locus of a relative Picard fppf section `x` consists of the images
under arbitrary `S`-morphisms `g : U ⟶ T` of points where a relative Picard class `z` representing
the pullback of `x` has fibre cohomology dimensions `h⁰ = 1` and `h¹ = 0`. -/
def relativePicardFppfRankOneNonspecialLocus {T : Over S}
    (x : (relativePicardFppfSheaf p).obj.obj (op T)) : Set T.left :=
  { t | ∃ (U : Over S) (g : U ⟶ T) (z : (relativePicardPresheaf p).obj (op U)),
    (relativePicardToFppfSheafOfMul p).app (op U) z = (relativePicardFppfSheaf p).obj.map g.op x ∧
    t ∈ g.left '' relativePicardRankOneNonspecialLocus p z }

/-- If the pullback of the sheaf section `x` along `g` is represented by `z`, the preimage
of the rank-one nonspecial locus of `x` is the nonspecial locus of `z`. -/
theorem preimage_relativePicardFppfRankOneNonspecialLocus {T U : Over S}
    (g : U ⟶ T) (x : (relativePicardFppfSheaf p).obj.obj (op T))
    (z : (relativePicardPresheaf p).obj (op U))
    (hz : (relativePicardToFppfSheafOfMul p).app (op U) z =
      (relativePicardFppfSheaf p).obj.map g.op x) :
    g.left ⁻¹' relativePicardFppfRankOneNonspecialLocus p x =
      relativePicardRankOneNonspecialLocus p z := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨U, g, z, hz, u, hu, rfl⟩⟩
  rintro ⟨V, a, y, hy, v, hv, he⟩
  obtain ⟨w, hw₁, hw₂⟩ := Over.exists_preimage_leftPullback a g he
  let b := Over.leftPullbackFst a g
  let c := Over.leftPullbackSnd a g
  have hm : (relativePicardToFppfSheafOfMul p).app _ ((relativePicardPresheaf p).map b.op y) =
      (relativePicardToFppfSheafOfMul p).app _ ((relativePicardPresheaf p).map c.op z) := by
    simp only [relativePicardToFppfSheafOfMul_app_map, hy, hz, ← Functor.map_comp_apply, ← op_comp]
    rw [show b ≫ a = c ≫ g from Over.leftPullback_condition a g]
  have hl := locus_eq_of_image_eq p hm
  rw [relativePicardRankOneNonspecialLocus_map p b y,
    relativePicardRankOneNonspecialLocus_map p c z] at hl
  have ht : c.left w ∈ relativePicardRankOneNonspecialLocus p z :=
    (Set.ext_iff.mp hl w).mp (show b.left w ∈ _ from hw₁.symm ▸ hv)
  exact hw₂ ▸ ht

/-- The fppf nonspecial locus agrees with the locus of any global presheaf representative. -/
-- Compute the locus before simplifying the sheafification map application.
@[simp↓]
theorem relativePicardFppfRankOneNonspecialLocus_app {T : Over S}
    (z : (relativePicardPresheaf p).obj (op T)) :
    relativePicardFppfRankOneNonspecialLocus p
      ((relativePicardToFppfSheafOfMul p).app (op T) z) =
        relativePicardRankOneNonspecialLocus p z := by
  simpa using preimage_relativePicardFppfRankOneNonspecialLocus p (𝟙 T) _ z (by simp)

/-- Formation of the rank-one nonspecial locus of an fppf section commutes with any change of
the test scheme, including nonflat morphisms. -/
-- Pull back the locus before simplifying the sheaf section.
@[simp↓]
theorem relativePicardFppfRankOneNonspecialLocus_map {T U : Over S}
    (g : U ⟶ T) (x : (relativePicardFppfSheaf p).obj.obj (op T)) :
    relativePicardFppfRankOneNonspecialLocus p ((relativePicardFppfSheaf p).obj.map g.op x) =
      g.left ⁻¹' relativePicardFppfRankOneNonspecialLocus p x := by
  ext u
  obtain ⟨V, a, _, ⟨v, rfl⟩, L, hL⟩ :=
    exists_relativePicardToFppfSheaf_app_eq_map_and_mem_range p
      ((relativePicardFppfSheaf p).obj.map g.op x) u
  have h₁ := (relativePicardToFppfSheafOfMul_app_mk p L).trans hL
  have h₂ := (by simpa only [← Functor.map_comp_apply, ← op_comp] using h₁ :
    (relativePicardToFppfSheafOfMul p).app (op V) (QuotientGroup.mk L) =
      (relativePicardFppfSheaf p).obj.map (a ≫ g).op x)
  have he := (preimage_relativePicardFppfRankOneNonspecialLocus p a _
    (QuotientGroup.mk L) h₁).trans (preimage_relativePicardFppfRankOneNonspecialLocus p
      (a ≫ g) x (QuotientGroup.mk L) h₂).symm
  exact Set.ext_iff.mp he v

end Locus

/-- The rank-one nonspecial locus of an fppf Picard section is open on its test scheme. -/
theorem isOpen_relativePicardFppfRankOneNonspecialLocus {T : Over (Spec (.of k))}
    (x : (relativePicardFppfSheaf f).obj.obj (op T)) :
    IsOpen (relativePicardFppfRankOneNonspecialLocus f x) := by
  refine isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_
  obtain ⟨U, g, hg, ⟨u, rfl⟩, a, ha⟩ :=
    exists_relativePicardToFppfSheaf_app_eq_map_and_mem_range f x t
  have hz := (relativePicardToFppfSheafOfMul_app_mk f a).trans ha
  have he := preimage_relativePicardFppfRankOneNonspecialLocus f g x (QuotientGroup.mk a) hz
  refine ⟨g.left '' relativePicardRankOneNonspecialLocus f (QuotientGroup.mk a), ?_,
    hg _ (isOpen_relativePicardRankOneNonspecialLocus (QuotientGroup.mk a)), ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨U, g, QuotientGroup.mk a, hz, v, hv, rfl⟩
  · exact ⟨u, Set.ext_iff.mp he u |>.mp ht, rfl⟩

/-- A Picard section is represented by a nonspecial divisor precisely when its rank-one
nonspecial locus is the entire test scheme. -/
theorem mem_range_nonspecialAbelMap_iff {T : Over (Spec (.of k))}
    (x : (relativePicardFppfSheaf f).obj.obj (op T)) :
    x ∈ (Subfunctor.range (nonspecialAbelMap k X)).obj (op T) ↔
      relativePicardFppfRankOneNonspecialLocus f x = Set.univ := by
  constructor
  · rintro ⟨⟨a⟩, rfl⟩
    rw [nonspecialAbelMap_app_apply, relativePicardFppfRankOneNonspecialLocus_app]
    simp
  · intro h
    rw [range_nonspecialAbelMap_eq_sheafify k X]
    have hc := Presheaf.imageSieve_mem (Scheme.fppfTopology.over (Spec (.of k)))
      (relativePicardToFppfSheaf f) x
    refine (Scheme.fppfTopology.over (Spec (.of k))).superset_covering ?_ hc
    intro U g hg
    obtain ⟨z, hz⟩ := hg
    obtain ⟨L, rfl⟩ := relativePicardAddPresheafMk_surjective f _ z
    have hL := (relativePicardToFppfSheafOfMul_app_mk f L).trans hz
    have he := preimage_relativePicardFppfRankOneNonspecialLocus f g x (QuotientGroup.mk L) hL
    rw [h, Set.preimage_univ] at he
    obtain ⟨a, ha⟩ := exists_map_nonspecialDivisorClass_eq k X he.symm
    refine ⟨ULift.up a, ?_⟩
    rw [nonspecialAbelMap_app_apply, ha]
    exact hL

/-- The inverse image of the nonspecial Abel chart by any fppf Picard section is open,
as tested by all maps from schemes over the ground field. -/
theorem exists_opens_nonspecialAbelMap {T : Over (Spec (.of k))}
    (x : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃ V : T.left.Opens, ∀ (W : Over (Spec (.of k))) (g : W ⟶ T),
      (∃ a : W ⟶ nonspecialDivisorScheme k X,
        (relativePicardFppfSheaf f).obj.map g.op x =
          (nonspecialAbelMap k X).app (op W) (ULift.up a)) ↔ Set.range g.left ⊆ V := by
  refine ⟨⟨_, isOpen_relativePicardFppfRankOneNonspecialLocus k X x⟩, fun W g ↦ ?_⟩
  have he := mem_range_nonspecialAbelMap_iff k X ((relativePicardFppfSheaf f).obj.map g.op x)
  rw [relativePicardFppfRankOneNonspecialLocus_map f g x, Set.preimage_eq_univ_iff] at he
  exact Iff.trans ⟨fun ⟨a, ha⟩ ↦ ⟨ULift.up a, ha.symm⟩, fun ⟨⟨a⟩, ha⟩ ↦ ⟨a, ha.symm⟩⟩ he

/-- The scheme cut out on a test scheme by a section of the Picard sheaf and the nonspecial Abel
chart is the open subscheme on the rank-one nonspecial locus. -/
theorem exists_isPullback_nonspecialAbelMap {T : Over (Spec (.of k))}
    (x : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃ (U : Over (Spec (.of k))) (i : U ⟶ T) (b : U ⟶ nonspecialDivisorScheme k X),
      IsOpenImmersion i.left ∧ Set.range i.left = relativePicardFppfRankOneNonspecialLocus f x ∧
      IsPullback (uliftYoneda.{u + 1}.map i) (uliftYoneda.{u + 1}.map b)
        ((uliftYonedaEquiv.{u + 1} (F := (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
          (X := T)).symm x)
          (nonspecialAbelMap k X) := by
  let V : T.left.Opens := ⟨_, isOpen_relativePicardFppfRankOneNonspecialLocus k X x⟩
  let U := Over.mk (V.ι ≫ T.hom)
  let i : U ⟶ T := Over.homMk V.ι rfl
  have hr : Set.range i.left = relativePicardFppfRankOneNonspecialLocus f x := V.range_ι
  have hi := (mem_range_nonspecialAbelMap_iff k X ((relativePicardFppfSheaf f).obj.map i.op x)).mpr
    (by rw [relativePicardFppfRankOneNonspecialLocus_map f i, Set.preimage_eq_univ_iff, hr])
  obtain ⟨⟨b⟩, hb⟩ := hi
  let φ := (uliftYonedaEquiv.{u + 1} (F := (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (X := T)).symm x
  have hφ {W : Over (Spec (.of k))} (a : W ⟶ T) :
      φ.app (op W) (ULift.up a) = (relativePicardFppfSheaf f).obj.map a.op x := by
    dsimp only [φ]
    -- The forgetful composite acts by the underlying map of sheaf sections.
    rw [uliftYonedaEquiv_symm_apply_app]
    rfl
  have hw : uliftYoneda.{u + 1}.map i ≫ φ = uliftYoneda.{u + 1}.map b ≫ nonspecialAbelMap k X := by
    apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map,
      uliftYonedaEquiv_uliftYoneda_map, hφ]
    exact hb.symm
  have hiOpen : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion V.ι)
  refine ⟨U, i, b, hiOpen, hr, ?_⟩
  refine (NatTrans.isPullback_of_preimage_range (uliftYoneda.map b) (uliftYoneda.map i)
    (nonspecialAbelMap k X) φ hw.symm ?_).flip
  ext ⟨W⟩ ⟨a⟩
  rw [Subfunctor.preimage_obj, Set.mem_preimage, hφ, mem_range_nonspecialAbelMap_iff,
    relativePicardFppfRankOneNonspecialLocus_map f a, Set.preimage_eq_univ_iff, ← hr]
  constructor
  · intro ha
    exact ⟨ULift.up ((overHomEquivOfIsOpenImmersion i).symm ⟨a, ha⟩),
      congrArg ULift.up (overHomEquivOfIsOpenImmersion_symm_comp i ⟨a, ha⟩)⟩
  · rintro ⟨⟨c⟩, hc⟩
    have ha : c ≫ i = a := congrArg ULift.down hc
    rw [← ha]
    exact Scheme.Hom.range_comp_subset_range c.left i.left

section Hilbert

attribute [local instance] isRepresentable_hilbertFunctor_curve

local notation "D₀" => relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (X.genus k)

/-- For a family of degree-genus divisors, equality in the Picard sheaf with the Abel class of a
nonspecial family forces equality of the families in the Hilbert scheme. -/
theorem representedAbelMapOfDegree_app_eq_nonspecialAbelMap_app_iff {T : Over (Spec (.of k))}
    (a : T ⟶ (hilbertFunctor f (X.genus k)).reprX) (b : T ⟶ nonspecialDivisorScheme k X) :
    (representedAbelMapOfDegree f D₀).app (op T) (ULift.up a) =
      (nonspecialAbelMap k X).app (op T) (ULift.up b) ↔
      a = b ≫ nonspecialDivisorSchemeι k X := by
  let z := (abelMap f).app (op (hilbertFunctor f (X.genus k)).reprX)
    (ULift.up ((D₀).homEquiv (𝟙 _)).val)
  have hz (a : T ⟶ (hilbertFunctor f (X.genus k)).reprX) : (relativePicardPresheaf f).map a.op z =
      (abelMap f).app (op T) (ULift.up ((D₀).homEquiv a).val) :=
    relativePicardPresheaf_map_abelMap_homEquiv_id f D₀ a
  rw [representedAbelMapOfDegree_app_apply, nonspecialAbelMap_app_apply, ← hz a]
  constructor
  · intro h
    have hl : relativePicardRankOneNonspecialLocus f ((relativePicardPresheaf f).map a.op z) =
        Set.univ := (locus_eq_of_image_eq f h).trans (by simp)
    obtain ⟨c, hc⟩ := exists_map_nonspecialDivisorClass_eq k X hl
    have hcb := relativePicardToFppfSheafOfMul_map_nonspecialDivisorClass_injective k X T
      ((congrArg ((relativePicardToFppfSheafOfMul f).app (op T)) hc).trans h)
    have ha := (D₀).homEquiv.injective
      ((existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ hl).unique
        (hz a).symm ((map_nonspecialDivisorClass_eq_abelMap k X c).symm.trans hc))
    exact ha.trans (congrArg (· ≫ nonspecialDivisorSchemeι k X) hcb)
  · rintro rfl
    rw [hz, map_nonspecialDivisorClass_eq_abelMap]

/-- The inverse image of the nonspecial Abel chart along the Hilbert Abel morphism is precisely
the open Hilbert subscheme of nonspecial divisors, over any field and as functors on all tests. -/
theorem isPullback_nonspecialDivisorSchemeι :
    IsPullback (uliftYoneda.{u + 1}.map (nonspecialDivisorSchemeι k X)) (𝟙 _)
      (representedAbelMapOfDegree f D₀) (nonspecialAbelMap k X) := by
  have := Over.mono_of_mono_left (nonspecialDivisorSchemeι k X)
  refine (NatTrans.isPullback_of_preimage_range (𝟙 _)
    (uliftYoneda.map (nonspecialDivisorSchemeι k X)) (nonspecialAbelMap k X)
    (representedAbelMapOfDegree f D₀) ?_ ?_).flip
  · ext W b
    exact ((representedAbelMapOfDegree_app_eq_nonspecialAbelMap_app_iff k X _ b.down).mpr rfl).symm
  · ext W ⟨a⟩
    constructor
    · rintro ⟨⟨b⟩, h⟩
      have he := (representedAbelMapOfDegree_app_eq_nonspecialAbelMap_app_iff k X a b).mp h.symm
      exact ⟨ULift.up b, congrArg ULift.up he.symm⟩
    · rintro ⟨⟨b⟩, h⟩
      have he : b ≫ nonspecialDivisorSchemeι k X = a := congrArg ULift.down h
      exact ⟨ULift.up b,
        ((representedAbelMapOfDegree_app_eq_nonspecialAbelMap_app_iff k X a b).mpr he.symm).symm⟩

/-- Restricting the represented Abel map of degree the genus to the nonspecial locus gives
an open immersion into the degree-genus Picard component, over any field. -/
theorem isOpenImmersion_nonspecialDivisorSchemeι_comp_abelMorphismOfDegree
    {P : Over (Spec (.of k))}
    (r : (relativePicardDegreeFppfSubfunctor f (X.genus k)).toFunctor.RepresentableBy P) :
    IsOpenImmersion ((nonspecialDivisorSchemeι k X) ≫ abelMorphismOfDegree f
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (X.genus k)) r).left := by
  let B := abelMorphismOfDegree f
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (X.genus k)) r
  let a := nonspecialDivisorSchemeι k X ≫ B
  let ζ := r.homEquiv a
  have he (W : Over (Spec (.of k))) (c : W ⟶ nonspecialDivisorScheme k X) :
      ((relativePicardDegreeFppfSubfunctor f (X.genus k)).toFunctor.map c.op ζ).val =
        (nonspecialAbelMap k X).app (op W) (ULift.up c) := by
    rw [← r.homEquiv_comp, show c ≫ a = (c ≫ nonspecialDivisorSchemeι k X) ≫ B from
      (Category.assoc c (nonspecialDivisorSchemeι k X) B).symm,
      homEquiv_comp_abelMorphismOfDegree_val]
    exact (representedAbelMapOfDegree_app_eq_nonspecialAbelMap_app_iff k X _ c).mpr rfl
  have h := Scheme.LocalRepresentability.isOpenImmersion_of_chart r ζ
    (fun {_} _ c d h ↦ congrArg ULift.down <|
      (mono_iff_injective ((nonspecialAbelMap k X).app _)).mp inferInstance <|
        (he _ c).symm.trans ((congrArg Subtype.val h).trans (he _ d)))
    (fun T _ x ↦ (exists_opens_nonspecialAbelMap k X x.val).imp fun _ h W _ g ↦ by
      rw [← h W g]
      exact exists_congr fun c ↦ by
        rw [← he W c]
        exact Subtype.ext_iff)
  simpa only [ζ, Equiv.symm_apply_apply] using h

end Hilbert

end TauCeti.AlgebraicGeometry
