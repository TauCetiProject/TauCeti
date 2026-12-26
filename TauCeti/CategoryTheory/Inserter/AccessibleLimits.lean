/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Accessible
public import Mathlib.CategoryTheory.Presentable.Retracts

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Inserter.Limits
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.Uniformization

/-!
# Inserters of accessible functors are accessible

Let `F G : K ⥤ L` be functors.

* Suppose that `K` is `κ`-accessible, that `L` is locally small, that `F` and `G` are `κ`-accessible
  and `F` preserves `κ`-presentable objects, and that for some infinite cardinal `lam < κ` the
  category `K` has and `F` and `G` preserve colimits of chains indexed by `lam`. Then `Inserter F G`
  is `κ`-accessible (`isCardinalAccessibleCategory_inserter`), and an object of it is
  `κ`-presentable exactly when its underlying object is (`isCardinalPresentable_inserter_iff`).
* If `K` and `L` are accessible categories and `F` and `G` are accessible functors, then
  `Inserter F G` is accessible (`isAccessibleCategory_inserter`), and so is its projection to `K`
  (`proj_isAccessible`).

The projection `Inserter.proj F G` also reflects isomorphisms, and it preserves the colimits of
`lam`-indexed chains; these are instances in Mathlib.

An object `E` of the inserter is the colimit of the objects over it with `κ`-presentable underlying
object: by `final_presentableProjection` its underlying object is the corresponding colimit in `K`,
and the projection reflects this colimit.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 4.1 and Corollary 9.2.
-/

public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {F G : K ⥤ L}

/-- The inserter is locally small if `K` is, since its projection to `K` is faithful. -/
instance locallySmall_inserter [LocallySmall.{w} K] : LocallySmall.{w} (Inserter F G) :=
  locallySmall_of_faithful (Inserter.proj F G)

/-- If `P` is a small class of objects of `K` and `L` is locally small, then the objects of the
inserter with underlying object in `P` form a small class. -/
instance small_inverseImage_proj (P : ObjectProperty K) [ObjectProperty.Small.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.Small.{w} (P.inverseImage (Inserter.proj F G)) :=
  small_of_surjective
    (α := Σ X : Subtype P, F.obj X.val ⟶ G.obj X.val)
    (f := fun ⟨X, f⟩ ↦ ⟨Inserter.mk (obj := X.val) f, X.property⟩)
    (fun E ↦ ⟨⟨⟨E.val.obj, E.property⟩, E.val.hom⟩, rfl⟩)

/-- If `P` is an essentially small class of objects of `K` and `L` is locally small, then the
objects of the inserter with underlying object in `P` form an essentially small class. -/
instance essentiallySmall_inverseImage_proj (P : ObjectProperty K)
    [ObjectProperty.EssentiallySmall.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.EssentiallySmall.{w} (P.inverseImage (Inserter.proj F G)) := by
  obtain ⟨Q, _, -, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  refine ⟨Q.inverseImage (Inserter.proj F G), inferInstance, fun E hE ↦ ?_⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hQ' E.obj hE
  exact ⟨Inserter.mk (obj := X) (F.map e.inv ≫ E.hom ≫ G.map e.hom),
    hX, ⟨Inserter.mkIso e⟩⟩

/-- If `K` has `κ`-filtered colimits and `F` preserves them, then the inserter of `F` and any `G`
has `κ`-filtered colimits. -/
instance hasCardinalFilteredColimits_inserter (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits (Inserter F G) κ where
  hasColimitsOfShape' J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- If `K` has `κ`-filtered colimits and `F` preserves them, then so does the projection of the
inserter of `F` and any `G`. -/
instance proj_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [F.IsCardinalAccessible κ] :
    (Inserter.proj F G).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- Every object `E` of the inserter is the colimit of the canonical diagram of the objects over `E`
with `κ`-presentable underlying object. The hypotheses are those of
`final_presentableProjection`. -/
theorem isDenseAt_presentableUnderlying (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (Λ : Type*) [LinearOrder Λ] [Nonempty Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G] :
    ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.isDenseAt E := by
  have := isCardinalFiltered_costructuredArrow κ Λ hΛ E
  have := final_presentableProjection κ Λ hΛ E
  have : HasColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ _
  have : PreservesColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  exact ⟨isColimitOfReflects (Inserter.proj F G)
    ((Functor.Final.isColimitWhiskerEquiv (presentableProjection κ E) _).symm
      ((isCardinalPresentable K κ).ι.denseAt E.obj))⟩

/-- Let `K` be `κ`-accessible, let `L` be locally small, let `F` and `G` be `κ`-accessible and let
`F` preserve `κ`-presentable objects. Suppose that for some infinite cardinal `lam < κ` the category
`K` has and `F` and `G` preserve colimits of `lam`-indexed chains. Then the objects of the inserter
with `κ`-presentable underlying object are `κ`-presentable, form an essentially small class, and
generate the inserter under `κ`-filtered colimits. -/
theorem isCardinalFilteredGenerator_presentableUnderlying
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((isCardinalPresentable K κ).inverseImage
      (Inserter.proj F G)).IsCardinalFilteredGenerator κ := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  have : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  refine ObjectProperty.IsCardinalFilteredGenerator.mk' (fun X hX ↦ ?_) (fun E ↦ ?_)
  · have : IsCardinalPresentable X.obj κ := hX
    exact inferInstanceAs (IsCardinalPresentable X κ)
  · have := isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
    have : ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.IsDense :=
      ⟨fun E ↦ isDenseAt_presentableUnderlying κ lam.ord.ToType hlam E⟩
    exact ⟨_, inferInstance, inferInstance, inferInstance,
      ⟨_, _, ((isCardinalPresentable K κ).inverseImage
        (Inserter.proj F G)).ι.denseAt E⟩, fun j ↦ j.left.property⟩

/-- Under the hypotheses of `isCardinalFilteredGenerator_presentableUnderlying`, the inserter of `F`
and `G` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_inserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (Inserter F G) κ where
  exists_generator := ⟨_, inferInstance,
    isCardinalFilteredGenerator_presentableUnderlying κ lam hlam₀ hlamκ⟩

/-- Under the hypotheses of `isCardinalFilteredGenerator_presentableUnderlying`, an object of the
inserter is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_inserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Inserter F G)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  -- Both sides are the values at `X` of the two classes of objects compared here.
  have h : isCardinalPresentable (Inserter F G) κ =
      (isCardinalPresentable K κ).inverseImage (Inserter.proj F G) := by
    rw [(isCardinalFilteredGenerator_presentableUnderlying
      κ lam hlam₀ hlamκ).isPresentable_eq_retractClosure, ObjectProperty.retractClosure_eq_self]
  exact iff_of_eq (congrFun h X)

/-- Under the hypotheses of `isCardinalFilteredGenerator_presentableUnderlying`, the projection of
the inserter preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (Inserter.proj F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mp hX

/-- The inserter of two accessible functors between accessible categories is accessible. -/
theorem isAccessibleCategory_inserter
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Inserter F G) := by
  let H : Bool → K ⥤ L := fun b => if b then G else F
  let _ : ∀ b, (H b).IsAccessible.{w} := fun b => by
    cases b
    · change F.IsAccessible.{w}
      infer_instance
    · change G.IsAccessible.{w}
      infer_instance
  obtain ⟨κ₀, _, hK₀, hL₀, hF₀, hP₀⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small H
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : IsCardinalAccessibleCategory L κ₀ := hL₀
  let _ : F.IsCardinalAccessible κ₀ := hF₀ false
  let _ : G.IsCardinalAccessible κ₀ := hF₀ true
  let _ : F.PreservesCardinalPresentable κ₀ := hP₀ false
  have : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  have : PreservesColimitsOfShape κ₀.ord.ToType F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  have : PreservesColimitsOfShape κ₀.ord.ToType G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : IsCardinalAccessibleCategory L κ := hκ₀κ.isCardinalAccessibleCategory L
  let _ : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F hκ₀κ.le
  let _ : G.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le G hκ₀κ.le
  let _ : F.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux F hκ₀κ (fun X hX =>
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable F κ₀ X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_inserter κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

/-- If `K` is an accessible category and `F` is an accessible functor, then the projection to `K` of
the inserter of `F` and any functor `G` is accessible. -/
theorem proj_isAccessible [IsAccessibleCategory.{w} K] [F.IsAccessible.{w}] :
    (Inserter.proj F G).IsAccessible.{w} := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} K
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := F)
  obtain ⟨κ, _, h₁, h₂⟩ : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), κ₁ ≤ κ ∧ κ₂ ≤ κ := by
    rcases le_total κ₁ κ₂ with h | h
    · exact ⟨κ₂, inferInstance, h, le_rfl⟩
    · exact ⟨κ₁, inferInstance, le_rfl, h⟩
  have := HasCardinalFilteredColimits.of_le (C := K) h₁
  have := Functor.isCardinalAccessible_of_le F h₂
  exact Functor.isAccessible_of_isCardinalAccessible (Inserter.proj F G) κ

end CategoryTheory.Inserter.Accessible
