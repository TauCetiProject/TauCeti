/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Accessible.Basic
public import TauCeti.CategoryTheory.Inserter.Small

import Mathlib.CategoryTheory.Inserter.Limits
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Presentable.Uniformization
import TauCeti.SetTheory.Cardinal.HasCardinalLT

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
  (`isAccessible_proj`).

The projection `Inserter.proj F G` also reflects isomorphisms, and it preserves the colimits of
`lam`-indexed chains; these are instances in Mathlib.

An object `E` of the inserter is the colimit of the objects over it with `κ`-presentable underlying
object: by `final_presentableProjection` its underlying object is the corresponding colimit in `K`,
and the projection reflects this colimit.

The formal argument is modelled on Joël Riou's proof for comma categories in
`Mathlib/CategoryTheory/Presentable/Comma.lean` (`Comma.isCardinalAccessibleCategory`).

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 4.1 and Corollary 9.2.
-/

public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {F G : K ⥤ L}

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
instance isCardinalAccessible_proj (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [F.IsCardinalAccessible κ] :
    (Inserter.proj F G).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- Let `K` be `κ`-accessible, let `F` and `G` be `κ`-accessible and let `F` preserve
`κ`-presentable objects. Suppose that `K` has and `F` and `G` preserve colimits of chains indexed by
a nonempty well-ordered type `Λ` without maximum and with fewer than `κ` elements. Then every object
`E` of the inserter is the colimit of the canonical diagram of the objects over `E` with
`κ`-presentable underlying object. -/
theorem isDenseAt_ι_inverseImage_proj (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (Λ : Type*) [LinearOrder Λ] [Nonempty Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G)
    [IsCardinalAccessibleCategory K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G] :
    ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.isDenseAt E := by
  have := final_presentableProjection κ Λ hΛ E
  let P := isCardinalPresentable K κ
  let Q := P.inverseImage (Inserter.proj F G)
  let D := CostructuredArrow.proj Q.ι E ⋙ Q.ι
  -- The underlying diagram of `D` is the canonical diagram of `E.obj`, restricted along a final
  -- functor.
  have : PreservesColimitsOfShape (CostructuredArrow P.ι E.obj) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  have : PreservesColimit (D ⋙ Inserter.proj F G) F :=
    inferInstanceAs (PreservesColimit
      (presentableProjection κ E ⋙ CostructuredArrow.proj P.ι E.obj ⋙ P.ι) F)
  let c : Cocone (D ⋙ Inserter.proj F G) := (Inserter.proj F G).mapCocone
    ((Functor.LeftExtension.mk (𝟭 _) Q.ι.rightUnitor.inv).coconeAt E)
  have hD : IsColimit c := (Functor.Final.isColimitWhiskerEquiv (presentableProjection κ E) _).symm
    (P.ι.denseAt E.obj)
  have : HasColimit (D ⋙ Inserter.proj F G) := ⟨⟨_, hD⟩⟩
  have : PreservesColimit D (Inserter.proj F G) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitCoconeOfPreserves hD) hD
  have : ReflectsColimit D (Inserter.proj F G) := reflectsColimit_of_reflectsIsomorphisms _ _
  exact ⟨isColimitOfReflects (Inserter.proj F G) hD⟩

/-- Let `K` be `κ`-accessible, let `L` be locally small, let `F` and `G` be `κ`-accessible and let
`F` preserve `κ`-presentable objects. Suppose that for some infinite cardinal `lam < κ` the category
`K` has and `F` and `G` preserve colimits of `lam`-indexed chains. Then the objects of the inserter
with `κ`-presentable underlying object are `κ`-presentable and generate the inserter under
`κ`-filtered colimits. -/
theorem isCardinalFilteredGenerator_inverseImage_proj
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((isCardinalPresentable K κ).inverseImage
      (Inserter.proj F G)).IsCardinalFilteredGenerator κ := by
  have hlam := Cardinal.hasCardinalLT_ord_toType_iff.2 hlamκ
  have : Nonempty lam.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hlam₀).ne'
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  have : ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.IsDense :=
    ⟨fun E ↦ isDenseAt_ι_inverseImage_proj κ lam.ord.ToType hlam E⟩
  have := isCardinalFiltered_costructuredArrow (F := F) (G := G) κ lam.ord.ToType hlam
  refine IsCardinalFilteredGenerator.of_isDense_ι _ κ fun X hX ↦ ?_
  have : IsCardinalPresentable X.obj κ := hX
  exact inferInstanceAs (IsCardinalPresentable X κ)

/-- Under the hypotheses of `isCardinalFilteredGenerator_inverseImage_proj`, the inserter of `F`
and `G` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_inserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (Inserter F G) κ where
  exists_generator := ⟨_, inferInstance,
    isCardinalFilteredGenerator_inverseImage_proj κ lam hlam₀ hlamκ⟩

/-- Under the hypotheses of `isCardinalFilteredGenerator_inverseImage_proj`, an object of the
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
    rw [(isCardinalFilteredGenerator_inverseImage_proj
      κ lam hlam₀ hlamκ).isPresentable_eq_retractClosure, ObjectProperty.retractClosure_eq_self]
  exact iff_of_eq (congrFun h X)

/-- Under the hypotheses of `isCardinalFilteredGenerator_inverseImage_proj`, the projection of
the inserter preserves `κ`-presentable objects. -/
theorem preservesCardinalPresentable_proj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [LocallySmall.{w} L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (Inserter.proj F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mp hX

/-- The inserter of two accessible functors between accessible categories is accessible. -/
instance isAccessibleCategory_inserter
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Inserter F G) := by
  have (j : Bool) : (cond j F G).IsAccessible.{w} :=
    match j with
    | true => ‹F.IsAccessible.{w}›
    | false => ‹G.IsAccessible.{w}›
  obtain ⟨κ₀, κ, _, _, hκ₀κ, -, _, _, _, h₁, h₂, h₃⟩ :=
    IsCardinalAccessibleCategory.exists_lt_uniformization_of_small (fun j : Bool ↦ cond j F G) 0
  have : PreservesColimitsOfShape κ₀.ord.ToType F := h₁ true
  have : PreservesColimitsOfShape κ₀.ord.ToType G := h₁ false
  have : F.IsCardinalAccessible κ := h₂ true
  have : G.IsCardinalAccessible κ := h₂ false
  have : F.PreservesCardinalPresentable κ := h₃ true
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_inserter κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ⟩

/-- If `K` is an accessible category and `F` is an accessible functor, then the projection to `K` of
the inserter of `F` and any functor `G` is accessible. -/
instance isAccessible_proj [IsAccessibleCategory.{w} K] [F.IsAccessible.{w}] :
    (Inserter.proj F G).IsAccessible.{w} := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} K
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := F)
  obtain ⟨κ, _, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ₁ κ₂
  have := HasCardinalFilteredColimits.of_le (C := K) h₁.le
  have := Functor.isCardinalAccessible_of_le F h₂.le
  exact Functor.isAccessible_of_isCardinalAccessible (Inserter.proj F G) κ

end CategoryTheory.Inserter.Accessible
