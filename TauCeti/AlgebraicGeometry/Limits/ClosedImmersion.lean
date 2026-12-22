/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Closed immersions at a finite stage

A finite type morphism of quasi-compact quasi-separated schemes that becomes a closed
immersion over an affine-transition inverse limit is a closed immersion at a finite stage.
The proof combines `IsLimit.exists_isFinite_baseChange` and
`IsLimit.exists_mono_pullbackMap`. This is the closed-immersion clause of the Stacks Project,
Tag 01ZP.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

/-- A locally finite type stage morphism between quasi-compact quasi-separated schemes that
becomes a closed immersion over a cofiltered limit with affine transition maps is a closed
immersion at some stage over the starting stage. -/
theorem exists_isClosedImmersion_baseChange
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i₀ : I}
    {X₀ Y₀ : Over (D.obj i₀)} (f₀ : X₀ ⟶ Y₀)
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    (hf : IsClosedImmersion ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (a : i ⟶ i₀), IsClosedImmersion ((Over.pullback (D.map a)).map f₀).left := by
  obtain ⟨hfin, hmono⟩ := (IsClosedImmersion.iff_isFinite_and_mono _).mp hf
  obtain ⟨i, a, hfinite⟩ := hc.exists_isFinite_baseChange f₀ hfin
  let P := MorphismProperty.monomorphisms Scheme.{u}
  have h := (P.pullbackMap_iff_overPullbackMap (c.π.app i₀) f₀).mpr hmono
  let := (MorphismProperty.monomorphisms.iff _).mp h
  obtain ⟨j, b, hstage⟩ := hc.exists_mono_pullbackMap f₀.left (Over.w f₀)
  have hj : Mono ((Over.pullback (D.map b)).map f₀).left :=
    (P.pullbackMap_iff_overPullbackMap (D.map b) f₀).mp hstage
  obtain ⟨k, ka, kb, he⟩ := IsCofiltered.cospan a b
  refine ⟨k, ka ≫ a, (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨?_, ?_⟩⟩
  · rw [D.map_comp]
    exact MorphismProperty.overPullbackMap_comp (@IsFinite) (D.map ka) (D.map a) f₀ hfinite
  · rw [he, D.map_comp]
    exact MorphismProperty.overPullbackMap_comp P (D.map kb) (D.map b) f₀ hj

/-- If there is a closed immersion between the pullbacks of two schemes to a cofiltered
limit, there is a later stage at which the base changes of the schemes admit a closed
immersion. Over the original stage, both schemes are quasi-compact and quasi-separated,
the source is locally of finite type, and the target is locally of finite presentation. -/
theorem exists_isClosedImmersion_at_stage
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [hDaff : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    [hDcompact : ∀ i, CompactSpace (D.obj i)] [hDqs : ∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {i : I} {A B : Over (D.obj i)}
    [hAqc : QuasiCompact A.hom] [hAqs : QuasiSeparated A.hom] [hAft : LocallyOfFiniteType A.hom]
    [hBqc : QuasiCompact B.hom] [hBqs : QuasiSeparated B.hom]
    [hBfp : LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : IsClosedImmersion u.left) :
    ∃ (j : I) (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
        IsClosedImmersion v.left := by
  obtain ⟨j, f, h⟩ := hc.exists_overPullback_map_comp_eq u
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff u f).mp h
  have hbase : IsClosedImmersion ((Over.pullback (c.π.app j)).map v).left := by
    rw [(Iso.eq_comp_inv ((Over.pullbackCompIsoOfEq (c.w f)).app B)).mpr hv]
    exact (MorphismProperty.overPullback_comp_hom_iff (@IsClosedImmersion) (c.w f) u).2 hu
  have hft : LocallyOfFiniteType v.left := by
    have : LocallyOfFiniteType (v.left ≫ ((Over.pullback (D.map f)).obj B).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp v.left ((Over.pullback (D.map f)).obj B).hom
  obtain ⟨k, g, hg⟩ := hc.exists_isClosedImmersion_baseChange v hbase
  exact ⟨k, g ≫ f, (MorphismProperty.exists_overPullback_comp_iff
    (@IsClosedImmersion) (D.map_comp g f).symm).2 ⟨_, hg⟩⟩

end CategoryTheory.Limits.IsLimit
