/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.RingTheory.PicardGroup.Localization

/-!
# Nonvanishing sections on affine opens

A generator of the localized section module spreads to a nowhere-vanishing section on a
basic open.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- If the localized section module is free, some basic open cut out by a member of the
submonoid has a nowhere-vanishing section of the line bundle. -/
theorem exists_basicOpen_generator {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (S : Submonoid Γ(Y, U))
    [Module.Free (Localization S) (LocalizedModule S Γ(L.obj, U))] :
    ∃ r ∈ S, ∃ e : Γ(L.obj, Y.basicOpen r), L.obj.nonvanishingLocus e = Y.basicOpen r := by
  let := L.invertible_sections_of_isAffineOpen hU
  obtain ⟨r, hr, e, he⟩ :=
    Module.Invertible.exists_bijective_localizedModuleMap_toSpanSingleton (N := Γ(L.obj, U)) S
  let A := Γ(Y, Y.basicOpen r)
  let j := L.obj.basicOpenRestrict r
  have := hU.isLocalization_basicOpen r
  have := L.obj.isLocalizedModule_basicOpenRestrict hU r
  have hs := (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (Algebra.linearMap Γ(Y, U) A) j).mpr he
  rw [IsLocalizedModule.map_toSpanSingleton] at hs
  exact ⟨r, hr, j e, nonvanishingLocus_eq_of_surjective_smul L (hU.basicOpen r) (j e) hs.surjective⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
