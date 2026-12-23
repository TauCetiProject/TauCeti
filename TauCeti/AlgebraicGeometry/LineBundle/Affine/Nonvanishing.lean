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
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Nonvanishing sections on affine opens

A generator of the localized section module spreads to a nowhere-vanishing section on a
basic open. On a scheme with complementary opens `A` and `B`, with `A` affine, a line bundle
has a global section that is nonzero at a given point of `A` and vanishes on `B`
(`AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus_le_of_isCompl`).
-/

public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace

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

namespace AlgebraicGeometry.Scheme.Modules

/-- If `A` and `B` are complementary opens of a scheme, with `A` affine, then a line bundle has a
global section that does not vanish at a given point of `A` and vanishes on `B`. For the structure
sheaf, `AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_isCompl` gives a global function with basic
open exactly `A`, without assuming `A` affine. -/
theorem exists_mem_nonvanishingLocus_le_of_isCompl {V : Scheme.{u}} (M : V.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V M] {A B : V.Opens}
    (hA : IsAffineOpen A) (hAB : IsCompl A B) {y : V} (hy : y ∈ A) :
    ∃ g : Γ(M, ⊤), y ∈ M.nonvanishingLocus g ∧ M.nonvanishingLocus g ≤ A := by
  obtain ⟨t, ht⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen M hA hy
  have : Subsingleton Γ(M, A ⊓ B) := by
    rw [hAB.inf_eq_bot]
    exact Module.subsingleton Γ(V, ⊥) _
  obtain ⟨g, ⟨hgA, hgB⟩, -⟩ := M.isSheaf.existsUnique_gluing_sup t (0 : Γ(M, B))
    (Subsingleton.elim _ _)
  -- The nonvanishing locus of the glued section meets `A` in that of `t`, and misses `B`.
  have hA' := congrArg M.nonvanishingLocus hgA
  have hB' := congrArg M.nonvanishingLocus hgB
  rw [nonvanishingLocus_map] at hA' hB'
  rw [nonvanishingLocus_zero] at hB'
  refine ⟨M.presheaf.map (homOfLE hAB.sup_eq_top.ge).op g, ?_, fun z hz ↦ ?_⟩
  · rw [nonvanishingLocus_map, top_inf_eq]
    exact (hA'.ge ht).2
  · rw [nonvanishingLocus_map, top_inf_eq] at hz
    refine (Opens.mem_sup.mp (hAB.sup_eq_top.ge (Opens.mem_top z))).resolve_right fun hzB ↦ ?_
    exact hB'.le ⟨hzB, hz⟩

end AlgebraicGeometry.Scheme.Modules
