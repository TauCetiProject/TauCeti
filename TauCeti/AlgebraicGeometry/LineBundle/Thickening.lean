/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.TwoCharts

/-!
# Lifting line bundles on a scheme covered by two affine opens

The theorem `LineBundleClass.pullback_surjective_of_two_affine_opens` lifts line-bundle
classes through a nilpotent thickening covered by two affine opens with affine intersection.
It is the rank-one case of `FiniteLocallyFreeSheaf.FixedRank.exists_lift_of_two_affine_opens`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- A nilpotent thickening covered by two affine opens with affine intersection admits a
lift of every line-bundle class on its closed subscheme. -/
theorem pullback_surjective_of_two_affine_opens
    {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i] (hnil : IsNilpotent i.ker)
    {U V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
    (hcover : U ⊔ V = ⊤) : Function.Surjective (pullback i) := by
  intro c
  obtain ⟨L, rfl⟩ := mk_surjective c
  obtain ⟨F, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.FixedRank.exists_lift_of_two_affine_opens i hnil
    hU hV hUV hcover ((InvertibleSheaf.toFixedRankOne X).obj L)
  refine ⟨mk ((FiniteLocallyFreeSheaf.FixedRank.toInvertible S).obj F), ?_⟩
  rw [pullback_mk, mk_eq_mk_iff]
  exact ⟨eqToIso (by simp) ≪≫
    (FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X 1 ⋙ ObjectProperty.ι _).mapIso e⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
