/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Nonvanishing, pullbacks and connectedness

A section nonvanishing on the image of a morphism trivializes the pullback, as used in
the construction of a pencil. On a reduced connected scheme a nonzero section whose
nonvanishing locus is closed is nowhere vanishing. This lets the component-degree
argument pass from a closed cover to the whole scheme.

## References

* The Stacks Project, proof of [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
* The section-lifting lemma `exists_support_subset_nonvanishingLocus_of_mk_pullback_eq_one`
  generalizes the argument in `IntersectionNumber.ExceptionalCurve.Twist` adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Contraction.lean)
  (Apache-2.0).
-/

public section
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf
variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- A section generating on the image of a morphism trivializes the pullback. -/
theorem mk_pullback_eq_one_of_range_subset_nonvanishingLocus (L : InvertibleSheaf X)
    {Y : Scheme.{u}} (f : Y ⟶ X) (z : Γ(L.obj, ⊤))
    (hz : Set.range f ⊆ L.obj.nonvanishingLocus z) :
    LineBundleClass.mk ((pullback f).obj L) = 1 := by
  apply (mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mpr
  -- pullback_obj_obj holds by rfl, so the pulled-back section already has the required
  -- type. Rewriting the module alone would break the dependency of the section on it.
  refine ⟨f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge z, ?_⟩
  refine (f.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) z).trans ?_
  exact (Scheme.Hom.preimage_eq_top_iff_range_subset _ _).mpr hz

/-- If restriction is surjective, triviality on the closed subscheme cut out by `I` gives
a single global section generating at every point of the subscheme. -/
theorem exists_support_subset_nonvanishingLocus_of_mk_pullback_eq_one
    (I : X.IdealSheafData)
    (hs : Function.Surjective (I.subschemeι.pullbackSectionsLE
      L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge))
    (h : LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1) :
    ∃ z : Γ(L.obj, ⊤), (I.support : Set X) ⊆ L.obj.nonvanishingLocus z := by
  obtain ⟨g, hg⟩ := (mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp h
  obtain ⟨z, hz⟩ :=
    I.subschemeι.exists_preimage_nonvanishingLocus_eq_of_surjective_pullbackSectionsLE L hs g
  rw [hg] at hz
  refine ⟨z, ?_⟩
  rw [← I.range_subschemeι]
  exact (Scheme.Hom.preimage_eq_top_iff_range_subset _ _).mp hz

/-- A nonzero section on a reduced preconnected scheme is nowhere vanishing
if its nonvanishing locus is closed. -/
theorem nonvanishingLocus_eq_top_of_isClosed [PreconnectedSpace X] [IsReduced X]
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) (hc : IsClosed (L.obj.nonvanishingLocus s : Set X)) :
    L.obj.nonvanishingLocus s = ⊤ := by
  have hn := (Opens.ne_bot_iff_nonempty _).mp
    ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).not.mpr hs)
  rw [← SetLike.coe_set_eq, Opens.coe_top]
  exact IsClopen.eq_univ ⟨hc, (L.obj.nonvanishingLocus s).isOpen⟩ hn

end TauCeti.AlgebraicGeometry.InvertibleSheaf
