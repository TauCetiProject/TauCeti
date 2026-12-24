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
  let e := eqToIso (pullback_obj_obj f L)
  refine ⟨e.symm.hom.app ⊤ (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge z), ?_⟩
  rw [Scheme.Modules.nonvanishingLocus_hom_app e.symm,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top]
  exact top_unique fun x _ ↦ f.mem_preimage.mpr (hz ⟨x, rfl⟩)

/-- A nonzero section on a reduced preconnected scheme is nowhere vanishing
if its nonvanishing locus is closed. -/
theorem nonvanishingLocus_eq_top_of_isClosed [PreconnectedSpace X] [IsReduced X]
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) (hc : IsClosed (L.obj.nonvanishingLocus s : Set X)) :
    L.obj.nonvanishingLocus s = ⊤ := by
  have hn : (L.obj.nonvanishingLocus s : Set X).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    exact fun h ↦ hs ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).mp (SetLike.coe_injective h))
  exact SetLike.coe_injective (IsClopen.eq_univ ⟨hc, (L.obj.nonvanishingLocus s).isOpen⟩ hn)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
