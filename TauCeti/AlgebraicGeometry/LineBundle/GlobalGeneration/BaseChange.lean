/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-!
# Detecting global generation after a change of scalars

When the degree-zero cohomology comparison is surjective, every section after base change
is a linear combination of pulled-back sections. If a section after base change generates
the fibre at a point, at least one pulled-back section also generates it. Thus when the map
of schemes is surjective, global generation descends.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

noncomputable section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))

/-- If degree-zero cohomology base change is surjective and the pulled-back bundle is generated
at `y`, a section of the original bundle generates at `g y`. -/
theorem exists_mem_nonvanishingLocus_of_cohomologyBaseChange_surjective
    (L : InvertibleSheaf X) (hbc : Function.Surjective (cohomologyBaseChange H L.obj 0))
    (y : Y) (hy : ∃ s : Γ(((pullback g).obj L).obj, ⊤),
      y ∈ ((pullback g).obj L).obj.nonvanishingLocus s) :
    ∃ s : Γ(L.obj, ⊤), g y ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨s, hs⟩ := hy
  let j := Y.fromSpecResidueField y
  obtain ⟨t, ht⟩ := exists_pullbackSectionsLE_pullbackSections_ne_zero H L.obj hbc
    j j.preimage_top.ge s ((mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
      s (Opens.mem_top y)).mp hs)
  have ht' := (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
    (g.pullbackSections L.obj ⊤ t) (Opens.mem_top y)).mpr ht
  rw [g.nonvanishingLocus_pullbackSections] at ht'
  exact ⟨t, ht'⟩

/-- Global generation descends along a surjective Cartesian projection when the canonical
comparison on global sections is surjective. The ring map need not be flat. -/
theorem isGloballyGenerated_of_cohomologyBaseChange_surjective [Surjective g]
    (L : InvertibleSheaf X) (hbc : Function.Surjective (cohomologyBaseChange H L.obj 0))
    (hL : ((pullback g).obj L).IsGloballyGenerated) : L.IsGloballyGenerated := by
  apply isGloballyGenerated_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := g.surjective x
  exact exists_mem_nonvanishingLocus_of_cohomologyBaseChange_surjective H L hbc y
    (isGloballyGenerated_iff.mp hL y)

include H in
/-- With flat change of scalars and surjective projection, global generation of a line bundle
is equivalent to global generation after base change. -/
theorem isGloballyGenerated_pullback_iff [Module.Flat R A] [Surjective g] [CompactSpace X]
    [QuasiSeparatedSpace X] (L : InvertibleSheaf X) :
    ((pullback g).obj L).IsGloballyGenerated ↔ L.IsGloballyGenerated :=
  ⟨isGloballyGenerated_of_cohomologyBaseChange_surjective H L
    (bijective_cohomologyBaseChange_zero H L.obj).surjective, fun h ↦ h.pullback g⟩

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
