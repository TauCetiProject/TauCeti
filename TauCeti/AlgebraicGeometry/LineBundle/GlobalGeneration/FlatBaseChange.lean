/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-!
# Nonvanishing sections under flat base change

Let `R → S` be a flat ring map, `X` a quasi-compact quasi-separated scheme over `R` and
`g : Y = X ×_R S ⟶ X` the base change. For a line bundle `L` on `X`, the pullbacks of the global
sections of `L` span the global sections of `g^* L` over `S`
(`AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_of_isPullback`). The sections of
`g^* L` in this span have nonvanishing loci contained in the union of the generators'
nonvanishing loci, by `Scheme.Modules.nonvanishingLocus_le_iSup_of_mem_span`. Thus if a
section of `g^* L` does not vanish at `y`, neither does some pulled-back section of `L`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections`).

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections`: after
  flat base change, a point at which some global section of the pulled-back line bundle does not
  vanish lies in the nonvanishing locus of a pulled-back global section.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of S)} {g : Y ⟶ X}

/-- **Nonvanishing pulled-back sections after flat base change.** Let `g : Y = X ×_R S ⟶ X` be the
base change of a quasi-compact quasi-separated scheme along a flat ring map `R → S`, and `L` a line
bundle on `X`. A point `y` of `Y` at which some global section of `g^* L` does not vanish already
lies in the nonvanishing locus of the pullback of a global section of `L`. -/
theorem exists_mem_nonvanishingLocus_pullbackSections [Module.Flat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (L : InvertibleSheaf X) {y : Y}
    (t : Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤))
    (hy : y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t) :
    ∃ s : Γ(L.obj, ⊤),
      y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
        (g.pullbackSections L.obj ⊤ s) := by
  let : X.Over (Spec (.of R)) := ⟨fX⟩
  let : Y.Over (Spec (.of S)) := ⟨fY⟩
  have hspan := g.span_range_pullbackSections_over_functions_of_isPullback
    (R := R) (S := S) L.obj H (U := ⊤)
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ)
  obtain ⟨s, hs⟩ :=
    (L.obj.exists_mem_nonvanishingLocus_pullback_iff_of_span_eq_top g ⊤ y hspan).mp ⟨t, hy⟩
  refine ⟨s, ?_⟩
  rwa [g.nonvanishingLocus_pullbackSections, Scheme.Hom.mem_preimage]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
