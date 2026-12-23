/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Global generation under pullback

The pullback `f^* L` of a globally generated line bundle `L` along any morphism of schemes `f`
is globally generated. The result applies to the bundled `InvertibleSheaf.pullback` functor,
so globally generated line bundles can be transported to any scheme over their base.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.pullback`: pullbacks of globally
  generated line bundles are globally generated.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top`:
  pullbacks of a generating family of sections generate the pulled-back line bundle.
* `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus_pullback_iff_of_span_eq_top`:
  when the pulled-back sections over an open span, pointwise generation descends along pullback.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y : Scheme.{u}}

/-- The pullback of a globally generated line bundle along any morphism of schemes is globally
generated. -/
theorem IsGloballyGenerated.pullback {L : InvertibleSheaf Y} (hL : L.IsGloballyGenerated)
    (f : X ⟶ Y) : ((InvertibleSheaf.pullback f).obj L).IsGloballyGenerated := by
  obtain ⟨σ⟩ := isGloballyGenerated_iff_nonempty_generatingSections.mp hL
  -- The functor is rebound with its type as a functor between categories of sheaves of modules,
  -- where `SheafOfModules.GeneratingSections.map` seeks its colimit-preservation instance.
  let F : SheafOfModules Y.ringCatSheaf ⥤ SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.pullback f
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  exact isGloballyGenerated_iff_nonempty_generatingSections.mpr
    ⟨σ.map F (Scheme.Modules.pullbackObjUnitIso f).symm⟩

/-- Pulling back a generating family of sections gives a generating family of the pulled-back
line bundle. -/
theorem iSup_nonvanishingLocus_pullbackSectionsLE_eq_top {ι : Type*} (L : InvertibleSheaf Y)
    (s : ι → Γ(L.obj, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (f : X ⟶ Y) :
    ⨆ i, ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
      (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i)) = ⊤ := by
  -- The sheaf underlying `(InvertibleSheaf.pullback f).obj L` is `(Scheme.Modules.pullback f).obj
  -- L.obj` by definition (`pullback_obj_obj` holds by `rfl`). Rewriting with that equation is
  -- ill-typed, since the pulled-back sections depend on it, so the goal is restated instead.
  change ⨆ i, ((Scheme.Modules.pullback f).obj L.obj).nonvanishingLocus _ = ⊤
  simpa only [f.nonvanishingLocus_pullbackSectionsLE, top_inf_eq] using
    f.iSup_preimage_eq_top hcover

/-- **Global generation over an open.** The restriction of a line bundle `L` to an open subscheme
`U` is globally generated exactly when every point of `U` lies in the nonvanishing locus of a
section of `L` over `U`. -/
theorem isGloballyGenerated_pullback_ι_iff (L : InvertibleSheaf X) (U : X.Opens) :
    ((InvertibleSheaf.pullback U.ι).obj L).IsGloballyGenerated ↔
      ∀ x ∈ U, ∃ s : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus s := by
  -- Sections of `L` over `U` are the global sections of its restriction to `U`, and the
  -- nonvanishing locus of a restricted section is the preimage of the original one.
  have hloc (s : Γ(L.obj, U)) :
      ((Scheme.Modules.pullback U.ι).obj L.obj).nonvanishingLocus
        (U.ι.pullbackSectionsLE L.obj U ⊤ (by simp) s) = U.ι ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  rw [isGloballyGenerated_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := (L.obj.bijective_pullbackSectionsLE_ι U ⊤ rfl).surjective t
    exact ⟨s, (hloc s).le ht⟩
  · obtain ⟨s, hs⟩ := h x.val x.property
    exact ⟨U.ι.pullbackSectionsLE L.obj U ⊤ (by simp) s, (hloc s).ge hs⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules

/-- If the pullbacks of sections of an invertible sheaf over `U` span over `Γ(Y, g ⁻¹ᵁ U)`,
some section over `g ⁻¹ᵁ U` generates at `y` exactly when some original section over `U`
generates at `g y`. -/
theorem exists_mem_nonvanishingLocus_pullback_iff_of_span_eq_top {X Y : Scheme.{u}}
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (g : Y ⟶ X) (U : X.Opens) (y : Y)
    (hspan : Submodule.span Γ(Y, g ⁻¹ᵁ U) (Set.range (g.pullbackSections M U)) = ⊤) :
    (∃ t : Γ((pullback g).obj M, g ⁻¹ᵁ U), y ∈ ((pullback g).obj M).nonvanishingLocus t) ↔
      ∃ s : Γ(M, U), g y ∈ M.nonvanishingLocus s := by
  constructor
  · rintro ⟨t, ht⟩
    have hle := nonvanishingLocus_le_iSup_of_mem_span
      (g.pullbackSections M U) t (hspan.symm ▸ Submodule.mem_top)
    obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp (hle ht)
    rw [g.nonvanishingLocus_pullbackSections, Scheme.Hom.mem_preimage] at hs
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨g.pullbackSections M U s, ?_⟩
    rwa [g.nonvanishingLocus_pullbackSections, Scheme.Hom.mem_preimage]

end AlgebraicGeometry.Scheme.Modules
