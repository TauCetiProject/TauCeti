/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange

/-!
# Nonvanishing sections under flat base change

Let `R → S` be a flat ring map, `X` a quasi-compact quasi-separated scheme over `R` and
`g : Y = X ×_R S ⟶ X` the base change. For a line bundle `L` on `X`, the pullbacks of the global
sections of `L` span the global sections of `g^* L` over `S`
(`AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_of_isPullback`). The sections of
`g^* L` vanishing at a point `y` of `Y` form an `S`-submodule, so if some global section of
`g^* L` does not vanish at `y`, neither does the pullback of some global section of `L`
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
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (Opposite.op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module S Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap S Γ(Y, g ⁻¹ᵁ ⊤))
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hspan := Scheme.Hom.span_range_pullbackSections_of_isPullback (R := R) (S := S)
    (X := X) (Y := Y) g L.obj H (U := ⊤)
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ)
  by_contra! h
  -- The sections of `g^* L` vanishing at `y` form an `S`-submodule containing the pullbacks.
  have hy' : y ∈ g ⁻¹ᵁ ⊤ := _root_.trivial
  refine Submodule.span_induction (p := fun t _ ↦
      y ∉ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t)
    (fun _ hs ↦ ?_) ?_ (fun t₁ t₂ _ _ h₁ h₂ ↦ ?_) (fun c t _ ht ↦ ?_)
    (hspan ▸ Submodule.mem_top (x := t)) hy
  · obtain ⟨s, rfl⟩ := hs
    exact h s
  · exact fun h₀ ↦ (Scheme.Modules.nonvanishingLocus_zero
      (M := (Scheme.Modules.pullback g).obj L.obj) (g ⁻¹ᵁ ⊤)).le h₀
  · rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hy', not_not]
      at h₁ h₂ ⊢
    rw [map_add, h₁, h₂, add_zero]
  · rw [← IsScalarTower.algebraMap_smul Γ(Y, g ⁻¹ᵁ ⊤) c t, Scheme.Modules.nonvanishingLocus_smul]
    exact fun hc ↦ ht hc.2

end TauCeti.AlgebraicGeometry.InvertibleSheaf
