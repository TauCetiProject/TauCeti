/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

/-!
# Local isomorphisms and sections through points

For an unramified morphism the images of Zariski-local sections are open, so such sections
through all points of the source give charts for a local isomorphism. This criterion relates
the local structure of an étale morphism to coverings by open subschemes of the base.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- An unramified morphism is a local isomorphism if and only if every point of its source
lies on a section over an open subscheme of the target. -/
theorem isLocalIso_iff_exists_section {X Y : Scheme.{u}} (f : X ⟶ Y) [Unramified f] :
    IsLocalIso f ↔
      ∀ x : X, ∃ (U : Y.Opens) (s : U.toScheme ⟶ X), s ≫ f = U.ι ∧ x ∈ Set.range s := by
  constructor
  · intro hf x
    obtain ⟨V, hx, hV⟩ := hf.exists_isOpenImmersion x
    let j := V.ι ≫ f
    refine ⟨j.opensRange, j.isoOpensRange.inv ≫ V.ι, ?_, ?_⟩
    · rw [Category.assoc]
      exact j.isoOpensRange_inv_comp
    · refine ⟨j.isoOpensRange.hom ⟨x, hx⟩, ?_⟩
      refine (Hom.comp_apply j.isoOpensRange.hom (j.isoOpensRange.inv ≫ V.ι) ⟨x, hx⟩).symm.trans ?_
      rw [Iso.hom_inv_id_assoc]
      exact V.ι_apply ⟨x, hx⟩
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, s, hs, hx⟩ := h x
    have hsf : IsOpenImmersion (s ≫ f) := hs ▸ inferInstance
    have : IsOpenImmersion s :=
      MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Unramified) _ f inferInstance hsf
    refine ⟨s.opensRange, hx, ?_⟩
    rw [← s.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

end AlgebraicGeometry.Scheme.Hom
