/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Global generation descends along flat base change

Let `X` be a quasi-compact quasi-separated scheme over a commutative ring `R`, let `R → S` be a
flat ring map and let `g : Y = X ×_R S ⟶ X` be the base change. This file proves that a line
bundle `L` on `X` is globally generated as soon as its pullback `g^* L` is, provided `g` is
surjective; for a faithfully flat `R → S`, for instance a field extension `K / k`, the base change
`g` is surjective, so `L` is globally generated exactly when `g^* L` is.

The proof reads global generation pointwise.
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections` finds
a pulled-back global section of `L` that generates wherever a global section of `g^* L`
generates. Surjectivity of `g` supplies such a point over every point of `X`.

On line-bundle classes this says that global generation of a class on `X` can be tested after any
faithfully flat base change, in particular after any extension of the ground field. It is the
input that makes semiampleness over a field independent of the ground field
(`TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_isPullback`).

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.of_pullback`: for flat `R → S`
  and surjective `g`, global generation of `g^* L` implies that of `L`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_pullback_iff_of_isPullback`: for
  faithfully flat `R → S`, `g^* L` is globally generated exactly when `L` is;
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsGloballyGenerated.of_pullback` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.isGloballyGenerated_pullback_iff_of_isPullback`: the
  same statements for line-bundle classes.

## References

* The Stacks Project, Lemma 30.5.2 (Tag 02KH), flat base change of cohomology, here of global
  sections.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7, for globally generated sheaves, and
  Proposition III.9.3, flat base change.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

namespace InvertibleSheaf

variable [CompactSpace X] [QuasiSeparatedSpace X]

include H in
/-- **Global generation descends along flat surjective base change.** Let `X` be a quasi-compact
quasi-separated scheme over `R`, let `R → S` be flat and let `g : Y = X ×_R S ⟶ X` be the base
change, assumed surjective. If the pullback `g^* L` of a line bundle `L` on `X` is globally
generated, then so is `L`. -/
theorem IsGloballyGenerated.of_pullback [Module.Flat R S] [Surjective g] {L : InvertibleSheaf X}
    (h : ((InvertibleSheaf.pullback g).obj L).IsGloballyGenerated) : L.IsGloballyGenerated := by
  rw [isGloballyGenerated_iff] at h ⊢
  intro x
  obtain ⟨y, rfl⟩ := g.surjective x
  let e := eqToIso (pullback_obj_obj g L)
  obtain ⟨t, ht⟩ := h y
  have hnv : ∃ t' : Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤),
      y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t' := by
    rw [g.preimage_top]
    exact ⟨e.hom.app ⊤ t, by rwa [nonvanishingLocus_hom_app e]⟩
  obtain ⟨t', ht'⟩ := hnv
  obtain ⟨s, hs⟩ := exists_mem_nonvanishingLocus_pullbackSections H L t' ht'
  exact ⟨s, by rwa [g.nonvanishingLocus_pullbackSections, Scheme.Hom.mem_preimage] at hs⟩

include H in
/-- **Global generation is tested after faithfully flat base change.** Let `X` be a quasi-compact
quasi-separated scheme over `R`, let `R → S` be faithfully flat, for instance a field extension,
and let `g : Y = X ×_R S ⟶ X` be the base change. A line bundle `L` on `X` is globally generated
exactly when its pullback `g^* L` is. -/
theorem isGloballyGenerated_pullback_iff_of_isPullback [Module.FaithfullyFlat R S]
    {L : InvertibleSheaf X} :
    ((InvertibleSheaf.pullback g).obj L).IsGloballyGenerated ↔ L.IsGloballyGenerated := by
  -- `Spec S ⟶ Spec R` is surjective since `R → S` is faithfully flat, hence so is its base
  -- change `g`.
  have : Surjective g :=
    MorphismProperty.of_isPullback H.flip (inferInstanceAs (Surjective (Spec.algebraMap R S)))
  exact ⟨IsGloballyGenerated.of_pullback H, fun h ↦ h.pullback g⟩

end InvertibleSheaf

namespace LineBundleClass

variable [CompactSpace X] [QuasiSeparatedSpace X]

include H in
/-- **Global generation of classes descends along flat surjective base change.** Let `X` be a
quasi-compact quasi-separated scheme over `R`, let `R → S` be flat and let `g : Y = X ×_R S ⟶ X`
be the base change, assumed surjective. If the pullback of a class `a` on `X` is globally
generated, then so is `a`. -/
theorem IsGloballyGenerated.of_pullback [Module.Flat R S] [Surjective g] {a : LineBundleClass X}
    (h : (LineBundleClass.pullback g a).IsGloballyGenerated) : a.IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, isGloballyGenerated_mk_iff] at h
  exact isGloballyGenerated_mk_iff.mpr (InvertibleSheaf.IsGloballyGenerated.of_pullback H h)

include H in
/-- **Global generation of classes is tested after faithfully flat base change.** Let `X` be a
quasi-compact quasi-separated scheme over `R`, let `R → S` be faithfully flat, for instance a field
extension, and let `g : Y = X ×_R S ⟶ X` be the base change. A class `a` on `X` is globally
generated exactly when its pullback to `Y` is. -/
theorem isGloballyGenerated_pullback_iff_of_isPullback [Module.FaithfullyFlat R S]
    {a : LineBundleClass X} :
    (LineBundleClass.pullback g a).IsGloballyGenerated ↔ a.IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, isGloballyGenerated_mk_iff, isGloballyGenerated_mk_iff]
  exact InvertibleSheaf.isGloballyGenerated_pullback_iff_of_isPullback H

end LineBundleClass

end TauCeti.AlgebraicGeometry
