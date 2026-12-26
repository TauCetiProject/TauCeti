/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.FiberwiseIsomorphism
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Recognizing a Weierstrass model over a local ring from its closed fibre

`WeierstrassCurve.isIso_of_reduction` recognizes a Weierstrass model of a proper flat
finitely presented family over a local ring. The map is an isomorphism if it is one
on the closed fibre, even when the reduced cubic is singular.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
  (W : WeierstrassCurve R) {π : X ⟶ Spec (.of R)} [IsProper π] [Flat π]
  [LocallyOfFinitePresentation π] {g : Y ⟶ X} {q : Y ⟶ Spec (.of (IsLocalRing.ResidueField R))}
  (H : IsPullback g q π (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))

include H in
/-- Let `f` be a morphism from a proper flat finitely presented family over a local ring
to the projective model of `W`. If its restriction `l` to the closed fibre is an
isomorphism, then `f` is an isomorphism. -/
theorem isIso_of_reduction (f : X ⟶ W.projModel) (hf : f ≫ W.projModelOver = π)
    (l : Y ⟶ (W.map (IsLocalRing.residue R)).projModel)
    (hl : l ≫ W.projModelBaseChange (IsLocalRing.residue R) = g ≫ f)
    (hlq : l ≫ (W.map (IsLocalRing.residue R)).projModelOver = q)
    [IsIso l] : IsIso f := by
  let ρ := IsLocalRing.residue R
  have : Flat (f ≫ W.projModelOver) := hf ▸ inferInstance
  have : LocallyOfFinitePresentation (f ≫ W.projModelOver) := hf ▸ inferInstance
  have : IsProper (f ≫ W.projModelOver) := hf ▸ inferInstance
  have := IsProper.of_comp f W.projModelOver
  have := locallyOfFinitePresentation_of_comp f W.projModelOver
  apply f.isIso_of_isIso_pullback_closedFiber W.projModelOver
  unfold Scheme.Hom.fiberι
  exact MorphismProperty.pullback_snd_pullback_fst_of_isPullback
    (P := MorphismProperty.isomorphisms _) (specLocalResidueFieldIso (.of R)).inv
    ((Iso.inv_comp_eq _).mpr (specLocalResidueFieldIso_hom_fromSpecResidueField (.of R)).symm) H
    (W.isPullback_projModelBaseChange ρ) hf hl hlq (MorphismProperty.isomorphisms.infer_property l)

end WeierstrassCurve
