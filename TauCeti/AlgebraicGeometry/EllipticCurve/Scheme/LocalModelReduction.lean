/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.FiberwiseIsomorphism
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Recognizing a Weierstrass model over a local ring from its closed fibre
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti

universe u

namespace WeierstrassCurve

private theorem isIso_pullback_snd_of_reduction {S T T' X Y X' Y' : Scheme.{u}}
    {x : X ⟶ S} {y : Y ⟶ S} {a : T ⟶ S} {a' : T' ⟶ S} (e : T ≅ T') (ha : e.hom ≫ a' = a)
    {u : X' ⟶ X} {p : X' ⟶ T} (hX : IsPullback u p x a)
    {v : Y' ⟶ Y} {q : Y' ⟶ T} (hY : IsPullback v q y a)
    {f : X ⟶ Y} {l : X' ⟶ Y'} [IsIso l] (hf : f ≫ y = x)
    (hl : l ≫ v = u ≫ f) (hlq : l ≫ q = p) :
    IsIso (pullback.snd f (pullback.fst y a')) := by
  have h : IsPullback u l f v := .of_bot (by rw [hlq, hf]; exact hX) hl.symm hY
  have hs : IsIso (pullback.snd f v) := h.isoPullback_inv_snd ▸ inferInstance
  have h' : IsPullback v (q ≫ e.hom) y a' := hY.of_iso (.refl _) (.refl _) e (.refl _)
    (by simp) (by simp) (by simp) (by simpa using ha.symm)
  exact MorphismProperty.pullback_snd_of_comp_eq (P := MorphismProperty.isomorphisms _)
    f v h'.isoPullback.inv h'.isoPullback_inv_fst hs

variable {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
  (W : WeierstrassCurve R) {π : X ⟶ Spec (.of R)} [IsProper π] [SmoothOfRelativeDimension 1 π]
  [GeometricallyIntegral π] {g : Y ⟶ X} {q : Y ⟶ Spec (.of (IsLocalRing.ResidueField R))}
  (H : IsPullback g q π (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))

include H in
/-- An isomorphism with a smooth Weierstrass equation on the residue field lifts to an
isomorphism for a given morphism to the cubic over the local ring. -/
theorem isElliptic_and_isIso_of_reduction (f : X ⟶ W.projModel) (hf : f ≫ W.projModelOver = π)
    (l : Y ⟶ (W.map (IsLocalRing.residue R)).projModel)
    (hl : l ≫ W.projModelBaseChange (IsLocalRing.residue R) = g ≫ f)
    (hlq : l ≫ (W.map (IsLocalRing.residue R)).projModelOver = q)
    (hW : (W.map (IsLocalRing.residue R)).IsElliptic) [IsIso l] : W.IsElliptic ∧ IsIso f := by
  let ρ := IsLocalRing.residue R
  have hΔ := (isElliptic_iff _).mp hW
  rw [map_Δ] at hΔ
  have : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_of_map_unit ρ W.Δ hΔ)
  refine ⟨this, ?_⟩
  have : SmoothOfRelativeDimension 1 (f ≫ W.projModelOver) := hf ▸ inferInstance
  have : GeometricallyIntegral (f ≫ W.projModelOver) := hf ▸ inferInstance
  have : IsProper (f ≫ W.projModelOver) := hf ▸ inferInstance
  apply f.isIso_of_isIso_closedFiber_of_smooth_curves W.projModelOver
  exact isIso_pullback_snd_of_reduction (specLocalResidueFieldIso (.of R))
    (specLocalResidueFieldIso_hom_fromSpecResidueField (.of R)) H
    (W.isPullback_projModelBaseChange ρ) hf hl hlq

end WeierstrassCurve
