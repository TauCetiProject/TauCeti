/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Ample

/-!
# Fpqc descent of relative ampleness

An invertible sheaf on a scheme over an arbitrary base is relatively ample if its pullback
along a faithfully flat quasi-compact base change is relatively ample. In particular, when a
polarised scheme and its line bundle descend, the descended bundle retains its relative
ampleness. No properness, finite presentation, or Noetherian hypothesis is needed.

Over an affine base, refine the cover by a surjective étale morphism from an affine scheme.
Relative ampleness upstairs gives absolute ampleness after this refinement, and faithfully
flat descent of absolute ampleness applies. Restricting to affine opens of the original base
then gives the relative statement.

## References

* The Stacks Project, Tag 0D3C, relative ampleness is fpqc local on the base, stated there
  more generally for algebraic spaces and covering families.
* A. Grothendieck, *EGA IV*, Proposition 2.7.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X Y S S' : Scheme.{u}} {f : X ⟶ S} {f' : Y ⟶ S'} {g : Y ⟶ X} {p : S' ⟶ S}
  {a : LineBundleClass X}

/-- Over an affine base, a line-bundle class is ample if its pullback is relatively ample
after a flat, surjective, quasi-compact base change. The covering scheme need not be affine. -/
theorem IsRelativelyAmple.isAmple_of_isPullback_of_surjective_of_flat [IsAffine S]
    [Flat p] [Surjective p] [QuasiCompact p]
    (h : (LineBundleClass.pullback g a).IsRelativelyAmple f')
    (H : IsPullback g f' f p) : a.IsAmple := by
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace p
  -- A finite affine refinement of the cover reduces to faithfully flat ring descent.
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  obtain ⟨T, q, hsurj, hetale, haffine⟩ := S'.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  have : Surjective q := hsurj
  have : Etale q := hetale
  have : IsAffine T := haffine
  let r := pullback.fst f' q
  let t := pullback.snd f' q
  have hT := (isRelativelyAmple_iff_isAmple _ _).mp
    (h.of_isPullback (IsPullback.of_hasPullback f' q))
  rw [pullback_comp] at hT
  have H' : IsPullback (r ≫ g) t f (q ≫ p) :=
    (IsPullback.of_hasPullback f' q).paste_horiz H
  -- Present the affine bases by their spectra without changing the total schemes.
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := (q ≫ p).appTop.hom.toAlgebra
  have : Module.FaithfullyFlat Γ(S, ⊤) Γ(T, ⊤) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (q ≫ p)).mp
      ⟨inferInstance, inferInstance⟩
  have Hspec : IsPullback (r ≫ g) (t ≫ T.isoSpec.hom) (f ≫ S.isoSpec.hom)
      (Spec.map (q ≫ p).appTop) :=
    H'.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec S.isoSpec
      (by simp) (by simp) (by simp) (Scheme.isoSpec_hom_naturality _).symm
  exact IsAmple.of_isPullback_of_faithfullyFlat (R := Γ(S, ⊤)) (S := Γ(T, ⊤)) (by
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using Hspec) hT

/-- Relative ampleness descends along a flat, surjective, quasi-compact base change over an
arbitrary base. This retains the positivity of a descended polarisation. -/
theorem IsRelativelyAmple.of_isPullback_of_surjective_of_flat
    [Flat p] [Surjective p] [QuasiCompact p]
    (h : (LineBundleClass.pullback g a).IsRelativelyAmple f') (H : IsPullback g f' f p) :
    a.IsRelativelyAmple f where
  isAmple_pullback U hU := by
    have : IsAffine U := hU
    have : Surjective (p ∣_ U) := MorphismProperty.of_isPullback
      (isPullback_morphismRestrict p U).flip inferInstance
    have hle : f' ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.w]
    have H' := Scheme.Hom.isPullback_resLE H le_rfl le_rfl (inf_eq_right.mpr hle).symm
    simp only [Scheme.Hom.resLE_eq_morphismRestrict] at H'
    have h' := h.morphismRestrict (p ⁻¹ᵁ U)
    apply IsRelativelyAmple.isAmple_of_isPullback_of_surjective_of_flat (H := H')
    simpa only [pullback_comp, Scheme.Hom.resLE_comp_ι] using h'

/-- Relative ampleness can be tested after a flat, surjective, quasi-compact base change. -/
theorem isRelativelyAmple_pullback_iff_of_isPullback [Flat p] [Surjective p] [QuasiCompact p]
    (H : IsPullback g f' f p) : (pullback g a).IsRelativelyAmple f' ↔ a.IsRelativelyAmple f :=
  ⟨fun h ↦ h.of_isPullback_of_surjective_of_flat H, fun h ↦ h.of_isPullback H⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
