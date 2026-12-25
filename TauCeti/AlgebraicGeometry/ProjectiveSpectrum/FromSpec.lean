/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Affine opens inside a standard open of `Proj`

Let `W` be an affine open of `Proj 𝒜` contained in the standard open `D₊(t)`. The inclusion
`Spec Γ(Proj 𝒜, W) ⟶ Proj 𝒜` factors through the chart `Spec 𝒜_(t) ⟶ Proj 𝒜` by the ring map
that restricts a fraction `a / tⁿ` to `W`
(`AlgebraicGeometry.Proj.fromSpec_eq_SpecMap_awayToSection_awayι`).
-/

public section

open CategoryTheory HomogeneousLocalization

universe u

namespace AlgebraicGeometry.Proj

/-- An affine open `W` contained in the standard open `D₊(t)` maps to `Proj 𝒜` through the chart
`Spec 𝒜_(t)`, by the ring map that restricts a fraction `a / tⁿ` to `W`. -/
theorem fromSpec_eq_SpecMap_awayToSection_awayι
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {t : A} {d : ℕ} (ht : t ∈ 𝒜 d) (hd : 0 < d) {W : (Proj 𝒜).Opens} (hW : IsAffineOpen W)
    (h : W ≤ Proj.basicOpen 𝒜 t) :
    hW.fromSpec = Spec.map (Proj.awayToSection 𝒜 t ≫ (Proj 𝒜).presheaf.map (homOfLE h).op) ≫
      Proj.awayι 𝒜 t ht hd := by
  have : IsIso W.toSpecΓ := by rw [← hW.isoSpec_hom]; infer_instance
  rw [← cancel_epi W.toSpecΓ, hW.toSpecΓ_fromSpec]
  -- `toSpecΓ_SpecMap_awayToSection_appLE_awayι` for the identity of `Proj 𝒜`
  have := Proj.toSpecΓ_SpecMap_awayToSection_appLE_awayι (𝟙 (Proj 𝒜)) ht hd (V := W) h
  rw [Category.comp_id] at this
  refine this.symm.trans ?_
  congr 3

end AlgebraicGeometry.Proj
