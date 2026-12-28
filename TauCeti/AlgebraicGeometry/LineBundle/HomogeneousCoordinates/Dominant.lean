/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# A dominant morphism from the generic fibre of a flat base change of an integral scheme

Let `A` be an integral scheme, `s` sections of a line bundle `L` on `A` without common zero, and
`p : A' ⟶ A` a flat morphism with a lift `Φ` of sections from `L` to a sheaf of modules `M'` on
`A'`. There is a quasi-compact scheme-theoretically dominant morphism `ξ : T ⟶ A'` at which the
sections `Φ (s j)` have homogeneous coordinates that are each zero or a unit, with one of them
equal to `1`. The proof takes for `ξ` the base change of `Spec κ(η) ⟶ A`, `η` the generic point,
along `p`, from the generic fibre `T` of `p` (Mathlib's `IsSchemeTheoreticallyDominant.pullbackSnd`:
base change of a scheme-theoretically dominant morphism along a flat one; quasi-compactness from
Mathlib's `quasiCompact_of_noetherianSpace_source`). The coordinates of `Spec κ(η) ⟶ A` come from
the field `κ(η)`, so they can be normalized
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_normalized_of_field`) and pulled
back.

Such a morphism, with such coordinates, is meant as the input of a later result: that sections of
high tensor powers are spanned by the monomials in the coordinate sections (one half of Serre's
theorem), which is not in this file.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isSchemeTheoreticallyDominant_isHomogeneousCoordinates`:
  a quasi-compact scheme-theoretically dominant `ξ : T ⟶ A'` with coordinates for the `Φ (s j)`
  that are each zero or a unit, one of them `1`.

## Provenance

Adapted from `New.Variety.exists_dominant_baseChange_point` in
`src/Lib/General/Geometry/SerreTheorem.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A A' : Scheme.{u}} {ι : Type*}

/-- **A dominant morphism from the generic fibre of a flat base change.** Let `A` be an integral
scheme, `s` sections of a line bundle `L` on `A` without common zero, and `p : A' ⟶ A` a flat
morphism with a lift `Φ` of sections from `L` to a sheaf `M'` on `A'`. Then there is a
quasi-compact scheme-theoretically dominant morphism `ξ : T ⟶ A'` at which the sections `Φ (s j)`
have homogeneous coordinates `v j` that are each zero or a unit, with `v i = 1` for some `i`. The
proof takes the base change of `Spec κ(η) ⟶ A` along `p`, from the generic fibre. -/
theorem exists_isSchemeTheoreticallyDominant_isHomogeneousCoordinates [IsIntegral A]
    (p : A' ⟶ A) [Flat p] (L : InvertibleSheaf A) {M' : A'.Modules} {Φ : Γ(L.obj, ⊤) → Γ(M', ⊤)}
    (hΦ : p.IsSectionLift L.obj M' Φ) (s : ι → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (T : Scheme.{u}) (ξ : T ⟶ A') (v : ι → Γ(T, ⊤)) (i : ι),
      QuasiCompact ξ ∧ IsSchemeTheoreticallyDominant ξ ∧
        ξ.IsHomogeneousCoordinates M' (Φ ∘ s) v ∧ v i = 1 ∧ ∀ j, v j = 0 ∨ IsUnit (v j) := by
  -- `ζ : Spec κ(η) ⟶ A`, with its source written as the spectrum of the field `κ(η)`
  let ζ : Spec (.of (A.residueField (genericPoint A))) ⟶ A := A.fromSpecResidueField _
  have : IsDominant ζ := isDominant_fromSpecResidueField_genericPoint
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  obtain ⟨v₀, h₀⟩ := ζ.exists_isHomogeneousCoordinates_of_isLocalRing L s
  obtain ⟨v₁, i, h₁, hi, hv₁⟩ := h₀.exists_normalized_of_field hs
  -- pull the coordinates back to the generic fibre and push the sections along `Φ`
  have h₂ := h₁.comp (pullback.fst ζ p)
  rw [pullback.condition] at h₂
  refine ⟨_, pullback.snd ζ p, _, i, inferInstance, inferInstance,
    h₂.comp_isSectionLift hΦ, (congrArg _ hi).trans (map_one _), fun j ↦ ?_⟩
  rcases hv₁ j with h | h
  · exact Or.inl ((congrArg _ h).trans (map_zero _))
  · exact Or.inr (h.map _)

end AlgebraicGeometry.Scheme.Hom
