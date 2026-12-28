/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing.Twist

/-!
# Twists of section rings on projective spectra

Let `F / k` be an algebraic function field, `σ` a `k`-automorphism of `F`, `u ∈ Fˣ`, and `D`, `D'`
divisors with `D' = σ • D - div u`. The twist `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ`
(`TauCeti.Divisor.sectionRingTwistGraded`) is a graded isomorphism of section rings
`⨁ₙ L(nD) ≅ ⨁ₙ L(nD')`, with inverse the twist by `σ⁻¹` and `(σ⁻¹ u)⁻¹`. So it induces an
isomorphism of projective spectra `Proj (⨁ₙ L(nD')) ≅ Proj (⨁ₙ L(nD))`. No positivity or
generation hypothesis on `D` is needed.

## Main definitions

* `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso`: the isomorphism of projective spectra
  of section rings induced by the twist by `σ` and `u`.

## Main results

* `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso_hom` and
  `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso_inv`: its two directions are `Proj.map` of
  the twist by `σ` and `u` and of the twist by `σ⁻¹` and `(σ⁻¹ u)⁻¹`.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first Lemma.
-/

public section

open CategoryTheory

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

namespace AlgebraicGeometry

open Divisor

variable (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (u : Fˣ) {D D' : Divisor k F}
  (hD : D' = σ • D - principal hF u)

/-- **The twist by `σ` and `u` on projective spectra**: for `D' = σ • D - div u`, the isomorphism
`Proj (⨁ₙ L(nD')) ≅ Proj (⨁ₙ L(nD))` induced by the graded isomorphism
`∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ` of section rings, whose inverse is the twist by `σ⁻¹` and
`(σ⁻¹ u)⁻¹`. -/
noncomputable def sectionRingTwistProjIso :
    Proj (sectionRingGrade D') ≅ Proj (sectionRingGrade D) :=
  Proj.mapIso (sectionRingTwistGraded hF σ u hD)
    (sectionRingTwistGraded hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹
      (eq_inv_smul_sub_principal σ hF u hD))
    (fun p ↦ by rw [sectionRingTwistGraded_apply, sectionRingTwistGraded_apply,
      sectionRingTwist_sectionRingTwist_inv])
    (fun p ↦ by rw [sectionRingTwistGraded_apply, sectionRingTwistGraded_apply,
      sectionRingTwist_inv_sectionRingTwist])

/-- The isomorphism `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso` is `Proj.map` of the
twist. -/
@[simp]
theorem sectionRingTwistProjIso_hom :
    (sectionRingTwistProjIso hF σ u hD).hom =
      Proj.map (sectionRingTwistGraded hF σ u hD)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun p ↦
          ⟨sectionRingTwist hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹
            (eq_inv_smul_sub_principal σ hF u hD) p, by
          rw [sectionRingTwistGraded_apply, sectionRingTwist_sectionRingTwist_inv]⟩) :=
  Proj.mapIso_hom _ _ _ _

/-- The inverse of `TauCeti.AlgebraicGeometry.sectionRingTwistProjIso` is `Proj.map` of the twist
by `σ⁻¹` and `(σ⁻¹ u)⁻¹`. -/
@[simp]
theorem sectionRingTwistProjIso_inv :
    (sectionRingTwistProjIso hF σ u hD).inv =
      Proj.map (sectionRingTwistGraded hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹
          (eq_inv_smul_sub_principal σ hF u hD))
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun p ↦
          ⟨sectionRingTwist hF σ u hD p, by
            rw [sectionRingTwistGraded_apply, sectionRingTwist_inv_sectionRingTwist]⟩) :=
  Proj.mapIso_inv _ _ _ _

end AlgebraicGeometry

end TauCeti
