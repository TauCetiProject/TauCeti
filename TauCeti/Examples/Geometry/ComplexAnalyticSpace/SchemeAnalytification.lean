/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Affine

/-!
# Examples of analytifications of open subschemes

The affine line `A¹` over `ℂ` is `Spec ℂ[X₀]`, presented here with the zero ideal, and `G_m` is its
principal open subscheme `D(X₀)`.

* The points of the analytification of `A¹` are the complex numbers, with their usual topology
  (`TauCeti.affineLineAnalytificationHomeomorph`).
* The analytification of `G_m` is, through the inclusion into that of `A¹`, the open subset
  `ℂ ∖ {0}` (`TauCeti.image_range_map_multiplicativeGroup`), as a ringed space.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti

/-- The affine line `Spec ℂ[X₀]`, as a complex scheme locally of finite type. -/
abbrev complexAffineLine : LocallyOfFiniteTypeComplexScheme.{u} :=
  Ideal.specQuotient (n := 1) ⊥

/-- The open subset `G_m = D(X₀)` of the affine line. -/
abbrev multiplicativeGroupOpens : complexAffineLine.{u}.obj.left.Opens :=
  PrimeSpectrum.basicOpen (ULift.up (Ideal.Quotient.mk ⊥ (MvPolynomial.X 0)))

/-- Every point of `ℂ¹` lies in the zero locus of the zero ideal. -/
private theorem zeroLocus_toHolomorphic_bot : closedAnalyticSubspace.zeroLocus
    (Ideal.toHolomorphic (⊥ : Ideal (MvPolynomial (Fin 1) ℂ))) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Ideal.mem_zeroLocus_toHolomorphic_iff.mpr fun p hp ↦ by
    rw [Ideal.mem_bot.mp hp, map_zero]

/-- **The analytification of the affine line is `ℂ` with its usual topology.** -/
def affineLineAnalytificationHomeomorph :
    (complexSchemeAnalytification.obj complexAffineLine.{u}).obj.left ≃ₜ ℂ :=
  (Ideal.specQuotientAnalytificationHomeomorph ⊥).trans <| Homeomorph.ulift.trans <|
    (Homeomorph.setCongr zeroLocus_toHolomorphic_bot).trans <| (Homeomorph.Set.univ _).trans <|
      (Homeomorph.Set.univ _).trans <| Homeomorph.funUnique (Fin 1) ℂ

/-- The homeomorphism of the analytification of the affine line with `ℂ` is the coordinate. -/
theorem affineLineAnalytificationHomeomorph_apply
    (x : (complexSchemeAnalytification.obj complexAffineLine.{u}).obj.left) :
    affineLineAnalytificationHomeomorph x =
      (Ideal.specQuotientAnalytificationHomeomorph ⊥ x).down.val.val 0 :=
  (rfl)

/-- The analytification of `G_m ⟶ A¹` has image `ℂ ∖ {0}`. -/
theorem image_range_map_multiplicativeGroup :
    affineLineAnalytificationHomeomorph '' Set.range (complexSchemeAnalytification.map
      (complexAffineLine.{u}.ofRestrict multiplicativeGroupOpens)).hom.left.base = {0}ᶜ := by
  have h : Set.range (complexSchemeAnalytification.map
      (complexAffineLine.{u}.ofRestrict multiplicativeGroupOpens)).hom.left.base =
      affineLineAnalytificationHomeomorph ⁻¹' {0}ᶜ := by
    refine (Ideal.range_map_ofRestrict_basicOpen ⊥ (MvPolynomial.X 0)).trans (Set.ext fun x ↦ ?_)
    simp [affineLineAnalytificationHomeomorph_apply]
  rw [h, Set.image_preimage_eq _ affineLineAnalytificationHomeomorph.surjective]

/-- The analytification of `G_m` is, as a complex analytic space, the open subspace of the
analytification of `A¹` over `G_m`. -/
example : complexSchemeAnalytification.obj (complexAffineLine.{u}.restrict
      multiplicativeGroupOpens) ≅ (complexSchemeAnalytification.obj complexAffineLine).restrict
        (complexSchemeAnalytification.preimageOpens multiplicativeGroupOpens) :=
  complexSchemeAnalytification.isoRestrict _ (complexAffineLine.opensRange_ofRestrict _)

end TauCeti
