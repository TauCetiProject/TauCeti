/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Cubic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FromSections.FunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Charts
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BirationalGenusOne
import TauCeti.AlgebraicGeometry.LineBundle.RatioDegree
import TauCeti.AlgebraicGeometry.Curves.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# The cubic morphism on the closed fibre of a genus-one family

The inverse image of the affine chart omits the marked point alone, so the map is nonconstant.
The first coordinate pulls back to a ratio of sections of a degree-two line bundle. Its
degree bound and the genus-one criterion in `WeierstrassCurve` identify the closed fibre with
the resulting cubic and show that the cubic is nonsingular.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {X : Scheme.{u}} {π : X ⟶ Spec (.of R)} {s : Spec (.of R) ⟶ X} (hs : s ≫ π = 𝟙 _)

include hs in
private theorem preimage_eq_compl_singleton_on_closedFiber {Y : Scheme.{u}} {g : Y ⟶ X}
    {f : Y ⟶ Spec (.of (IsLocalRing.ResidueField R))}
    (H : IsPullback g f π (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) (D : X.Opens)
    (hD : ∀ q, π q = IsLocalRing.closedPoint R → (q ∈ D ↔ q ≠ s (IsLocalRing.closedPoint R))) :
    ∃ a : Y, ∀ q : Y, q ∈ g ⁻¹ᵁ D ↔ q ≠ a := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have hr := range_fst_of_isPullback_residue H
  obtain ⟨a, ha⟩ : s (IsLocalRing.closedPoint R) ∈ Set.range g :=
    hr.ge (section_apply hs _)
  refine ⟨a, fun q ↦ ?_⟩
  rw [Scheme.Hom.mem_preimage, hD _ (hr.le ⟨q, rfl⟩), ← ha, g.isClosedEmbedding.injective.ne_iff]

/-- If the weight-one section cuts out the marked point on the closed genus-one fibre,
the induced morphism of that fibre to the Weierstrass cubic is an isomorphism and the
reduced equation is elliptic. -/
theorem isElliptic_and_isIso_closedFiber_projModelMapOfSections [IsSeparated π]
    [SmoothOfRelativeDimension 1 π]
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ X}
    [IsProper (Y ↘ Spec (.of (IsLocalRing.ResidueField R)))]
    [GeometricallyConnected (Y ↘ Spec (.of (IsLocalRing.ResidueField R)))]
    (H : IsPullback g (Y ↘ _) π (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (hg : Module.finrank (IsLocalRing.ResidueField R)
      (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1)
    (W : WeierstrassCurve R) (φ : R →+* Γ(X, ⊤)) (u : Γ(X, ⊤))
    (z : Γ((sectionDivisorLineBundle hs 1).obj, ⊤))
    (x : Γ(tensorPow (sectionDivisorLineBundle hs 1).obj 2, ⊤))
    (y : Γ(tensorPow (sectionDivisorLineBundle hs 1).obj 3, ⊤))
    (hz : ∀ q, π q = IsLocalRing.closedPoint R →
      (q ∈ (sectionDivisorLineBundle hs 1).obj.nonvanishingLocus z ↔
        q ≠ s (IsLocalRing.closedPoint R))) :
    let L := sectionDivisorLineBundle hs 1
    let v := weierstrassPoleCoordinates u z x y
    let ρ := IsLocalRing.residue R
    ∀ (h : W.SectionEquation (L.objTensorPow 3) v φ)
      (hgen : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤)
      (f : Y ⟶ (W.map ρ).projModel) [f.IsOver (Spec (.of (IsLocalRing.ResidueField R)))],
      f ≫ W.projModelBaseChange ρ = g ≫ W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen →
        (W.map ρ).IsElliptic ∧ IsIso f := by
  intro L v ρ h hgen f _ hf
  let k := IsLocalRing.ResidueField R
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k Y
  have := Scheme.IsCurveOver.nontrivial k Y
  let M := L.objTensorPow 3
  let D := M.obj.nonvanishingLocus (v 2)
  have hD : D = L.obj.nonvanishingLocus z :=
    (congrArg M.obj.nonvanishingLocus (weierstrassPoleCoordinates_two u z x y)).trans
      (nonvanishingLocus_tensorPowSection z (by decide : 0 < 3))
  obtain ⟨a, ha⟩ := preimage_eq_compl_singleton_on_closedFiber hs H D (hD.symm ▸ hz)
  obtain ⟨b, hba⟩ := exists_ne a
  have hb : b ∈ g ⁻¹ᵁ D := (ha b).mpr hba
  have : Nonempty (g ⁻¹ᵁ D) := ⟨b, hb⟩
  let Z := Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)
  have hF : (f ≫ W.projModelBaseChange ρ) ⁻¹ᵁ Z = g ⁻¹ᵁ D := by
    rw [hf, Scheme.Hom.comp_preimage, W.projModelMapOfSections_preimage_basicOpen]
  have : IsDominant f := by
    apply f.isDominant_of_nontrivial_range (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    refine ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, fun (he : f b = f a) ↦ (ha a).mp ?_ rfl⟩
    rw [← hF, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply] at hb ⊢
    rwa [he] at hb
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have := finiteDimensional_cohomology_one_trivial_of_smooth (k := k) (X := Y)
  apply (W.map ρ).isElliptic_and_isIso_of_finrank_adjoin_genericX_le_two f
    (by simpa only [Scheme.genus_def] using hg)
  rw [W.functionFieldAlgHom_genericX_projModelMapOfSections M v φ h hgen g ρ f hf]
  have := isDiscreteValuationRing_stalk_of_smooth (X := Y) k
  let A := (InvertibleSheaf.pullback g).obj (L.objTensorPow 2)
  have hnon : g.pullbackSections (tensorPow L.obj 2) ⊤ (tensorPowSection z 2) ≠ 0 := by
    intro hzero
    have hn := g.nonvanishingLocus_pullbackSections (tensorPowSection z 2)
    rw [hzero, nonvanishingLocus_zero, nonvanishingLocus_tensorPowSection z (by decide : 0 < 2),
      ← hD] at hn
    rw [← hn] at hb
    exact TopologicalSpace.Opens.mem_bot.mp hb
  have hle := InvertibleSheaf.finrank_adjoin_le_eulerDegree_of_smul_eq
    (Scheme.IsCurveOver.isFunctionField (k := k) (X := Y)) A hnon
    (g.app D (M.sectionRatio v 2 0)) (g.pullbackSections_smul_map_eq_map _ ⊤ _
      (sectionRatio_weierstrassPoleCoordinates_zero_smul L u z x y))
  have hdeg : A.eulerDegree k = 2 :=
    eulerDegree_pullback_objTensorPow_sectionDivisorLineBundle_of_isPullback hs 2 k H
  rw [hdeg] at hle
  exact_mod_cast hle

end TauCeti.AlgebraicGeometry
