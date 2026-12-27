/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Cubic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.GenericCoordinate
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BirationalGenusOne
import TauCeti.AlgebraicGeometry.LineBundle.RatioDegree
import TauCeti.AlgebraicGeometry.Curves.Finite

/-!
# The cubic morphism of the subgroup quotient on its closed fibre

The inverse image of the affine chart omits exactly the origin, so the map is nonconstant.
The first coordinate pulls back to a ratio of sections of a degree-two line bundle. Its
degree bound and the genus-one criterion in `WeierstrassCurve` identify the closed fibre with
the resulting cubic and show that the cubic is nonsingular.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- On every field-valued fibre the nth tensor power of the pole line bundle has degree n. -/
theorem eulerDegree_pullback_zeroDivisorTensorPow {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) (n : ℕ) {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {g : Y ⟶ Q.carrier} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t) :
    ((InvertibleSheaf.pullback g).obj ((Q.zeroDivisorLineBundle 1).objTensorPow n)).eulerDegree k =
      n := by
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨e⟩ := Q.nonempty_iso_zeroDivisorLineBundle_tensorPow n
  have he := eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback Q.zero_structureMap n k H
  exact (InvertibleSheaf.eulerDegree_congr k ((Scheme.Modules.pullback g).mapIso e)).symm.trans he

variable {R : Type u} [CommRing R] {E : EllipticCurveGeom (Spec (.of R))}
  {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) [IsLocalRing R]

private theorem preimage_eq_compl_singleton_on_closedFiber {Y : Scheme.{u}}
    [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ Q.carrier}
    (H : IsPullback g (Y ↘ _) Q.structureMap
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) (D : Q.carrier.Opens)
    (hD : ∀ q, Q.structureMap q = IsLocalRing.closedPoint R →
      (q ∈ D ↔ q ≠ Q.zero (IsLocalRing.closedPoint R))) :
    ∃ a : Y, ∀ q : Y, q ∈ g ⁻¹ᵁ D ↔ q ≠ a := by
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  let t := Spec.map (CommRingCat.ofHom ρ)
  let p := Q.zero (IsLocalRing.closedPoint R)
  have : IsClosedImmersion t :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ρ) IsLocalRing.residue_surjective
  have : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have hclosed : t (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint ρ
  have hq (a : Y) : Q.structureMap (g a) = IsLocalRing.closedPoint R := by
    have ha := congrArg (fun m : Y ⟶ Spec (.of R) ↦ m a) H.w
    exact ha.trans ((congrArg t (Subsingleton.elim _ _)).trans hclosed)
  have hcomp : (t ≫ Q.zero) ≫ Q.structureMap = 𝟙 _ ≫ t := by simp
  let a := H.lift (t ≫ Q.zero) (𝟙 _) hcomp (IsLocalRing.closedPoint k)
  have ha : g a = p := (congrArg (fun m : Spec (.of k) ⟶ Q.carrier ↦
    m (IsLocalRing.closedPoint k)) (H.lift_fst (t ≫ Q.zero) (𝟙 _) hcomp)).trans
      (congrArg Q.zero hclosed)
  refine ⟨a, fun q ↦ ?_⟩
  change g q ∈ D ↔ _
  rw [hD _ (hq q)]
  change g q ≠ p ↔ _
  rw [← ha, g.isClosedEmbedding.injective.ne_iff]

/-- The closed fibre of the cubic map furnished by the pole sections is an isomorphism,
and its target is a nonsingular elliptic cubic. -/
theorem isElliptic_and_isIso_closedFiber_poleMap
    {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))] {g : Y ⟶ Q.carrier}
    (H : IsPullback g (Y ↘ _) Q.structureMap
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (W : WeierstrassCurve R) (φ : R →+* Γ(Q.carrier, ⊤)) (u : Γ(Q.carrier, ⊤))
    (z : Γ((Q.zeroDivisorLineBundle 1).obj, ⊤))
    (x : Γ(tensorPow (Q.zeroDivisorLineBundle 1).obj 2, ⊤))
    (y : Γ(tensorPow (Q.zeroDivisorLineBundle 1).obj 3, ⊤))
    (hz : ∀ q, Q.structureMap q = IsLocalRing.closedPoint R →
      (q ∈ (Q.zeroDivisorLineBundle 1).obj.nonvanishingLocus z ↔
        q ≠ Q.zero (IsLocalRing.closedPoint R))) :
    let L := Q.zeroDivisorLineBundle 1
    let v := weierstrassPoleCoordinates u z x y
    let ρ := IsLocalRing.residue R
    ∀ (h : W.SectionEquation (L.objTensorPow 3) v φ)
      (hgen : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤)
      (f : Y ⟶ (W.map ρ).projModel) [f.IsOver (Spec (.of (IsLocalRing.ResidueField R)))],
      f ≫ W.projModelBaseChange ρ = g ≫ W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen →
        (W.map ρ).IsElliptic ∧ IsIso f := by
  intro L v ρ h hgen f _ hf
  let k := IsLocalRing.ResidueField R
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyIntegral (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  have := Scheme.IsCurveOver.of_smooth k Y
  have := Scheme.IsCurveOver.nontrivial k Y
  let M := L.objTensorPow 3
  let D := M.obj.nonvanishingLocus (v 2)
  let V := g ⁻¹ᵁ D
  have hD : D = L.obj.nonvanishingLocus z :=
    (congrArg M.obj.nonvanishingLocus (weierstrassPoleCoordinates_two u z x y)).trans
      (nonvanishingLocus_tensorPowSection z (by decide : 0 < 3))
  obtain ⟨a, ha⟩ := Q.preimage_eq_compl_singleton_on_closedFiber H D (hD.symm ▸ hz)
  obtain ⟨b, hba⟩ := exists_ne a
  have hb : b ∈ V := (ha b).mpr hba
  have : Nonempty V := ⟨b, hb⟩
  let Z := Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)
  have hF : (f ≫ W.projModelBaseChange ρ) ⁻¹ᵁ Z = V := by
    rw [hf, Scheme.Hom.comp_preimage, W.projModelMapOfSections_preimage_basicOpen]
  have : IsDominant f := by
    apply f.isDominant_of_nontrivial_range (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    refine ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, fun (he : f b = f a) ↦ (ha a).mp ?_ rfl⟩
    change a ∈ V
    rw [← hF] at hb ⊢
    exact (show W.projModelBaseChange ρ (f a) ∈ Z from he ▸
      (show W.projModelBaseChange ρ (f b) ∈ Z from hb))
  have hg := Q.finrank_cohomology_one_trivial_eq_one_of_isPullback H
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
    exact (show b ∈ (⊥ : Y.Opens) from hn.symm ▸ hb)
  have hle := InvertibleSheaf.finrank_adjoin_le_eulerDegree_of_smul_eq
    (Scheme.IsCurveOver.isFunctionField (k := k) (X := Y)) A hnon
    (g.app D (M.sectionRatio v 2 0)) (g.pullbackSections_smul_map_eq_map _ ⊤ _
      (sectionRatio_weierstrassPoleCoordinates_zero_smul L u z x y))
  rw [show A.eulerDegree k = 2 from Q.eulerDegree_pullback_zeroDivisorTensorPow 2 H] at hle
  exact_mod_cast hle

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
