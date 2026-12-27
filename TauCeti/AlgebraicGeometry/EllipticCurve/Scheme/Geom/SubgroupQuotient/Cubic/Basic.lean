/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Pole.Sections
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Coordinates
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Generating a plane cubic linear system on the subgroup quotient

At the origin of the closed fibre the weight-six equation forces the coefficient of `x³`
to be a unit. The resulting cubic coordinates have no common zero on that fibre. Properness
over a local ring then ensures that they generate the line bundle everywhere.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom.SubgroupQuotient

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {E : EllipticCurveGeom (Spec (.of R))} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I)

private theorem nonvanishing_iff_ne_origin_on_closedFiber (D : Q.carrier.Opens) :
    let t := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let g := pullback.fst Q.structureMap t
    g ⁻¹ᵁ D = g ⁻¹ᵁ Q.zero.ker.support.compl →
      ∀ q, Q.structureMap q = IsLocalRing.closedPoint R →
        (q ∈ D ↔ q ≠ Q.zero (IsLocalRing.closedPoint R)) := by
  intro t g hD q hq
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id Q.zero Q.zero_structureMap
  obtain ⟨v, hv⟩ : q ∈ Set.range g := by
    rw [show Set.range g = _ from Scheme.Pullback.range_fst Q.structureMap t]
    exact ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField R),
      (IsLocalRing.comap_closedPoint (IsLocalRing.residue R)).trans hq.symm⟩
  have h₁ : q ∈ D ↔ q ∈ Q.zero.ker.support.compl := hv ▸
    Iff.of_eq (congrArg (fun U ↦ v ∈ U) hD)
  apply h₁.trans
  apply not_congr
  rw [Scheme.Hom.support_ker, Q.zero.isClosedEmbedding.isClosed_range.closure_eq]
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨s, rfl⟩
  have hs := congrArg (fun f : Spec (.of R) ⟶ _ ↦ f s) Q.zero_structureMap
  exact congrArg Q.zero (hs.symm.trans hq)

variable [IsNoetherianRing R]

/-- The subgroup quotient has a weight-six relation with unit leading coefficient whose
three associated weight-three coordinates generate the linear system on the entire quotient. -/
theorem exists_generating_pole_equation :
    letI : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
    let L := Q.zeroDivisorLineBundle 1
    ∃ (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
      (c : Fin 6 → R), IsUnit (c 5) ∧
      mulTensorPowSections y y = ∑ i,
        baseRingToGlobalSections R Q.carrier (c i) • weierstrassPoleMonomials z x y i ∧
      (∀ q, Q.structureMap q = IsLocalRing.closedPoint R →
        (q ∈ L.obj.nonvanishingLocus z ↔ q ≠ Q.zero (IsLocalRing.closedPoint R))) ∧
      Q.zero (IsLocalRing.closedPoint R) ∈ (tensorPow L.obj 2).nonvanishingLocus x ∧
      Q.zero (IsLocalRing.closedPoint R) ∈ (tensorPow L.obj 3).nonvanishingLocus y ∧
      let W := weierstrassCurveOfPoleRelation c
      let φ := baseRingToGlobalSections R Q.carrier
      let v := weierstrassPoleCoordinates (φ (c 5)) z x y
      ∃ (h : W.SectionEquation (L.objTensorPow 3) v φ)
        (hg : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤),
        W.projModelMapOfSections (L.objTensorPow 3) v φ h hg ≫ W.projModelOver =
          Q.structureMap := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  let k := IsLocalRing.ResidueField R
  let t := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let Y := pullback Q.structureMap t
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ Q.carrier := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t := IsPullback.of_hasPullback _ _
  let L := Q.zeroDivisorLineBundle 1
  let p := Q.zero (IsLocalRing.closedPoint R)
  have hp : Q.structureMap p = IsLocalRing.closedPoint R :=
    congrArg (fun f : Spec (.of R) ⟶ _ ↦ f (IsLocalRing.closedPoint R)) Q.zero_structureMap
  obtain ⟨z, x, y, hD, hx, hy, _, c, hc, _⟩ := Q.exists_weierstrass_pole_sections H
  have hz := Q.nonvanishing_iff_ne_origin_on_closedFiber (L.obj.nonvanishingLocus z) hD
  let φ := baseRingToGlobalSections R Q.carrier
  have hpu := mem_basicOpen_of_weierstrassPoleRelation L p z x y (φ ∘ c) hc
    ((hz p hp).not.mpr (not_not.mpr rfl)) hy
  have h5 : IsUnit (c 5) := by
    change p ∈ Q.carrier.basicOpen (baseRingToGlobalSections R Q.carrier (c 5)) at hpu
    rw [baseRingToGlobalSections_apply, ← Scheme.preimage_basicOpen_top,
      basicOpen_eq_of_affine] at hpu
    change Q.structureMap p ∈ PrimeSpectrum.basicOpen (c 5) at hpu
    rw [hp] at hpu
    exact IsLocalRing.notMem_maximalIdeal.mp hpu
  let W := weierstrassCurveOfPoleRelation c
  let s := weierstrassPoleCoordinates (φ (c 5)) z x y
  have hw : W.SectionEquation (L.objTensorPow 3) s φ :=
    sectionEquation_weierstrassPoleCoordinates c φ L z x y hc
  have hg : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (s i)) = ⊤ := by
    apply iSup_nonvanishingLocus_weierstrassPoleCoordinates c φ L z x y hc
    refine Q.structureMap.eq_top_of_closedFiber_subset _ fun q hq ↦ ?_
    by_cases hqp : q = p
    · exact Or.inr (hqp ▸ hy)
    · exact Or.inl ((hz q hq).mpr hqp)
  refine ⟨z, x, y, c, h5, hc, hz, hx, hy, hw, hg, ?_⟩
  rw [W.projModelMapOfSections_projModelOver]
  have hφ : CommRingCat.ofHom φ =
      (Scheme.ΓSpecIso (.of R)).inv ≫ Q.structureMap.appTop := by
    ext a
    exact baseRingToGlobalSections_apply R Q.carrier a
  rw [hφ, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

end EllipticCurveGeom.SubgroupQuotient

end TauCeti.AlgebraicGeometry
