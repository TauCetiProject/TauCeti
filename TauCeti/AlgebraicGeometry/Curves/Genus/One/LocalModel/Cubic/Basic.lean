/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Pole.Sections
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Coordinates
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Generating the line bundle `𝒪(3 s)` on a genus-one family

Over a Noetherian local ring, evaluation at the marked point of the closed fibre forces the
coefficient of `x³` in the weight-six equation to be a unit. The cubic coordinates have no
common zero on that fibre. Properness then gives generation of the line bundle everywhere.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1
    (IsLocalRing.closedPoint R) = 1)

include hg

/-- Over a Noetherian local ring, a genus-one family with section `s` admits
a basis of weight-six monomials and a unique expansion of `y²` with unit coefficient
of `x³`. The three associated weight-three coordinates generate `𝒪(3 s)` everywhere. -/
theorem exists_generating_weierstrassPoleRelation :
    let L := sectionDivisorLineBundle hs 1
    let M := tensorPow L.obj 6
    ∃ (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
      (c : Fin 6 → R), IsUnit (c 5) ∧
      (∃ b : Module.Basis (Fin 6) R (Cohomology M 0),
        ∀ i, b i = (cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i)) ∧
      (∀ d : Fin 6 → R, mulTensorPowSections y y = ∑ i,
        baseRingToGlobalSections R X (d i) • weierstrassPoleMonomials z x y i ↔ d = c) ∧
      (∀ q, (X ↘ Spec (.of R)) q = IsLocalRing.closedPoint R →
        (q ∈ L.obj.nonvanishingLocus z ↔ q ≠ s (IsLocalRing.closedPoint R))) ∧
      s (IsLocalRing.closedPoint R) ∈ (tensorPow L.obj 2).nonvanishingLocus x ∧
      s (IsLocalRing.closedPoint R) ∈ (tensorPow L.obj 3).nonvanishingLocus y ∧
      let W := weierstrassCurveOfPoleRelation c
      let φ := baseRingToGlobalSections R X
      let v := weierstrassPoleCoordinates (φ (c 5)) z x y
      ∃ (h : W.SectionEquation (L.objTensorPow 3) v φ)
        (hgen : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤),
        W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen ≫ W.projModelOver =
          (X ↘ Spec (.of R)) := by
  let k := IsLocalRing.ResidueField R
  let t := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let Y := pullback (X ↘ Spec (.of R)) t
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ X := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of k)) (X ↘ Spec (.of R)) t := IsPullback.of_hasPullback _ _
  let L := sectionDivisorLineBundle hs 1
  let p := s (IsLocalRing.closedPoint R)
  have hp : (X ↘ Spec (.of R)) p = IsLocalRing.closedPoint R :=
    section_apply hs _
  obtain ⟨z, x, y, hD, hx, hy, _, hb, c, hc, huniq⟩ :=
    exists_weierstrassPole_sections hs hg H
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id s hs
  have hz := mem_iff_ne_section_on_closedFiber hs H (L.obj.nonvanishingLocus z) hD
  let φ := baseRingToGlobalSections R X
  have hpu := mem_basicOpen_of_weierstrassPoleRelation L p z x y (φ ∘ c) hc
    ((hz p hp).not.mpr (not_not.mpr rfl)) hy
  have h5 : IsUnit (c 5) := by
    simp only [Function.comp_apply, φ] at hpu
    rw [baseRingToGlobalSections_apply, ← Scheme.preimage_basicOpen_top,
      Scheme.Hom.mem_preimage, hp, basicOpen_eq_of_affine] at hpu
    exact IsLocalRing.notMem_maximalIdeal.mp hpu
  let W := weierstrassCurveOfPoleRelation c
  let v := weierstrassPoleCoordinates (φ (c 5)) z x y
  have hw : W.SectionEquation (L.objTensorPow 3) v φ :=
    sectionEquation_weierstrassPoleCoordinates c φ L z x y hc
  have hgen : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤ := by
    apply iSup_nonvanishingLocus_weierstrassPoleCoordinates c φ L z x y hc
    refine (X ↘ Spec (.of R)).eq_top_of_closedFiber_subset _ fun q hq ↦ ?_
    by_cases hqp : q = p
    · exact Or.inr (hqp ▸ hy)
    · exact Or.inl ((hz q hq).mpr hqp)
  refine ⟨z, x, y, c, h5, hb, fun d ↦ ⟨huniq d, ?_⟩, hz, hx, hy, hw, hgen, ?_⟩
  · rintro rfl
    exact hc
  rw [W.projModelMapOfSections_projModelOver]
  exact X.toSpecΓ_SpecMap_baseRingToGlobalSections R

end TauCeti.AlgebraicGeometry
