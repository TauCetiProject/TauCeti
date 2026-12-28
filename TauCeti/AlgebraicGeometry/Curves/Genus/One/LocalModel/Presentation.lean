/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Cubic.Fiber
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.LocalModelReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Weierstrass models of genus-one families over Noetherian local rings

For a smooth proper curve with geometrically connected fibres, genus one on the closed
fibre and a section, `exists_iso_projModel_of_isLocalRing_of_genus_eq_one` gives an
isomorphism over the base to an elliptic Weierstrass model. It imposes no condition on the
image of the section. Translating its image to the origin gives a pointed atlas in
`nonempty_pointedWeierstrassAtlas_of_isLocalRing_of_genus_eq_one`.

In `exists_isElliptic_and_iso_projModel_weierstrassCurveOfPoleRelation` the sections of
weights one, two and three give both the monomial basis and the cubic map. The coefficients
of the equation are the unique coordinates of `y²` in that basis.
The degree of its first coordinate identifies the curves on the closed fibre. The local
isomorphism criterion `WeierstrassCurve.isIso_of_reduction` lifts this to the entire base.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§2.1–2.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1 and its proof.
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

include hs hg

/-- On a smooth proper family with geometrically connected fibres, a section and genus one on
the closed fibre over a Noetherian local ring, the six pole monomials form a basis for a
suitable choice of sections. The unique coefficients of `y²` in this basis give an elliptic
Weierstrass equation, and its cubic coordinates induce an isomorphism over the base. -/
theorem exists_isElliptic_and_iso_projModel_weierstrassCurveOfPoleRelation :
    let L := sectionDivisorLineBundle hs 1
    let M := tensorPow L.obj 6
    let φ := baseRingToGlobalSections R X
    ∃ (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
      (b : Module.Basis (Fin 6) R (Cohomology M 0)) (c : Fin 6 → R),
      (∀ i, b i = (cohomologyZeroEquiv M).symm (weierstrassPoleMonomials z x y i)) ∧
      (∀ d : Fin 6 → R, mulTensorPowSections y y = ∑ i,
        φ (d i) • weierstrassPoleMonomials z x y i ↔ d = c) ∧
      IsUnit (c 5) ∧
      let W := weierstrassCurveOfPoleRelation c
      let v := weierstrassPoleCoordinates (φ (c 5)) z x y
      W.IsElliptic ∧
      ∃ (h : W.SectionEquation (L.objTensorPow 3) v φ)
        (hgen : (⨆ i, (tensorPow L.obj 3).nonvanishingLocus (v i)) = ⊤)
        (e : X ≅ W.projModel),
        e.hom = W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen ∧
        e.hom ≫ W.projModelOver = X ↘ Spec (.of R) := by
  obtain ⟨z, x, y, c, h5, ⟨b, hb⟩, hc, hz, _, _, h, hgen, hF⟩ :=
    exists_generating_weierstrassPoleRelation hs hg
  let L := sectionDivisorLineBundle hs 1
  let φ := baseRingToGlobalSections R X
  let W := weierstrassCurveOfPoleRelation c
  let v := weierstrassPoleCoordinates (φ (c 5)) z x y
  let F := W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen
  have hF' : F ≫ W.projModelOver = (X ↘ Spec (.of R)) := hF
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  let t := Spec.map (CommRingCat.ofHom ρ)
  let Y := pullback (X ↘ Spec (.of R)) t
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ X := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of k)) (X ↘ Spec (.of R)) t := .of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of k)) := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback H inferInstance
  let G := W.isPullback_projModelBaseChange ρ
  have comm : (g ≫ F) ≫ W.projModelOver = (Y ↘ Spec (.of k)) ≫ t := by
    rw [Category.assoc, hF', H.w]
  let l := G.lift (g ≫ F) (Y ↘ Spec (.of k)) comm
  have hl : l ≫ W.projModelBaseChange ρ = g ≫ F := G.lift_fst ..
  have hlq : l ≫ (W.map ρ).projModelOver = Y ↘ Spec (.of k) := G.lift_snd ..
  have : l.IsOver (Spec (.of k)) := ⟨hlq⟩
  have hgenus := (H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1
    (IsLocalRing.PrimeSpectrum.comap_residue R default)).trans hg
  obtain ⟨hW, hIso⟩ :=
    isElliptic_and_isIso_closedFiber_projModelMapOfSections hs H hgenus W φ
      (φ (c 5)) z x y hz h hgen l hl
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have := W.isIso_of_reduction H F hF' l hl hlq
  exact ⟨z, x, y, b, c, hb, hc, h5, (WeierstrassCurve.isElliptic_map_iff ρ).mp hW,
    h, hgen, asIso F, rfl, hF'⟩

/-- A smooth proper curve over a Noetherian local ring with geometrically connected
fibres, genus one on the closed fibre and a section is isomorphic over the base
to the projective model of an elliptic Weierstrass equation. The isomorphism is unpointed. -/
theorem exists_iso_projModel_of_isLocalRing_of_genus_eq_one :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (e : X ≅ W.projModel),
      e.hom ≫ W.projModelOver = X ↘ Spec (.of R) := by
  obtain ⟨_, _, _, _, c, _, _, _, hW, _, _, e, _, he⟩ :=
    exists_isElliptic_and_iso_projModel_weierstrassCurveOfPoleRelation hs hg
  exact ⟨weierstrassCurveOfPoleRelation c, hW, e, he⟩

/-- A smooth proper curve over a Noetherian local ring with geometrically connected fibres,
genus one on the closed fibre and a section admits a pointed Weierstrass atlas taking the
section to the origin. -/
theorem nonempty_pointedWeierstrassAtlas_of_isLocalRing_of_genus_eq_one :
    Nonempty (PointedWeierstrassAtlas (X ↘ Spec (.of R)) s) := by
  obtain ⟨W, _, e, he⟩ := exists_iso_projModel_of_isLocalRing_of_genus_eq_one hs hg
  exact W.nonempty_pointedWeierstrassAtlas_of_iso hs e he

end TauCeti.AlgebraicGeometry
