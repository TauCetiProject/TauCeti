/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Cubic.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.LocalModelReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Weierstrass models for quotients from pole sections

Over a Noetherian local ring, `SubgroupQuotient.exists_iso_projModel_of_localRing` constructs
a Weierstrass equation for a quotient of an elliptic curve by a subgroup scheme. Sections with
poles of order at most three at the origin define a map to the cubic. The degree of the first
coordinate identifies the two curves on the closed fibre. The local isomorphism criterion
`WeierstrassCurve.isIso_of_reduction` lifts this identification to the whole base.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§2.1–2.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1 and its proof.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

/-- Over a Noetherian local ring, the cubic from the pole sections is an
elliptic equation for the quotient by a subgroup scheme. -/
theorem exists_iso_projModel_of_localRing {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R]
    {E : EllipticCurveGeom (Spec (.of R))} {I : E.carrier.IdealSheafData}
    (Q : E.SubgroupQuotient I) :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (e : Q.carrier ≅ W.projModel),
      e.hom ≫ W.projModelOver = Q.structureMap := by
  let : Q.carrier.Over (Spec (.of R)) := ⟨Q.structureMap⟩
  obtain ⟨z, x, y, c, _, _, hz, _, _, h, hgen, hF⟩ := Q.exists_generating_pole_equation
  let L := Q.zeroDivisorLineBundle 1
  let φ := baseRingToGlobalSections R Q.carrier
  let W := weierstrassCurveOfPoleRelation c
  let v := weierstrassPoleCoordinates (φ (c 5)) z x y
  let F := W.projModelMapOfSections (L.objTensorPow 3) v φ h hgen
  have hF' : F ≫ W.projModelOver = Q.structureMap := hF
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  let t := Spec.map (CommRingCat.ofHom ρ)
  let Y := pullback Q.structureMap t
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ Q.carrier := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t := .of_hasPullback _ _
  let G := W.isPullback_projModelBaseChange ρ
  have comm : (g ≫ F) ≫ W.projModelOver = (Y ↘ Spec (.of k)) ≫ t := by
    rw [Category.assoc, hF', H.w]
  let l := G.lift (g ≫ F) (Y ↘ Spec (.of k)) comm
  have hl : l ≫ W.projModelBaseChange ρ = g ≫ F := G.lift_fst ..
  have hlq : l ≫ (W.map ρ).projModelOver = Y ↘ Spec (.of k) := G.lift_snd ..
  have : l.IsOver (Spec (.of k)) := ⟨hlq⟩
  obtain ⟨hW, hIso⟩ := Q.isElliptic_and_isIso_closedFiber_poleMap H W φ (φ (c 5)) z x y hz
    h hgen l hl
  have := W.isIso_of_reduction H F hF' l hl hlq
  exact ⟨W, (WeierstrassCurve.isElliptic_map_iff ρ).mp hW, asIso F, hF'⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
