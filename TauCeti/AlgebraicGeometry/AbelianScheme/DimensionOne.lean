/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.One
import TauCeti.AlgebraicGeometry.Curves.Genus.One.Presentation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Genus

/-!
# Abelian schemes of relative dimension one

An abelian scheme of relative dimension one is an elliptic curve over any base scheme.
Its field-valued fibres are abelian varieties of dimension one, hence curves of genus one. So it
is a smooth proper curve with geometrically connected fibres of genus one and a section, and the
Weierstrass-presentation theorem
`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_forall_genus_eq_one` gives a
pointed atlas.

Applied to the abelian scheme quotient of an elliptic curve, this works even when the order
of the subgroup is not invertible on the base.

## Provenance

The fibre arguments generalise SmwYin's proofs for subgroup quotients in
[#71205](https://github.com/TauCetiProject/TauCeti/pull/71205) and
[#72081](https://github.com/TauCetiProject/TauCeti/pull/72081).
The construction of a pointed atlas from equations over the stalks follows an unpublished
draft by SmwYin; it is now carried out for all genus-one curves with a section in
`TauCeti.AlgebraicGeometry.Curves.Genus.One.Presentation`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§2.1–2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S)

/-- A field-valued fibre of an abelian scheme has genus one if its dimension is one. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback_of_relativeDimension_eq_one
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ A.toScheme} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) A.toOver.hom t)
    (h : A.relativeDimension (t (IsLocalRing.closedPoint k)) = 1) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 := by
  let B := A.baseChange t
  let x : Spec (.of k) := IsLocalRing.closedPoint k
  have hx : B.relativeDimension x = 1 := (A.relativeDimension_baseChange t x).trans h
  have hd : B.toAbelianVariety.dim = 1 := by
    rw [← AbelianVariety.relativeDimension_ofAbelianVariety _ x,
      ofAbelianVariety_toAbelianVariety, hx, Nat.cast_one]
  let E : EllipticCurveGeom (Spec (.of k)) :=
    ⟨B.toScheme, B.toOver.hom, B.zeroSection,
      B.toAbelianVariety.nonempty_pointedWeierstrassAtlas_of_dim_eq_one hd⟩
  let : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  -- `E` uses the pullback and `snd` by definition (`baseChange_toScheme`, `baseChange_toOver`).
  let e : Y ≅ E.carrier := H.isoPullback
  have : e.hom.IsOver (Spec (.of k)) := ⟨H.isoPullback_hom_snd⟩
  rw [e.hom.finrank_cohomology_trivial_of_isIso k 1]
  simpa only [Scheme.genus_def] using E.genus_eq_one

/-- The structure sheaf of a one-dimensional fibre has first cohomology of dimension one. -/
theorem fiberCohomologyFinrank_one_trivial_eq_one_of_relativeDimension_eq_one
    (s : S) (h : A.relativeDimension s = 1) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial A.toScheme).obj A.toOver.hom 1 s = 1 := by
  let K := S.residueField s
  let := A.toOver.hom.fiberOverSpecResidueField s
  refine (fiberCohomologyFinrank_def _ _ 1 s).trans ?_
  refine (finrank_cohomology_congr K
    (InvertibleSheaf.pullbackTrivialObjIso (A.toOver.hom.fiberι s)) 1).trans ?_
  exact A.finrank_cohomology_one_trivial_eq_one_of_isPullback_of_relativeDimension_eq_one (k := K)
    (Y := A.toOver.hom.fiber s) (.of_hasPullback A.toOver.hom (S.fromSpecResidueField s))
    ((congrArg A.relativeDimension (S.fromSpecResidueField_apply s _)).trans h)

/-- Over a local ring, an abelian scheme of dimension one at the closed point is isomorphic
over the base to a projective Weierstrass model. The isomorphism need not preserve the origin. -/
theorem exists_iso_projModel_of_isLocalRing_of_relativeDimension_eq_one
    {R : Type u} [CommRing R] [IsLocalRing R]
    (A : AbelianScheme (Spec (.of R))) (h : A.relativeDimension (IsLocalRing.closedPoint R) = 1) :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (e : A.toScheme ≅ W.projModel),
      e.hom ≫ W.projModelOver = A.toOver.hom := by
  have hs : SmoothOfRelativeDimension 1 A.toOver.hom := h ▸ A.smoothOfRelativeDimension_closedPoint
  exact @exists_iso_projModel_of_isLocalRing_of_genus_eq_one R _ _ A.toScheme ⟨A.toOver.hom⟩
    A.isProper hs A.geometricallyConnected A.zeroSection A.zeroSection_comp_toOver_hom
    (A.fiberCohomologyFinrank_one_trivial_eq_one_of_relativeDimension_eq_one _ h)

/-- An abelian scheme of relative dimension one has a pointed Weierstrass atlas with its
identity section as origin, over an arbitrary base scheme. -/
theorem nonempty_pointedWeierstrassAtlas_of_relativeDimension_eq_one
    (h : ∀ s, A.relativeDimension s = 1) :
    Nonempty (PointedWeierstrassAtlas A.toOver.hom A.zeroSection) :=
  have := A.isProper
  have := A.geometricallyConnected
  have := (A.smoothOfRelativeDimension_iff 1).mpr h
  nonempty_pointedWeierstrassAtlas_of_forall_genus_eq_one A.toOver.hom
    A.zeroSection_comp_toOver_hom fun s ↦
      A.fiberCohomologyFinrank_one_trivial_eq_one_of_relativeDimension_eq_one s (h s)

end TauCeti.AlgebraicGeometry.AbelianScheme
