/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.Curves.Picard.Smooth
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve
import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero.Basic

/-!
# The Jacobian of a curve over a field

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k`, possibly
without a rational point, and suppose that the degree-zero component `Pic⁰_{X/k}` of its relative
Picard fppf sheaf is represented by a scheme `picardComponent f 0` locally of finite type over `k`.
That scheme is a commutative group scheme under tensor product of line-bundle classes, and it is

* proper over `k` (`isProper_picardComponent_of_field`), since it is separated as a group
  scheme over a field and universally closed because Abel–Jacobi maps from powers of the curve
  cover it after a base change where the curve acquires a point;
* geometrically integral over `k` (`geometricallyIntegral_picardComponent_zero_of_field`), since it
  is smooth, by infinitesimal lifting of line bundles on curves and descent from a finite separable
  extension, and geometrically irreducible, as the image of the same Abel–Jacobi maps.

So it is an abelian variety, the **Jacobian** `jacobian f : AbelianVariety k` of the curve. Its
underlying group scheme is `Pic⁰_{X/k}` itself (`jacobian_toOver`, `commGrpMk_jacobian_toOver`), so
the Jacobian represents the degree-zero Picard sheaf (`jacobianRepresentableBy`, and
`jacobianMulRepresentableBy` for the sheaf written multiplicatively), and over every field `K / k`
where the curve has a rational point its `K`-points are the degree-zero line-bundle classes on
`X_K` (`picardComponentZeroToLineBundleClassOfSection`). No rational point of `X` enters the
definition.

* **Base change.** For a field extension `K / k`, the Jacobian of the base-changed curve `X_K` is
  the base change of the Jacobian of `X` (`jacobianBaseChangeIso`), through the isomorphism
  `picardComponentZeroBaseChangeIso` of the two representing schemes.
* **Genus zero.** For a curve of genus zero every degree component of the Picard scheme exists and
  is `Spec k` (`AlgebraicGeometry.Scheme.isIso_picardComponent_hom_of_genus_eq_zero`), so the
  Jacobian is the zero abelian variety (`isZero_jacobian_of_genus_eq_zero`) and has dimension zero
  (`dim_jacobian_of_genus_eq_zero`). For the pointless real conic, the Jacobian is `Spec ℝ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.jacobian`: the Jacobian `Pic⁰_{X/k}` as an abelian variety over `k`;
* `TauCeti.AlgebraicGeometry.jacobianBaseChangeIso`: the Jacobian commutes with extension of the
  base field;
* `AlgebraicGeometry.Scheme.isZero_jacobian_of_genus_eq_zero`: a curve of genus zero has zero
  Jacobian.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 1 (Remark 1.4
  and Theorem 1.6), for the Jacobian of a curve without a rational point as the representing
  scheme of `Pic⁰`.
* The Stacks Project, *Picard schemes of curves*,
  [Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0).
-/

public section

open CategoryTheory Limits MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

/-- **`Pic⁰` of a curve over a field is geometrically integral.** If the degree-zero Picard
component of a smooth proper geometrically connected curve `f : X ⟶ Spec k` is represented by a
scheme locally of finite type over `k`, that scheme is geometrically integral over `k`. No rational
point of the curve is assumed. -/
theorem geometricallyIntegral_picardComponent_zero_of_field
    [LocallyOfFiniteType (picardComponent f 0).hom] :
    GeometricallyIntegral (picardComponent f 0).hom :=
  have := smooth_picardComponent_zero_of_geometricallyConnected f
  have := geometricallyIrreducible_picZero_of_representableBy f
    (picardComponentZeroRepresentableBy f)
  inferInstance

variable [LocallyOfFiniteType (picardComponent f 0).hom]

/-- **The Jacobian of a curve over a field.** For a smooth proper geometrically connected curve
`f : X ⟶ Spec k`, possibly without a rational point, whose degree-zero Picard component
`Pic⁰_{X/k}` is represented by a scheme locally of finite type over `k`, the Jacobian is that
representing scheme `picardComponent f 0`, with the group law given by tensor product of
line-bundle classes, as an abelian variety over `k`. -/
def jacobian : AbelianVariety k where
  -- Not `AbelianVariety.ofGeometricallyIntegral`: its body is not exposed, so the group law of the
  -- result would not be definitionally that of `Pic⁰`, as `commGrpMk_jacobian_toOver` states.
  toOver := picardComponent f 0
  grpObj := inferInstance
  isProper := isProper_picardComponent_of_field f 0
  geometricallyIntegral := geometricallyIntegral_picardComponent_zero_of_field f

/-- The group scheme underlying the Jacobian is the degree-zero Picard component `Pic⁰_{X/k}`. -/
@[simp]
theorem jacobian_toOver : (jacobian f).toOver = picardComponent f 0 :=
  (rfl)

/-- The scheme underlying the Jacobian is the degree-zero Picard component `Pic⁰_{X/k}`. -/
@[simp]
theorem jacobian_toScheme : (jacobian f).toScheme = (picardComponent f 0).left :=
  (rfl)

/-- The group law of the Jacobian is the group law of `Pic⁰_{X/k}`, tensor product of
line-bundle classes of degree zero: the two are the same commutative group object. -/
theorem commGrpMk_jacobian_toOver :
    CommGrp.mk (jacobian f).toOver = CommGrp.mk (picardComponent f 0) :=
  (rfl)

/-- **The Jacobian represents `Pic⁰_{X/k}`**: morphisms `T ⟶ jacobian f` of schemes over `k` are the
sections over `T` of the degree-zero Picard fppf sheaf. This is the representation
`picardComponentZeroRepresentableBy` of the underlying scheme `picardComponent f 0`. -/
def jacobianRepresentableBy :
    ((relativePicardDegreeZeroFppfSheaf f).obj ⋙
      forget AddCommGrpCat).RepresentableBy (jacobian f).toOver :=
  picardComponentZeroRepresentableBy f

-- Not `@[simp]`: `simp` rewrites the type of the represented sections by `Functor.comp_obj`, after
-- which the left-hand side no longer matches (the `simpNF` linter rejects the attribute), like the
-- `(picardComponentRepresentableBy f d).homEquiv` lemmas in `ComponentTorsor/Basic.lean`.
/-- A point of the Jacobian represents the section of `Pic⁰_{X/k}` that it represents as a point of
`picardComponent f 0`, through the transport `jacobian_toOver`. -/
theorem jacobianRepresentableBy_homEquiv {T : Over (Spec (.of k))}
    (φ : T ⟶ (jacobian f).toOver) :
    (jacobianRepresentableBy f).homEquiv φ =
      (picardComponentZeroRepresentableBy f).homEquiv (φ ≫ eqToHom (jacobian_toOver f)) :=
  -- `jacobian_toOver` holds by `rfl`, so its `eqToHom` is the identity.
  congrArg _ (Category.comp_id φ).symm

/-- The representation of the degree-zero Picard sheaf, written multiplicatively, by the Jacobian:
the group law of the Jacobian is tensor product of line-bundle classes of degree zero. This is the
representation `picardComponentZeroMulRepresentableBy` of `picardComponent f 0`. -/
def jacobianMulRepresentableBy :
    (((relativePicardDegreeZeroFppfSheaf f).obj ⋙ AddCommGrpCat.toCommGrp) ⋙
      forget CommGrpCat).RepresentableBy (jacobian f).toOver :=
  picardComponentZeroMulRepresentableBy f

-- Not `@[simp]`, for the same reason as `jacobianRepresentableBy_homEquiv`.
/-- A point of the Jacobian represents, multiplicatively, the section of `Pic⁰_{X/k}` that it
represents as a point of `picardComponent f 0`, through the transport `jacobian_toOver`. -/
theorem jacobianMulRepresentableBy_homEquiv {T : Over (Spec (.of k))}
    (φ : T ⟶ (jacobian f).toOver) :
    (jacobianMulRepresentableBy f).homEquiv φ =
      (picardComponentZeroMulRepresentableBy f).homEquiv (φ ≫ eqToHom (jacobian_toOver f)) :=
  -- `jacobian_toOver` holds by `rfl`, so its `eqToHom` is the identity.
  congrArg _ (Category.comp_id φ).symm

section BaseChange

variable (K : Type u) [Field K] [Algebra k K]

/-- **The Jacobian commutes with extension of the base field.** For a field extension `K / k`, the
Jacobian over `K` of the base-changed curve `X_K ⟶ Spec K` is isomorphic, as an abelian variety, to
the base change of the Jacobian of `X`. Its underlying isomorphism is the comparison
`picardComponentZeroBaseChangeIso` of the two representing schemes of `Pic⁰`
(`isoToOver_jacobianBaseChangeIso`). -/
def jacobianBaseChangeIso :
    jacobian (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f) ≅
      (jacobian f).baseChange K :=
  InducedCategory.isoMk (eqToIso (commGrpMk_jacobian_toOver _) ≪≫
    picardComponentZeroBaseChangeCommGrpIso f _ ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapCommGrp.mapIso
      (eqToIso (commGrpMk_jacobian_toOver f).symm) ≪≫
    eqToIso ((jacobian f).commGrpMk_baseChange_toOver K).symm)

/-- The isomorphism of group schemes underlying `jacobianBaseChangeIso` is the comparison
`picardComponentZeroBaseChangeIso` of the representing schemes of `Pic⁰`, up to the transport
isomorphisms of `jacobian_toOver` and `AbelianVariety.baseChange_toOver`. -/
theorem isoToOver_jacobianBaseChangeIso :
    AbelianVariety.isoToOver (jacobianBaseChangeIso f K) =
      eqToIso (jacobian_toOver _) ≪≫
        picardComponentZeroBaseChangeIso f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≪≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapIso
          (eqToIso (jacobian_toOver f).symm) ≪≫
        eqToIso ((jacobian f).baseChange_toOver K).symm := by
  ext1
  rw [AbelianVariety.isoToOver_hom]
  -- As for `AbelianVariety.Hom.toOverHom_baseChange`, no public rewrite lemma exposes both the
  -- induced-category and `CommGrp.forget` wrappers; `change` displays the isomorphism of
  -- commutative group objects supplied to `InducedCategory.isoMk`.
  change ((CommGrp.forget _).mapIso (eqToIso (commGrpMk_jacobian_toOver _) ≪≫
    picardComponentZeroBaseChangeCommGrpIso f _ ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapCommGrp.mapIso
      (eqToIso (commGrpMk_jacobian_toOver f).symm) ≪≫
    eqToIso ((jacobian f).commGrpMk_baseChange_toOver K).symm)).hom = _
  rw [Functor.mapIso_trans, Functor.mapIso_trans, Functor.mapIso_trans,
    picardComponentZeroBaseChangeCommGrpIso_forget]
  simp only [eqToIso_map, eqToIso_trans, Iso.trans_hom, eqToIso.hom]
  -- The middle object is `CommGrp.forget` of `mapCommGrp` on one side and `Over.pullback` of
  -- `Pic⁰` on the other, equal only after unfolding `Functor.mapCommGrp`, so `Iso.trans_hom` does
  -- not fire; the two remaining transports agree by proof irrelevance.
  rfl

end BaseChange

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] [HasPicardComponent (X ↘ Spec (.of k)) 0]
  [LocallyOfFiniteType (picardComponent (X ↘ Spec (.of k)) 0).hom]

/-- **A curve of genus zero has zero Jacobian.** The Jacobian of a smooth proper geometrically
connected curve of genus zero over `k`, with or without a rational point, is the zero abelian
variety `Spec k`. Its hypotheses hold for every such curve: the degree-zero Picard component exists
(`AlgebraicGeometry.Scheme.hasPicardComponent_of_genus_eq_zero`) and is `Spec k`
(`AlgebraicGeometry.Scheme.isIso_picardComponent_hom_of_genus_eq_zero`). -/
theorem isZero_jacobian_of_genus_eq_zero (hg : X.genus k = 0) :
    IsZero (jacobian (X ↘ Spec (.of k))) := by
  rw [AbelianVariety.isZero_iff_dim_eq_zero, ← AbelianVariety.isIso_toOver_hom_iff,
    jacobian_toOver]
  exact X.isIso_picardComponent_hom_of_genus_eq_zero (by rwa [genus_def] at hg) 0

/-- **The Jacobian of a curve of genus zero has dimension zero**, the genus of the curve. -/
theorem dim_jacobian_of_genus_eq_zero (hg : X.genus k = 0) :
    (jacobian (X ↘ Spec (.of k))).dim = 0 :=
  (AbelianVariety.isZero_iff_dim_eq_zero _).mp (X.isZero_jacobian_of_genus_eq_zero hg)

end AlgebraicGeometry.Scheme
