/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Presentation
import TauCeti.AlgebraicGeometry.Cohomology.Proper.GeometricallyConnected
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SpreadingOut
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Model
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# The Weierstrass presentation of a genus-one curve with a section

Let `π : X ⟶ S` be a smooth proper morphism of relative dimension one with geometrically connected
fibres of genus one, and let `s` be a section of `π`. Then, Zariski-locally on `S`, the pair
`(X, s)` is isomorphic to the projective model of an elliptic Weierstrass equation with its zero
section `[0 : 1 : 0]`: `π` has a pointed Weierstrass atlas with origin `s`
(`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_forall_genus_eq_one`). So `X`
with the origin `s` is an elliptic curve over `S` in the sense of
`TauCeti.AlgebraicGeometry.EllipticCurveGeom`. Nothing is assumed about `S`.

This is the Weierstrass-presentation theorem of Katz–Mazur 2.2.5–2.2.6 and
Deligne–Rapoport II.1.1. The genus is the dimension of the first cohomology of the structure sheaf
of the fibre, `fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj π 1`.

## Implementation notes

Over a Noetherian local ring the pole-order construction of
`TauCeti.AlgebraicGeometry.exists_isElliptic_and_iso_projModel_weierstrassCurveOfPoleRelation`
gives the Weierstrass equation. Over an arbitrary local ring `R`, the curve with its section is
the base change of a proper smooth curve `Z ⟶ D` with a section over a Noetherian affine scheme
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_noetherian_of_isProper_of_smooth`). Localize
`D` at the image `q` of the closed point. Over `𝒪_{D,q}` the fibres are geometrically connected,
because the locus of geometrically connected fibres of a proper smooth morphism over a locally
Noetherian scheme is open and every point of `Spec 𝒪_{D,q}` lies over a generization of `q`. The
closed fibre has dimension one and genus one, since it and the closed fibre of `X` are base changes
of the fibre of `Z` over `q`. The fibre dimension of a smooth morphism with geometrically connected
fibres is locally constant, so the localized curve has relative dimension one. The Noetherian case
applies to it, and the equation pulls back to `R` along the local homomorphism `𝒪_{D,q} ⟶ R`
(`TauCeti.AlgebraicGeometry.exists_iso_projModel_of_isLocalRing_of_genus_eq_one`). A translation
moves the image of `s` to the origin
(`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_isLocalRing_of_genus_eq_one`).

Over a general base, apply the local case to the base change of `X` to the local ring at each
point and spread the models out to open neighbourhoods
(`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_forall_isPullback_fromSpecStalk`).

## Provenance

The reduction to a Noetherian local ring generalises the proof for abelian schemes of relative
dimension one in `TauCeti.AlgebraicGeometry.AbelianScheme.DimensionOne`, which follows SmwYin's
drafts in [#71205](https://github.com/TauCetiProject/TauCeti/pull/71205) and
[#72081](https://github.com/TauCetiProject/TauCeti/pull/72081); here the model is a curve with a
section rather than an abelian scheme. The spreading out from the local rings is the theorem of
[#71262](https://github.com/TauCetiProject/TauCeti/pull/71262).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.5–2.2.6.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Modular functions
  of one variable II, Lecture Notes in Mathematics 349, Springer, 1973, II.1.1.
* The Stacks Project, Proposition 32.5.4 ([Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA))
  and Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

/-- The base change along `Spec ρ` of a scheme isomorphic over `Spec T` to the projective model of
an elliptic Weierstrass equation `W` is the projective model of `W.map ρ`. -/
private theorem exists_iso_projModel_of_isPullback {R : Type u} [CommRing R] {T : CommRingCat.{u}}
    {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec T} {a : X ⟶ Y} {ρ : T ⟶ .of R}
    (H : IsPullback a π fY (Spec.map ρ)) {W : WeierstrassCurve T} [W.IsElliptic]
    (e : Y ≅ W.projModel) (he : e.hom ≫ W.projModelOver = fY) :
    ∃ (W' : WeierstrassCurve R) (_ : W'.IsElliptic) (e' : X ≅ W'.projModel),
      e'.hom ≫ W'.projModelOver = π := by
  have HW : IsPullback (a ≫ e.hom) π W.projModelOver (Spec.map (CommRingCat.ofHom ρ.hom)) :=
    H.of_iso (.refl _) e (.refl _) (.refl _) (by simp) (by simp) (by simp [he]) (by simp)
  exact ⟨W.map ρ.hom, inferInstance, HW.isoIsPullback _ _ (W.isPullback_projModelBaseChange ρ.hom),
    HW.isoIsPullback_hom_snd _ _ _⟩

section LocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1
    (IsLocalRing.closedPoint R) = 1)

include hs hg

/-- A smooth proper curve over a local ring with geometrically connected fibres, genus one on the
closed fibre and a section is isomorphic over the base to the projective model of an elliptic
Weierstrass equation. The isomorphism is unpointed. -/
theorem exists_iso_projModel_of_isLocalRing_of_genus_eq_one :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (e : X ≅ W.projModel),
      e.hom ≫ W.projModelOver = X ↘ Spec (.of R) := by
  let π := X ↘ Spec (.of R)
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  -- A proper smooth model with a section over a Noetherian affine scheme `D`.
  obtain ⟨D, -, _, Z, f, _, _, σ, a, φ, hσ, H, -⟩ :=
    π.exists_isPullback_over_noetherian_of_isProper_of_smooth hs
  -- Its base change `Y` to the local scheme of `D` at the image `q` of the closed point.
  let o := IsLocalRing.closedPoint R
  let q := φ o
  let T := D.presheaf.stalk q
  have hT : IsLocalRing T := inferInstanceAs (IsLocalRing (D.presheaf.stalk q))
  have hN : IsNoetherianRing T := inferInstanceAs (IsNoetherianRing (D.presheaf.stalk q))
  let v := D.fromSpecStalk q
  let Y := pullback f v
  let fY : Y ⟶ Spec (.of T) := pullback.snd f v
  let : Y.Over (Spec (.of T)) := ⟨fY⟩
  have HY : IsPullback (pullback.fst f v) fY f v := .of_hasPullback _ _
  have hv : v (IsLocalRing.closedPoint T) = q := Scheme.fromSpecStalk_closedPoint
  -- The fibres of `Y` are geometrically connected: this holds over an open neighbourhood of `q`.
  have hq : q ∈ {x | GeometricallyConnected (f.fiberToSpecResidueField x)} :=
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback H).mp ‹_› o
  have : GeometricallyConnected fY :=
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback HY).mpr fun y ↦ by
      have hy : v y ∈ Set.range v := ⟨y, rfl⟩
      rw [Scheme.range_fromSpecStalk] at hy
      exact hy.mem_open f.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField hq
  -- The closed fibres of `X` and `Y` are base changes of the fibre of `f` over `q`, so the
  -- closed fibre of `Y` has dimension one and genus one.
  have hdim : topologicalKrullDim (fY.fiber (IsLocalRing.closedPoint T)) = 1 := by
    refine (topologicalKrullDim_fiber_of_isPullback HY _).trans ?_
    rw [hv]
    refine (topologicalKrullDim_fiber_of_isPullback H o).symm.trans ?_
    exact (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq π).mp ‹_› o
  have hgY : fiberCohomologyFinrank (InvertibleSheaf.trivial Y).obj fY 1
      (IsLocalRing.closedPoint T) = 1 := by
    rw [← fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso (pullback.fst f v))]
    refine (HY.fiberCohomologyFinrank_baseChange _ 1 _).trans ?_
    rw [hv]
    refine (H.fiberCohomologyFinrank_baseChange _ 1 o).symm.trans ?_
    rw [fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso a)]
    exact hg
  -- The fibre dimension is locally constant, and every point of `Spec 𝒪_{D,q}` specializes to
  -- the closed point, so `Y` has relative dimension one.
  have : SmoothOfRelativeDimension 1 fY :=
    (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq fY).mpr fun y ↦
      ((IsLocalRing.specializes_closedPoint y).mem_open
        ((isLocallyConstant_topologicalKrullDim_fiber fY).isOpen_fiber _) rfl).trans hdim
  -- The Noetherian case gives an equation over `𝒪_{D,q}`.
  obtain ⟨-, -, -, -, c, -, -, -, hW, -, -, e, -, he⟩ :=
    @exists_isElliptic_and_iso_projModel_weierstrassCurveOfPoleRelation T _ hT hN Y _
      (MorphismProperty.of_isPullback HY ‹_›) ‹_› ‹_›
      (pullback.lift (v ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ]; simp)) (pullback.lift_snd ..) hgY
  -- Pull the equation back along the local homomorphism `ρ : 𝒪_{D,q} ⟶ R`.
  let ρ := Scheme.stalkClosedPointTo φ
  have HX : IsPullback a π f (Spec.map ρ ≫ v) := by
    rwa [Scheme.Spec_stalkClosedPointTo_fromSpecStalk φ]
  exact exists_iso_projModel_of_isPullback (HX.of_right' HY) e he

/-- A smooth proper curve over a local ring with geometrically connected fibres, genus one on the
closed fibre and a section `s` admits a pointed Weierstrass atlas with origin `s`. -/
theorem nonempty_pointedWeierstrassAtlas_of_isLocalRing_of_genus_eq_one :
    Nonempty (PointedWeierstrassAtlas (X ↘ Spec (.of R)) s) := by
  obtain ⟨W, _, e, he⟩ := exists_iso_projModel_of_isLocalRing_of_genus_eq_one hs hg
  exact W.nonempty_pointedWeierstrassAtlas_of_iso hs e he

end LocalRing

/-- **The Weierstrass presentation of a genus-one curve.** Let `π : X ⟶ S` be smooth and proper of
relative dimension one with geometrically connected fibres of genus one, and let `s` be a section
of `π`. Then `π` has a pointed Weierstrass atlas with origin `s`: Zariski-locally on `S`, the curve
is the projective model of an elliptic Weierstrass equation, with `s` the zero section. -/
theorem nonempty_pointedWeierstrassAtlas_of_forall_genus_eq_one {X S : Scheme.{u}} (π : X ⟶ S)
    [IsProper π] [SmoothOfRelativeDimension 1 π] [GeometricallyConnected π] {s : S ⟶ X}
    (hs : s ≫ π = 𝟙 S)
    (hg : ∀ p, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj π 1 p = 1) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  refine nonempty_pointedWeierstrassAtlas_of_forall_isPullback_fromSpecStalk hs fun p ↦ ?_
  let t := S.fromSpecStalk p
  have hR : IsLocalRing (S.presheaf.stalk p) := inferInstance
  have H : IsPullback (pullback.fst π t) (pullback.snd π t) π t := .of_hasPullback _ _
  let : (pullback π t).Over (Spec (S.presheaf.stalk p)) := ⟨pullback.snd π t⟩
  -- The closed fibre of the base change is a base change of the fibre over `p`.
  have hgp : fiberCohomologyFinrank (InvertibleSheaf.trivial (pullback π t)).obj
      (pullback.snd π t) 1 (IsLocalRing.closedPoint (S.presheaf.stalk p)) = 1 := by
    rw [← fiberCohomologyFinrank_congr (InvertibleSheaf.pullbackTrivialObjIso (pullback.fst π t))]
    refine (H.fiberCohomologyFinrank_baseChange _ 1 _).trans ?_
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hg p
  obtain ⟨W, _, e, he⟩ :=
    @exists_iso_projModel_of_isLocalRing_of_genus_eq_one (S.presheaf.stalk p) _ hR _ _
      (MorphismProperty.of_isPullback H ‹_›) (MorphismProperty.of_isPullback H ‹_›)
      (MorphismProperty.of_isPullback H ‹_›)
      (pullback.lift (t ≫ s) (𝟙 _) (by simp [hs])) (pullback.lift_snd ..) hgp
  refine ⟨W, inferInstance, e.inv ≫ pullback.fst π t, ?_⟩
  exact H.of_iso e (.refl _) (.refl _) (.refl _)
    ((Category.comp_id _).trans (e.hom_inv_id_assoc _).symm) ((Category.comp_id _).trans he.symm)
    (by simp) (by simp [t])

end TauCeti.AlgebraicGeometry
