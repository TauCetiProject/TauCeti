/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Fpqc
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Pushforward
import TauCeti.AlgebraicGeometry.Curves.Degree.LocallyConstant
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Line bundles of positive degree on an elliptic curve

Let `E` be an elliptic curve over a scheme `S`, with structure morphism `π : E ⟶ S`, and let `M`
be a line bundle on `E` whose restriction `M_s` to the fibre `E_s` over the residue field of every
point `s` of `S` has positive degree. This file proves, over an arbitrary base `S`,

* `R^q π_* M = 0` for every `q > 0`
  (`EllipticCurveGeom.isZero_higherDirectImage_of_forall_eulerDegree_pos`);
* the formation of every `R^q π_* M` commutes with arbitrary base change `S' ⟶ S`, flat or not
  (`EllipticCurveGeom.higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_pos`),
  in particular so does that of `π_* M`
  (`EllipticCurveGeom.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_pos`);
* `π_* M` is finite locally free
  (`EllipticCurveGeom.isFiniteLocallyFree_pushforward_of_forall_eulerDegree_pos`),
  and it is a vector bundle of rank `d` when `M` has the same degree `d` on every fibre
  (`EllipticCurveGeom.isVectorBundleOfRank_pushforward_of_forall_eulerDegree_eq`).

The degree is read on the fibres over residue fields. It is unchanged by extension of the ground
field (`TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_pullback`), so these are the
hypotheses "the restriction of `M` to every geometric fibre has positive degree", respectively
"degree `d`", of Katz–Mazur 2.1. The pole sheaves `𝒪_E(n[0])`, `n > 0`, are the case of degree `n`
(`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PoleSheaf`).

## Implementation notes

On a fibre, which is a smooth proper geometrically connected curve of genus one, a line bundle of
positive degree has degree greater than `2g - 2 = 0`. Over a locally Noetherian base, cohomology and
base change then give the three conclusions for any family of such curves
(`TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Pushforward`).

An arbitrary base is reduced to this case by Noetherian approximation of the line bundle, not of
the curve. The conclusions can be checked on the flat cover of `S` by the bases of the charts of a
pointed Weierstrass atlas, over each of which `E` is the projective model of an elliptic
Weierstrass equation over a ring `A`. Every such equation is the base change of one, `W₀`, over a
Noetherian ring `R₀` (`WeierstrassCurve.exists_map_eq_of_isElliptic`). The line bundle on the
model over `A` is then the pullback of a line bundle `N` on the base change of `W₀` to a scheme `U`
of finite type over `R₀`, hence locally Noetherian (Stacks 01ZR,
`TauCeti.AlgebraicGeometry.exists_lineBundleClass_pullback_finiteType`). The degree of `N` on the
fibres is locally constant on `U`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isLocallyConstant_eulerDegree_fiber`), so it is
positive on an open `V` of `U`, which contains the image of `Spec A` because fibre degrees are
preserved by base change. Over the locally Noetherian scheme `V` the conclusions hold, and they
pass to `Spec A` because the higher direct images over `V` commute with every base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
* D. Mumford, *Abelian Varieties*, §5 (cohomology and base change).
* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-! ### The conclusions and their transfer -/

section Transfer

variable {X S : Scheme.{u}}

/-- The three conclusions about the higher direct images of a module `M` along `π`: they vanish in
positive degrees, their formation commutes with every base change, and the direct image is finite
locally free. -/
private def PositiveDegreeCohomology (π : X ⟶ S) (M : X.Modules) : Prop :=
  (∀ q, 0 < q → IsZero ((π.higherDirectImage q).obj M)) ∧
    (∀ q, π.HigherDirectImageCommutesWithBaseChange M q) ∧
      Scheme.Modules.isFiniteLocallyFree S ((π.higherDirectImage 0).obj M)

variable {π : X ⟶ S} {M : X.Modules}

/-- The three conclusions are carried along an isomorphism of coefficient modules. -/
private theorem PositiveDegreeCohomology.of_iso (h : PositiveDegreeCohomology π M) {M' : X.Modules}
    (e : M ≅ M') : PositiveDegreeCohomology π M' :=
  ⟨fun q hq ↦ (h.1 q hq).of_iso ((π.higherDirectImage q).mapIso e).symm,
    fun q ↦ (h.2.1 q).of_iso e,
    (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso ((π.higherDirectImage 0).mapIso e) h.2.2⟩

/-- The three conclusions pass to a base change: the higher direct images of the base change are
the pullbacks of the original ones, since their formation commutes with base change. -/
private theorem PositiveDegreeCohomology.of_isPullback (h : PositiveDegreeCohomology π M)
    {S' X' : Scheme.{u}} {π' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    (H : IsPullback g π' π t) :
    PositiveDegreeCohomology π' ((Scheme.Modules.pullback g).obj M) :=
  have := (h.2.1 0).isIso H
  ⟨fun q hq ↦ (h.2.1 q).isZero_higherDirectImage_of_isPullback H (h.1 q hq),
    fun q ↦ (h.2.1 q).of_isPullback H,
    (Scheme.Modules.isFiniteLocallyFree S').prop_of_iso
      (asIso ((higherDirectImageBaseChange H.w 0).app M))
      (Scheme.Modules.isFiniteLocallyFree_pullback t h.2.2)⟩

/-- Over a locally Noetherian base, the three conclusions hold for a line bundle on a proper smooth
geometrically connected curve whose degree on each fibre is greater than `2g - 2`, where `g` is the
genus of the fibre. -/
private theorem positiveDegreeCohomology_of_isLocallyNoetherian [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (L : InvertibleSheaf X)
    (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s)
          (Cohomology (InvertibleSheaf.trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        ((InvertibleSheaf.pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s)) :
    PositiveDegreeCohomology f L.obj :=
  ⟨fun q hq ↦ L.isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree h q hq,
    fun q ↦ (f.higherDirectImageCommutesWithBaseChange_iff _ q).2 fun _ _ _ _ _ H ↦
      L.isIso_higherDirectImageBaseChange_app_of_forall_two_mul_genus_sub_two_lt_eulerDegree h q H,
    (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app L.obj).symm
      (L.highDegreePushforward_obj h ▸ (L.highDegreePushforward h).property)⟩

end Transfer

/-! ### Projective Weierstrass models -/

/-- A line bundle on the base change of an elliptic curve along `t` has, on the fibre over `s`, the
degree that its pullback along a cartesian square has on the fibre over the corresponding point. -/
private theorem eulerDegree_fiber_of_isPullback {X S S' X' : Scheme.{u}} {π : X ⟶ S}
    [QuasiCompact π] [QuasiSeparated π] {π' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    (H : IsPullback g π' π t) {L : InvertibleSheaf X} {L' : InvertibleSheaf X'}
    (e : ((InvertibleSheaf.pullback g).obj L).obj ≅ L'.obj) (s : S') :
    letI := π'.fiberOverSpecResidueField s
    letI := π.fiberOverSpecResidueField (t s)
    ((InvertibleSheaf.pullback (π'.fiberι s)).obj L').eulerDegree (S'.residueField s) =
      ((InvertibleSheaf.pullback (π.fiberι (t s))).obj L).eulerDegree (S.residueField (t s)) := by
  let := π'.fiberOverSpecResidueField s
  exact (InvertibleSheaf.eulerDegree_congr _
    ((Scheme.Modules.pullback (π'.fiberι s)).mapIso e).symm).trans
      (H.eulerDegree_fiber_pullback L s)

section BaseChange

variable {S₀ : Scheme.{u}} (E₀ : EllipticCurveGeom S₀)

/-- Over a locally Noetherian scheme `T` over `S₀`, the three conclusions hold for a line bundle of
positive degree on every fibre of the base change of an elliptic curve `E₀` over `S₀` to `T`. -/
private theorem positiveDegreeCohomology_pullback_fst {T : Scheme.{u}} [IsLocallyNoetherian T]
    (t : T ⟶ S₀) (N : InvertibleSheaf (pullback t E₀.structureMap))
    (hN : ∀ x : T, letI := (pullback.fst t E₀.structureMap).fiberOverSpecResidueField x
      0 < ((InvertibleSheaf.pullback ((pullback.fst t E₀.structureMap).fiberι x)).obj
        N).eulerDegree (T.residueField x)) :
    PositiveDegreeCohomology (pullback.fst t E₀.structureMap) N.obj := by
  let f := pullback.fst t E₀.structureMap
  have hE : IsPullback (pullback.snd t E₀.structureMap) f E₀.structureMap t :=
    (IsPullback.of_hasPullback _ _).flip
  have : IsProper f := MorphismProperty.of_isPullback hE inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback hE inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback hE inferInstance
  refine positiveDegreeCohomology_of_isLocallyNoetherian f N fun x ↦ ?_
  let := f.fiberOverSpecResidueField x
  -- The fibres of `f` are fibres of the elliptic curve `E₀`, of genus one.
  rw [E₀.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover (𝟙 _)
    E₀.structureMap (Category.id_comp _) _ _
    ((IsPullback.of_hasPullback f (T.fromSpecResidueField x)).paste_horiz hE),
    Nat.cast_one, mul_one, sub_self]
  exact hN x

/-- Let `N` be a line bundle on the base change of an elliptic curve `E₀` to a locally Noetherian
scheme `T` over `S₀`, and `ι : Y ⟶ T` a morphism over `S₀` whose image avoids the points over
which `N` has nonpositive degree. Then the three conclusions hold for the pullback of `N` to the
base change of `E₀` to `Y`: they hold over the open of `T` where `N` has positive degree, through
which `ι` factors. -/
private theorem positiveDegreeCohomology_pullback_map {T Y : Over S₀} [IsLocallyNoetherian T.left]
    (N : InvertibleSheaf (pullback T.hom E₀.structureMap)) (ι : Y ⟶ T)
    (hι : ∀ y : Y.left,
      letI := (pullback.fst T.hom E₀.structureMap).fiberOverSpecResidueField (ι.left y)
      0 < ((InvertibleSheaf.pullback ((pullback.fst T.hom E₀.structureMap).fiberι
        (ι.left y))).obj N).eulerDegree (T.left.residueField (ι.left y))) :
    PositiveDegreeCohomology (pullback.fst Y.hom E₀.structureMap)
      ((Scheme.Modules.pullback ((Over.pullback E₀.structureMap).map ι).left).obj N.obj) := by
  let f := pullback.fst T.hom E₀.structureMap
  have : IsProper f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom E₀.structureMap).flip
      inferInstance
  have : SmoothOfRelativeDimension 1 f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom E₀.structureMap).flip
      inferInstance
  have := SmoothOfRelativeDimension.smooth 1 f
  -- The fibre degree of `N` is locally constant, so it is positive on an open `V` of `T`.
  let V : T.left.Opens := ⟨_, InvertibleSheaf.isLocallyConstant_eulerDegree_fiber f N (Set.Ioi 0)⟩
  let j : Y.left ⟶ V := IsOpenImmersion.lift V.ι ι.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hι y)
  let κ : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι
  -- `(Over.mk g).hom` is `g`.
  let ι' : Y ⟶ Over.mk (V.ι ≫ T.hom) := Over.homMk j (by
    change j ≫ V.ι ≫ T.hom = Y.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w ι)
  have hιι : ι' ≫ κ = ι := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  -- Over `V` the restriction of `N` has positive degree on every fibre.
  have hκ : IsPullback ((Over.pullback E₀.structureMap).map κ).left
      (pullback.fst (V.ι ≫ T.hom) E₀.structureMap) f V.ι :=
    Over.isPullback_pullback_map_left E₀.structureMap κ
  have hV := E₀.positiveDegreeCohomology_pullback_fst (V.ι ≫ T.hom)
    ((InvertibleSheaf.pullback ((Over.pullback E₀.structureMap).map κ).left).obj N) fun v ↦ by
      have hv : V.ι v ∈ V := v.property
      simp only [V, TopologicalSpace.Opens.mem_mk, Set.mem_preimage, Set.mem_Ioi] at hv
      rw [eulerDegree_fiber_of_isPullback hκ (Iso.refl _) v]
      exact hv
  -- The pullback of `N` to `Y` is the base change of its restriction to `V` along `j`.
  have hN : ((InvertibleSheaf.pullback ((Over.pullback E₀.structureMap).map ι').left).obj
      ((InvertibleSheaf.pullback ((Over.pullback E₀.structureMap).map κ).left).obj N)).obj ≅
        ((InvertibleSheaf.pullback ((Over.pullback E₀.structureMap).map ι).left).obj N).obj := by
    refine (LineBundleClass.mk_eq_mk_iff.1 ?_).some
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      ← Over.comp_left, ← Functor.map_comp, hιι, LineBundleClass.pullback_mk]
  exact (hV.of_isPullback (Over.isPullback_pullback_map_left E₀.structureMap ι')).of_iso hN

end BaseChange

/-- The three conclusions hold for a line bundle of positive degree on every fibre of the
projective model of an elliptic Weierstrass equation over a ring. -/
private theorem positiveDegreeCohomology_projModelOver {A : Type u} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] (M : InvertibleSheaf W.projModel)
    (hM : ∀ s, letI := W.projModelOver.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (W.projModelOver.fiberι s)).obj M).eulerDegree
        ((Spec (.of A)).residueField s)) :
    PositiveDegreeCohomology W.projModelOver M.obj := by
  -- The equation is the base change of an equation `W₀` over a Noetherian ring `R₀`.
  obtain ⟨R₀, _, _, _, W₀, _, φ, rfl⟩ := W.exists_map_eq_of_isElliptic
  let E₀ := W₀.toEllipticCurveGeom
  let r := Spec.map (CommRingCat.ofHom φ)
  have H₀ := (W₀.isPullback_projModelBaseChange_comp_toEllipticCurveGeomIso_inv φ).flip
  let e := H₀.isoPullback
  have he : IsPullback e.hom (W₀.map φ).projModelOver (pullback.fst r E₀.structureMap) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [H₀.isoPullback_hom_fst, Category.comp_id]⟩
  -- The class of `M` comes from the base change of `E₀` to a scheme `U` of finite type over `R₀`,
  -- hence locally Noetherian.
  obtain ⟨U, _, _, ι, b, hb⟩ := exists_lineBundleClass_pullback_finiteType E₀.structureMap r
    (LineBundleClass.pullback e.inv (LineBundleClass.mk M))
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective b
  have heM : ((InvertibleSheaf.pullback (e.hom ≫ ((Over.pullback E₀.structureMap).map ι).left)).obj
      N).obj ≅ M.obj := by
    refine (LineBundleClass.mk_eq_mk_iff.1 ?_).some
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp, hb,
      LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]
  -- Fibre degrees are preserved by base change, so `N` has positive degree at the image of `ι`.
  have hP := he.paste_horiz (Over.isPullback_pullback_map_left E₀.structureMap ι)
  rw [Category.id_comp] at hP
  have h := E₀.positiveDegreeCohomology_pullback_map N ι fun s ↦ by
    rw [← eulerDegree_fiber_of_isPullback hP heM s]
    exact hM s
  exact (h.of_isPullback he).of_iso
    ((Scheme.Modules.pullbackComp _ _).app N.obj ≪≫ heM)

/-! ### Arbitrary bases -/

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {M : InvertibleSheaf E.carrier}

/-- The fibre of an elliptic curve over the residue field of a point has genus one. -/
private theorem finrank_cohomology_one_trivial_fiber (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    finrank (S.residueField s)
      (Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) = 1 := by
  let := E.structureMap.fiberOverSpecResidueField s
  exact E.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover (𝟙 _)
    E.structureMap (Category.id_comp _) _ _
    (IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s))

/-- The three conclusions hold for every line bundle of positive degree on the fibres of an
elliptic curve: they can be checked on the flat cover of the base by the bases of the charts of a
pointed Weierstrass atlas, over each of which the curve is the projective model of an elliptic
Weierstrass equation. -/
private theorem positiveDegreeCohomology
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s)) :
    PositiveDegreeCohomology E.structureMap M.obj := by
  obtain ⟨A⟩ := E.localModel
  let c := A.chart
  -- The bases of the charts, as spectra of their coefficient rings, cover `S`.
  let g (i : A.index) : Spec (c i).ring ⟶ S := (c i).baseIso.inv ≫ (c i).baseMap
  let 𝒰 : S.OpenCover := A.openCover.copy A.index (fun i ↦ Spec (c i).ring) g (Equiv.refl _)
    (fun i ↦ (c i).baseIso.symm) fun _ ↦ rfl
  have hg (s : S) : ∃ i, s ∈ Set.range (g i) := 𝒰.exists_eq s
  have hfpqc : Sieve.ofArrows _ g ∈ Scheme.fpqcTopology S :=
    Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  have H (i : A.index) := (c i).isPullback_modelIso_inv_toTotal
  -- On each chart the conclusions hold for the pullback of `M`, which has positive degree on the
  -- fibres of the projective model of the chart's equation.
  have hW (i : A.index) : PositiveDegreeCohomology (c i).equation.projModelOver
      ((Scheme.Modules.pullback ((c i).modelIso.inv ≫ (c i).toTotal)).obj M.obj) :=
    positiveDegreeCohomology_projModelOver (c i).equation
      ((InvertibleSheaf.pullback ((c i).modelIso.inv ≫ (c i).toTotal)).obj M) fun s ↦ by
        rw [eulerDegree_fiber_of_isPullback (H i) (Iso.refl _) s]
        exact hM _
  let π := E.structureMap
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_, ?_⟩
  · exact (π.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).1 q hq
  · exact (π.higherDirectImageCommutesWithBaseChange_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).2.1 q
  · exact (π.isFiniteLocallyFree_higherDirectImage_iff_of_fpqc _ 0 H hfpqc).2 fun i ↦ (hW i).2.2

/-- **Vanishing of the higher direct images.** For an elliptic curve `π : E ⟶ S` over an
arbitrary scheme and a line bundle `M` on `E` of positive degree on the fibre over every point of
`S`, `R^q π_* M = 0` for every `q > 0`; in particular `R¹ π_* M = 0`. -/
theorem isZero_higherDirectImage_of_forall_eulerDegree_pos
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s)) {q : ℕ} (hq : 0 < q) :
    IsZero ((E.structureMap.higherDirectImage q).obj M.obj) :=
  (E.positiveDegreeCohomology hM).1 q hq

/-- **Cohomology and base change in positive degree.** For an elliptic curve `π : E ⟶ S` over an
arbitrary scheme and a line bundle `M` on `E` of positive degree on the fibre over every point of
`S`, the formation of every higher direct image `R^q π_* M` commutes with every base change
`S' ⟶ S`, flat or not. -/
theorem higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_pos
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s)) (q : ℕ) :
    E.structureMap.HigherDirectImageCommutesWithBaseChange M.obj q :=
  (E.positiveDegreeCohomology hM).2.1 q

/-- **The direct image is locally free.** For an elliptic curve `π : E ⟶ S` over an arbitrary
scheme and a line bundle `M` on `E` of positive degree on the fibre over every point of `S`, the
sheaf `π_* M` is finite locally free. -/
theorem isFiniteLocallyFree_pushforward_of_forall_eulerDegree_pos
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s)) :
    Scheme.Modules.isFiniteLocallyFree S
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj) :=
  (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso
    ((E.structureMap.higherDirectImageZeroIso).app _) (E.positiveDegreeCohomology hM).2.2

/-- **The direct image commutes with base change.** For an elliptic curve `π : E ⟶ S` over an
arbitrary scheme, a line bundle `M` on `E` of positive degree on the fibre over every point of `S`
and any cartesian square over `π`, the base change map `g^* π_* M ⟶ π'_* g'^* M` is an
isomorphism. -/
theorem isIso_pushforwardBaseChange_app_of_forall_eulerDegree_pos
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s)) {X' S' : Scheme.{u}} {g' : X' ⟶ E.carrier} {f' : X' ⟶ S'}
    {g : S' ⟶ S} (H : IsPullback g' f' E.structureMap g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M.obj) :=
  (E.structureMap.higherDirectImageCommutesWithBaseChange_zero_iff _).1
    (E.higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_pos hM 0) H

/-- **The direct image is a vector bundle of rank `d`.** For an elliptic curve `π : E ⟶ S` over an
arbitrary scheme and a line bundle `M` on `E` of the same degree `d > 0` on the fibre over every
point of `S`, the sheaf `π_* M` is a vector bundle of rank `d` on `S`. -/
theorem isVectorBundleOfRank_pushforward_of_forall_eulerDegree_eq {d : ℕ} (hd : 0 < d)
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s) = d) :
    Scheme.Modules.isVectorBundleOfRank S d
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj) := by
  have hM' (s : S) : letI := E.structureMap.fiberOverSpecResidueField s
      0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s) := by
    rw [hM s]
    exact_mod_cast hd
  obtain ⟨-, hc, hfin⟩ := E.positiveDegreeCohomology hM'
  refine (Scheme.Modules.isVectorBundleOfRank S d).prop_of_iso
    ((E.structureMap.higherDirectImageZeroIso).app _)
    (Scheme.Modules.isVectorBundleOfRank_iff.2
      ⟨hfin, (FiniteLocallyFreeSheaf.isConstantRank_iff _ d).2 fun s ↦ ?_⟩)
  -- The rank at `s` is the dimension of the sections of `M` on the fibre, which is `d` by
  -- Riemann–Roch on a curve of genus one.
  rw [E.structureMap.rank_higherDirectImage_eq_fiberCohomologyFinrank _ 0 s hfin
    ((hc 0).isIso (IsPullback.of_hasPullback _ _))]
  have h :=
    (M.subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
      (f := E.structureMap) s
      (by rw [E.finrank_cohomology_one_trivial_fiber s]; simpa using hM' s)).2
  rw [E.finrank_cohomology_one_trivial_fiber s, hM s] at h
  omega

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
