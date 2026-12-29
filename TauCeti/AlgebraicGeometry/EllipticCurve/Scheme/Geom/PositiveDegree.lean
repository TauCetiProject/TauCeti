/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Fpqc
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Pushforward
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.LocallyConstant

/-!
# Line bundles of positive fibre degree on an elliptic curve

Let `E` be an elliptic curve over a scheme `S`, with structure morphism `π : E ⟶ S`, and let `M`
be a line bundle on `E` whose restriction to the fibre over every point of `S` has positive degree.
This file proves, over an arbitrary base `S`,

* `R^q π_* M = 0` for every `q > 0`
  (`EllipticCurveGeom.isZero_higherDirectImage_of_forall_eulerDegree_fiber_pos`),
  in particular `R¹ π_* M = 0`;
* the formation of every `R^q π_* M` commutes with arbitrary base change `S' ⟶ S`, flat or not
  (`EllipticCurveGeom.higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_fiber_pos`),
  in particular so does that of `π_* M`
  (`EllipticCurveGeom.isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos`);
* if `M` has the same degree `d > 0` on every fibre, `π_* M` is locally free of rank `d`
  (`EllipticCurveGeom.isVectorBundleOfRank_pushforward_of_forall_eulerDegree_fiber_eq`).

The degree is read on the fibres over the residue fields of `S`. It is the degree on every fibre
over a field-valued point as well, since the degree does not change under extension of the ground
field (`CategoryTheory.IsPullback.eulerDegree_fiber_pullback`), so the hypothesis is the same as
asking for the same condition on every geometric fibre.

This is the positive-degree theorem of Katz–Mazur 2.1–2.2 needed for elliptic autoduality, the
analogue for an arbitrary invertible sheaf of the theorem on the pole sheaves `𝒪_E(n[0])`.

## Implementation notes

Over a locally Noetherian base the three statements are the theorem on line bundles of degree
greater than `2g - 2` on a family of curves, here of genus one
(`InvertibleSheaf.isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree`
and its companions): the first cohomology vanishes on every fibre, and a curve has no cohomology
above degree one, so every base change map is bijective by the theorem on cohomology and base
change. The base need not be reduced.

An arbitrary base is reduced to this case chart by chart. Over the base `Spec R` of a chart of a
pointed Weierstrass atlas, `E` is the projective model of an elliptic Weierstrass equation, the
base change of the elliptic curve `E₀` of an equation over a Noetherian integral domain `R₀`
(`WeierstrassCurve.exists_map_eq_of_isElliptic`). The class of `M` then comes from a line bundle
on the base change of `E₀` to an affine scheme `U` of finite type over `R₀` through which
`Spec R ⟶ Spec R₀` factors (`TauCeti.AlgebraicGeometry.exists_lineBundleClass_pullback_finiteType`).
The scheme `U` is Noetherian, and the fibre degree of that line bundle is a locally constant
function on it (`TauCeti.AlgebraicGeometry.isLocallyConstant_relativePicardFiberDegree`), so the
points where it has positive degree (or degree `d`) form an open subscheme `D` of `U`. It
contains the image of `Spec R`, since degrees are preserved by base change. Over `D` the
Noetherian case applies, and its three conclusions pass to `Spec R`, because the higher direct
images over `D` commute with every base change. Finally, the three properties can be checked on
the flat cover of `S` by the bases of the charts
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective` and its
companions).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.1–2.2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11.
* [The Stacks Project, Lemma 32.10.2, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-! ### The three conclusions and their transfer -/

section Transfer

variable {S X : Scheme.{u}}

/-- The three conclusions about the higher direct images of a module `M` along `π`, for a line
bundle whose fibre degrees lie in a set `A` of positive integers: they vanish in positive degrees,
their formation commutes with every base change, and the direct image is a vector bundle of rank
`d` when `d` is the only possible degree. -/
private def PositiveDegreeCohomology (π : X ⟶ S) (M : X.Modules) (A : Set ℤ) : Prop :=
  (∀ q, 0 < q → IsZero ((π.higherDirectImage q).obj M)) ∧
    (∀ q, π.HigherDirectImageCommutesWithBaseChange M q) ∧
      ∀ d : ℕ, A ⊆ {(d : ℤ)} →
        Scheme.Modules.isVectorBundleOfRank S d ((π.higherDirectImage 0).obj M)

variable {π : X ⟶ S} {M : X.Modules} {A : Set ℤ}

/-- The three conclusions are carried along an isomorphism of coefficient modules. -/
private theorem PositiveDegreeCohomology.of_iso (h : PositiveDegreeCohomology π M A)
    {M' : X.Modules} (e : M ≅ M') : PositiveDegreeCohomology π M' A :=
  ⟨fun q hq ↦ (h.1 q hq).of_iso ((π.higherDirectImage q).mapIso e).symm,
    fun q ↦ (h.2.1 q).of_iso e,
    fun d hd ↦ (Scheme.Modules.isVectorBundleOfRank S d).prop_of_iso
      ((π.higherDirectImage 0).mapIso e) (h.2.2 d hd)⟩

/-- The three conclusions pass to a base change: the higher direct images of the base change are
the pullbacks of the original ones, since their formation commutes with base change. -/
private theorem PositiveDegreeCohomology.of_isPullback (h : PositiveDegreeCohomology π M A)
    {S' X' : Scheme.{u}} {π' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S}
    (H : IsPullback g π' π t) :
    PositiveDegreeCohomology π' ((Scheme.Modules.pullback g).obj M) A :=
  ⟨fun q hq ↦ (h.2.1 q).isZero_higherDirectImage_of_isPullback H (h.1 q hq),
    fun q ↦ (h.2.1 q).of_isPullback H,
    fun d hd ↦ (h.2.1 0).isVectorBundleOfRank_higherDirectImage_of_isPullback H (h.2.2 d hd)⟩

end Transfer

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {M : InvertibleSheaf E.carrier} {A : Set ℤ}

/-! ### A locally Noetherian base -/

/-- The fibres of an elliptic curve have genus one. -/
private theorem finrank_cohomology_one_fiber (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    finrank (S.residueField s)
      (Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) = 1 := by
  let := E.structureMap.fiberOverSpecResidueField s
  exact E.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover (𝟙 _)
    E.structureMap (Category.id_comp _) _ _
    (IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s))

/-- Over a locally Noetherian base, the three conclusions hold for a line bundle of positive degree
on every fibre: it has degree greater than `2g - 2` on curves of genus one. -/
private theorem positiveDegreeCohomology_of_isLocallyNoetherian [IsLocallyNoetherian S]
    (hA : ∀ n ∈ A, 0 < n) (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s) ∈ A) :
    PositiveDegreeCohomology E.structureMap M.obj A := by
  let π := E.structureMap
  have := SmoothOfRelativeDimension.smooth 1 π
  have h (s : S) : letI := π.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s)
        (Cohomology (InvertibleSheaf.trivial (π.fiber s)).obj 1) : ℤ) - 2 <
      ((InvertibleSheaf.pullback (π.fiberι s)).obj M).eulerDegree (S.residueField s) := by
    rw [E.finrank_cohomology_one_fiber s, Nat.cast_one, mul_one, sub_self]
    exact hA _ (hM s)
  refine ⟨M.isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree h,
    M.higherDirectImageCommutesWithBaseChange_of_forall_two_mul_genus_sub_two_lt_eulerDegree h,
    fun d hd ↦ ?_⟩
  -- The rank of the direct image at `s` is `d + 1 - g = d`.
  have hr (s : S) : letI := π.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (π.fiberι s)).obj M).eulerDegree (S.residueField s) + 1 -
        finrank (S.residueField s) (Cohomology (InvertibleSheaf.trivial (π.fiber s)).obj 1) =
          (d : ℤ) := by
    rw [E.finrank_cohomology_one_fiber s, hd (hM s)]
    omega
  have hV := (M.highDegreePushforwardFixedRank (f := π) h d hr).isVectorBundleOfRank_obj_obj
  rw [InvertibleSheaf.highDegreePushforwardFixedRank_obj_obj] at hV
  exact (Scheme.Modules.isVectorBundleOfRank S d).prop_of_iso
    (π.higherDirectImageZeroIso.app M.obj).symm hV

/-! ### The projective model of an elliptic Weierstrass equation -/

/-- **A Noetherian model of a Weierstrass curve with a line bundle.** The projective model of an
elliptic Weierstrass equation, with a line bundle `M` on it, is the base change of an elliptic
curve `E₀` to a scheme over `Spec R`, along a map to a Noetherian scheme `U` over the base of `E₀`,
and `M` is the pullback of a line bundle on that base change. -/
private theorem exists_isPullback_pullback_fst_lineBundle {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (M : InvertibleSheaf W.projModel) :
    ∃ (S₀ : Scheme.{u}) (E₀ : EllipticCurveGeom S₀) (U : Over S₀) (_ : IsNoetherian U.left)
      (k : W.projModel ⟶ pullback U.hom E₀.structureMap) (ι : Spec (.of R) ⟶ U.left)
      (B : InvertibleSheaf (pullback U.hom E₀.structureMap)),
      IsPullback k W.projModelOver (pullback.fst U.hom E₀.structureMap) ι ∧
        LineBundleClass.pullback k (LineBundleClass.mk B) = LineBundleClass.mk M := by
  -- The equation is the base change of the equation of `E₀` over a Noetherian domain `R₀`.
  obtain ⟨R₀, _, _, _, W₀, _, φ, rfl⟩ := W.exists_map_eq_of_isElliptic
  let E₀ := W₀.toEllipticCurveGeom
  let r : Spec (.of R) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom φ)
  have H : IsPullback _ (W₀.map φ).projModelOver E₀.structureMap r :=
    W₀.isPullback_projModelBaseChange_comp_toEllipticCurveGeomIso_inv φ
  -- The class of `M` comes from a line bundle `B` on the base change of `E₀` to an affine scheme
  -- `U` of finite type over `R₀`, through which `r` factors by `ι`.
  let e : (W₀.map φ).projModel ≅ pullback r E₀.structureMap := H.flip.isoPullback
  obtain ⟨U, _, _, ι, b, hb⟩ := exists_lineBundleClass_pullback_finiteType E₀.structureMap r
    (LineBundleClass.pullback e.inv (LineBundleClass.mk M))
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective b
  let m := ((Over.pullback E₀.structureMap).map ι).left
  have hfst : m ≫ pullback.fst U.hom E₀.structureMap = pullback.fst r E₀.structureMap ≫ ι.left := by
    simp [m]
  have hsnd : m ≫ pullback.snd U.hom E₀.structureMap = pullback.snd r E₀.structureMap := by
    simp [m]
  refine ⟨_, E₀, U, isNoetherian_of_finiteType U.hom, e.hom ≫ m, ι.left, B, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := pullback.snd U.hom E₀.structureMap)
      (v₁₃ := E₀.structureMap) (h₂₂ := U.hom) ?_ ?_ (IsPullback.of_hasPullback _ _).flip
    · have hr : ι.left ≫ U.hom = r := Over.w ι
      rwa [Category.assoc, hsnd, H.flip.isoPullback_hom_snd, hr]
    · rw [Category.assoc, hfst, H.flip.isoPullback_hom_fst_assoc]
  · rw [← LineBundleClass.pullback_comp, hb, LineBundleClass.pullback_comp, e.hom_inv_id,
      LineBundleClass.pullback_id]

/-- **Restriction to an open of the Noetherian model.** Let `E₀` be an elliptic curve over `S₀`,
`U` a locally Noetherian scheme over `S₀`, and `B` a line bundle on the base change of `E₀` to `U`
with degrees in a set `A` of positive integers on the fibres over the points of an open `D` of `U`.
Then the three conclusions
hold for the pullback of `B` to every base change along a morphism to `U` that factors through
`D`. -/
private theorem positiveDegreeCohomology_of_isPullback_of_factors {S₀ : Scheme.{u}}
    (E₀ : EllipticCurveGeom S₀) {U : Over S₀} [IsLocallyNoetherian U.left]
    (B : InvertibleSheaf (pullback U.hom E₀.structureMap)) (D : U.left.Opens)
    (hA : ∀ n ∈ A, 0 < n)
    (hB : ∀ t ∈ D, letI := (pullback.fst U.hom E₀.structureMap).fiberOverSpecResidueField t
      ((InvertibleSheaf.pullback ((pullback.fst U.hom E₀.structureMap).fiberι t)).obj B).eulerDegree
        (U.left.residueField t) ∈ A)
    {X T : Scheme.{u}} {k : X ⟶ pullback U.hom E₀.structureMap} {π : X ⟶ T} {ι : T ⟶ D}
    (Hk : IsPullback k π (pullback.fst U.hom E₀.structureMap) (ι ≫ D.ι)) :
    PositiveDegreeCohomology π ((Scheme.Modules.pullback k).obj B.obj) A := by
  -- The base change `E₂` of `E₀` to `D`, with the pullback of `B`, which has degrees in `A` on the
  -- fibres.
  let E₂ := E₀.baseChange (D.ι ≫ U.hom)
  let j : E₂.carrier ⟶ pullback U.hom E₀.structureMap :=
    (E₀.baseChangeIso _).hom ≫ pullback.lift (pullback.snd _ _ ≫ D.ι) (pullback.fst _ _)
      (by simp [pullback.condition])
  have Hj : IsPullback j E₂.structureMap (pullback.fst U.hom E₀.structureMap) D.ι := by
    refine IsPullback.of_right (h₁₂ := pullback.snd U.hom E₀.structureMap)
      (v₁₃ := E₀.structureMap) (h₂₂ := U.hom) ?_ (by simp [j, E₂])
      (IsPullback.of_hasPullback _ _).flip
    simpa [j] using E₀.isPullback_baseChange (D.ι ≫ U.hom)
  have h₂ := E₂.positiveDegreeCohomology_of_isLocallyNoetherian
    (M := (InvertibleSheaf.pullback j).obj B) hA fun t ↦ by
      rw [Hj.eulerDegree_fiber_pullback B t]
      exact hB _ t.property
  -- The base change along `ι` passes through `E₂`.
  let k' := Hj.lift k (π ≫ ι) (by rw [Category.assoc]; exact Hk.w)
  have hk' : k' ≫ j = k := Hj.lift_fst _ _ _
  obtain ⟨e⟩ : Nonempty
      (((InvertibleSheaf.pullback k').obj ((InvertibleSheaf.pullback j).obj B)).obj ≅
        ((InvertibleSheaf.pullback k).obj B).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      hk']
  exact (h₂.of_isPullback (IsPullback.of_right (by rwa [hk']) (Hj.lift_snd _ _ _) Hj)).of_iso e

/-- The three conclusions hold for a line bundle with degrees in a set `A` of positive integers on
the fibres of the projective model of an elliptic Weierstrass equation. The model and the line
bundle come from a Noetherian scheme `U`, on which the points of degree in `A` form an open
subscheme `D`, and `D` contains the image of the base. -/
private theorem positiveDegreeCohomology_projModelOver {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (M : InvertibleSheaf W.projModel)
    (hA : ∀ n ∈ A, 0 < n)
    (hM : ∀ s : Spec (.of R), letI := W.projModelOver.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (W.projModelOver.fiberι s)).obj M).eulerDegree
        ((Spec (.of R)).residueField s) ∈ A) :
    PositiveDegreeCohomology W.projModelOver M.obj A := by
  obtain ⟨S₀, E₀, U, _, k, ι, B, Hk, hk⟩ := exists_isPullback_pullback_fst_lineBundle W M
  let f₁ := pullback.fst U.hom E₀.structureMap
  -- The fibre degree of `B` is locally constant on the Noetherian scheme `U`, so the points of
  -- degree in `A` form an open subscheme `D`.
  let deg (t : U.left) : ℤ := relativePicardFiberDegree E₀.structureMap (T := op U)
    (U.left.fromSpecResidueField t) (QuotientGroup.mk (LineBundleClass.mk B))
  have hdeg (t : U.left) : deg t = letI := f₁.fiberOverSpecResidueField t
      ((InvertibleSheaf.pullback (f₁.fiberι t)).obj B).eulerDegree (U.left.residueField t) := by
    refine (relativePicardFiberDegree_mk_eq_eulerDegree_pullback E₀.structureMap (T := U)
      (U.left.fromSpecResidueField t) _).trans ?_
    rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    rfl
  let D : U.left.Opens := ⟨deg ⁻¹' A,
    isLocallyConstant_relativePicardFiberDegree E₀.structureMap U _ A⟩
  -- The image of `Spec R` lies in `D`, as degrees are preserved by base change.
  have hι : Set.range ι ⊆ Set.range D.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    change deg (ι p) ∈ A
    rw [hdeg, ← Hk.eulerDegree_fiber_pullback B p, ← LineBundleClass.eulerDegree_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hk,
      LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
    exact hM p
  obtain ⟨e⟩ : Nonempty (((InvertibleSheaf.pullback k).obj B).obj ≅ M.obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk, hk]
  refine (positiveDegreeCohomology_of_isPullback_of_factors E₀ B D hA (fun t ht ↦ ?_)
    (ι := IsOpenImmersion.lift D.ι ι hι) (by rwa [IsOpenImmersion.lift_fac])).of_iso e
  rw [← hdeg]
  exact ht

/-! ### An arbitrary base -/

variable (M)

/-- The three conclusions hold for a line bundle with degrees in a set `A` of positive integers on
the fibres of an elliptic curve: they can be checked on the flat cover of the base by the bases of
the charts of a pointed Weierstrass atlas, over each of which the curve is the projective model of
an elliptic Weierstrass equation. -/
private theorem positiveDegreeCohomology (hA : ∀ n ∈ A, 0 < n)
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s) ∈ A) :
    PositiveDegreeCohomology E.structureMap M.obj A := by
  obtain ⟨At⟩ := E.localModel
  let c := At.chart
  -- The bases of the charts, as spectra of their coefficient rings, cover `S`.
  let g (i : At.index) : Spec (c i).ring ⟶ S := (c i).baseIso.inv ≫ (c i).baseMap
  let 𝒰 : S.OpenCover := At.openCover.copy At.index (fun i ↦ Spec (c i).ring) g (Equiv.refl _)
    (fun i ↦ (c i).baseIso.symm) fun _ ↦ rfl
  have hg (s : S) : ∃ i, s ∈ Set.range (g i) := 𝒰.exists_eq s
  have hfpqc : Sieve.ofArrows _ g ∈ Scheme.fpqcTopology S :=
    Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  have H (i : At.index) := (c i).isPullback_modelIso_inv_toTotal
  -- On each chart the pullback of `M` has its degrees in `A` on the fibres.
  have hW (i : At.index) : PositiveDegreeCohomology (c i).equation.projModelOver
      ((Scheme.Modules.pullback ((c i).modelIso.inv ≫ (c i).toTotal)).obj M.obj) A :=
    positiveDegreeCohomology_projModelOver (c i).equation
      ((InvertibleSheaf.pullback ((c i).modelIso.inv ≫ (c i).toTotal)).obj M) hA fun s ↦ by
        rw [(H i).eulerDegree_fiber_pullback M s]
        exact hM _
  let π := E.structureMap
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_, fun d hd ↦ ?_⟩
  · exact (π.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).1 q hq
  · exact (π.higherDirectImageCommutesWithBaseChange_iff_of_flat_of_jointlySurjective _ q H hg).2
      fun i ↦ (hW i).2.1 q
  · exact (π.isVectorBundleOfRank_higherDirectImage_iff_of_fpqc _ 0 H hfpqc d).2
      fun i ↦ (hW i).2.2 d hd

section Positive

variable (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
  0 < ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree (S.residueField s))

include hM

/-- **Vanishing of the higher direct images in positive fibre degree.** Let `π : E ⟶ S` be an
elliptic curve over an arbitrary scheme and `M` a line bundle on `E` of positive degree on every
fibre. Then `R^q π_* M = 0` for every `q > 0`; in particular `R¹ π_* M = 0`. -/
theorem isZero_higherDirectImage_of_forall_eulerDegree_fiber_pos {q : ℕ} (hq : 0 < q) :
    IsZero ((E.structureMap.higherDirectImage q).obj M.obj) :=
  (E.positiveDegreeCohomology M (A := Set.Ioi 0) (fun _ h ↦ h) hM).1 q hq

/-- **Cohomology and base change in positive fibre degree.** Let `π : E ⟶ S` be an elliptic curve
over an arbitrary scheme and `M` a line bundle on `E` of positive degree on every fibre. Then the
formation of every higher direct image `R^q π_* M` commutes with every base change `S' ⟶ S`, flat
or not. -/
theorem higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_fiber_pos (q : ℕ) :
    E.structureMap.HigherDirectImageCommutesWithBaseChange M.obj q :=
  (E.positiveDegreeCohomology M (A := Set.Ioi 0) (fun _ h ↦ h) hM).2.1 q

/-- **The direct image in positive fibre degree commutes with base change.** Let `π : E ⟶ S` be an
elliptic curve over an arbitrary scheme and `M` a line bundle on `E` of positive degree on every
fibre. Then for every cartesian square over `π` the base change map `g^* π_* M ⟶ π'_* g'^* M` is
an isomorphism. -/
theorem isIso_pushforwardBaseChange_app_of_forall_eulerDegree_fiber_pos {X' S' : Scheme.{u}}
    {g' : X' ⟶ E.carrier} {f' : X' ⟶ S'} {g : S' ⟶ S}
    (H : IsPullback g' f' E.structureMap g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app M.obj) :=
  (E.structureMap.higherDirectImageCommutesWithBaseChange_zero_iff _).1
    (E.higherDirectImageCommutesWithBaseChange_of_forall_eulerDegree_fiber_pos M hM 0) H

end Positive

/-- **The direct image in positive fibre degree is locally free of rank `d`.** Let `π : E ⟶ S` be
an elliptic curve over an arbitrary scheme and `M` a line bundle on `E` of the same degree `d > 0`
on every fibre. Then `π_* M` is a vector bundle of rank `d` on `S`. -/
theorem isVectorBundleOfRank_pushforward_of_forall_eulerDegree_fiber_eq {d : ℕ} (hd : 0 < d)
    (hM : ∀ s : S, letI := E.structureMap.fiberOverSpecResidueField s
      ((InvertibleSheaf.pullback (E.structureMap.fiberι s)).obj M).eulerDegree
        (S.residueField s) = d) :
    Scheme.Modules.isVectorBundleOfRank S d
      ((Scheme.Modules.pushforward E.structureMap).obj M.obj) :=
  (Scheme.Modules.isVectorBundleOfRank S d).prop_of_iso
    ((E.structureMap.higherDirectImageZeroIso).app _)
    ((E.positiveDegreeCohomology M (A := {(d : ℤ)})
      (fun _ hn ↦ (Set.mem_singleton_iff.1 hn).symm ▸ Int.natCast_pos.2 hd)
      fun s ↦ Set.mem_singleton_iff.2 (hM s)).2.2 d subset_rfl)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
