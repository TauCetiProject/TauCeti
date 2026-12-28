/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Morphism
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.PicardScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve
import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# The Jacobian of a curve over a field

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k`, possibly
without a rational point. The degree-zero component `Pic⁰_{X/k}` of its relative Picard fppf sheaf
is represented by a scheme `picardComponent f 0` (`hasPicardComponent_of_field`). That scheme is a
commutative group scheme under tensor product of line-bundle classes, and it is

* proper over `k` (`isProper_picardComponent_of_field`), since it is separated as a group
  scheme over a field and universally closed because Abel–Jacobi maps from powers of the curve
  cover it after a base change where the curve acquires a point;
* geometrically integral over `k` (`geometricallyIntegral_picardComponent_zero_of_field`), since it
  is smooth (see **Dimension** below) and geometrically irreducible, as the image of the same
  Abel–Jacobi maps.

So it is an abelian variety, the **Jacobian** `jacobian f : AbelianVariety k` of the curve. Its
underlying group scheme is `Pic⁰_{X/k}` itself (`jacobian_toOver`, `commGrpMk_jacobian_toOver`), so
the Jacobian represents the degree-zero Picard sheaf (`jacobianRepresentableBy`, and
`jacobianMulRepresentableBy` for the sheaf written multiplicatively), and over every field `K / k`
where the curve has a rational point its `K`-points are the degree-zero line-bundle classes on
`X_K` (`picardComponentZeroToLineBundleClassOfSection`). No rational point of `X` enters the
definition.

* **Base change.** For a field extension `K / k`, the Jacobian of the base-changed curve `X_K` is
  the base change of the Jacobian of `X` (`jacobianBaseChangeIso`), through the isomorphism
  `picardComponentBaseChangeIso` at degree zero.
* **Dimension.** For a curve of genus `g`, every degree component `Picᵈ_{X/k}` is smooth of
  relative dimension `g` over `k` (`smoothOfRelativeDimension_picardComponent_of_field`), so the
  Jacobian has dimension `g` (`AlgebraicGeometry.Scheme.dim_jacobian`). Over a separable closure
  `K` of `k` the curve keeps its genus and its Picard scheme exists and is smooth of relative
  dimension `g` (`smoothOfRelativeDimension_picardComponent_of_isSepClosed`); this descends along
  `Spec K ⟶ Spec k` to `Pic⁰_{X/k}`, and from there to its torsors `Picᵈ_{X/k}`.
* **Genus zero.** For a curve of genus zero every degree component of the Picard scheme is
  `Spec k` (`AlgebraicGeometry.Scheme.isIso_picardComponent_hom_of_genus_eq_zero`), so the
  Jacobian is the zero abelian variety (`isZero_jacobian_of_genus_eq_zero`). For the pointless real
  conic, the Jacobian is `Spec ℝ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.jacobian`: the Jacobian `Pic⁰_{X/k}` as an abelian variety over `k`;
* `TauCeti.AlgebraicGeometry.jacobianBaseChangeIso`: the Jacobian commutes with extension of the
  base field;
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_picardComponent_of_field`: the Picard
  components of a curve of genus `g` are smooth of relative dimension `g`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_picardComponent_of_field`: they have
  dimension `g`;
* `TauCeti.AlgebraicGeometry.geometricallyIntegral_picardComponent_of_field`: the Picard
  components of a curve are geometrically integral;
* `AlgebraicGeometry.Scheme.smoothOfRelativeDimension_jacobian`: the Jacobian is smooth of
  relative dimension the genus of the curve;
* `AlgebraicGeometry.Scheme.dim_jacobian`: the Jacobian of a curve has dimension the genus;
* `AlgebraicGeometry.Scheme.isZero_jacobian_of_genus_eq_zero`: a curve of genus zero has zero
  Jacobian.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 1 (Remark 1.4
  and Theorem 1.6), for the Jacobian of a curve without a rational point as the representing
  scheme of `Pic⁰`, and Remark 1.4 (e) for its dimension.
* The Stacks Project, *Picard schemes of curves*,
  [Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0).
-/

public section

open CategoryTheory Limits MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

section Dimension

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- **The Picard components of a curve over a field are smooth of relative dimension the
genus.** For a smooth proper geometrically connected curve `X` over `k`, every degree component
`Picᵈ_{X/k}` of its relative Picard sheaf is represented by a scheme smooth over `k` of relative
dimension the genus of `X`. No rational point of `X` is assumed. -/
theorem smoothOfRelativeDimension_picardComponent_of_field (d : ℤ) :
    SmoothOfRelativeDimension (X.genus k) (picardComponent (X ↘ Spec (.of k)) d).hom := by
  -- `Picᵈ` is a `Pic⁰`-torsor, so it suffices to treat `Pic⁰`, by descent from the separable
  -- closure `K` of `k`, along the flat, surjective, quasi-compact morphism `φ`.
  suffices SmoothOfRelativeDimension (X.genus k) (picardComponent (X ↘ Spec (.of k)) 0).hom from
    smoothOfRelativeDimension_picardComponent _ d
  let K := SeparableClosure k
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y := pullback φ (X ↘ Spec (.of k))
  let : Y.Over (Spec (.of K)) := ⟨pullback.fst φ (X ↘ Spec (.of k))⟩
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.fst _ _))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst _ _))
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst _ _))
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of k))
  -- The curve keeps its genus over `K`.
  have hg : Y.genus K = X.genus k :=
    genus_eq_of_isPullback_of_smooth (IsPullback.of_hasPullback φ (X ↘ Spec (.of k))).flip
  -- Over the separably closed field `K`, `Pic⁰` is smooth of relative dimension the genus.
  have hK := smoothOfRelativeDimension_picardComponent_of_isSepClosed K Y 0
  rw [hg] at hK
  -- It is the base change of `Pic⁰_{X/k}` along `φ`.
  have hφ : SmoothOfRelativeDimension (X.genus k)
      ((Over.pullback φ).obj (picardComponent (X ↘ Spec (.of k)) 0)).hom := by
    rw [← Over.w (picardComponentBaseChangeIso (X ↘ Spec (.of k)) φ 0).inv]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _) _ _).2 hK
  have : Surjective φ := inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom _)))
  have : Flat φ := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom _)))
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨‹_›, ‹_›⟩, inferInstance⟩ hφ

/-- **The Picard components of a curve over a field have dimension the genus.** For a smooth proper
geometrically connected curve `X` over `k`, every degree component `Picᵈ_{X/k}` has dimension the
genus of `X`. No rational point of `X` is assumed. -/
theorem topologicalKrullDim_picardComponent_of_field (d : ℤ) :
    topologicalKrullDim (picardComponent (X ↘ Spec (.of k)) d).left = X.genus k := by
  have := smoothOfRelativeDimension_picardComponent_of_field k X d
  -- `Picᵈ_{X/k}` is surjective over `Spec k`, so it is nonempty.
  have : Nonempty (picardComponent (X ↘ Spec (.of k)) d).left :=
    (picardComponent (X ↘ Spec (.of k)) d).hom.surjective.nonempty
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := X.genus k)
    (picardComponent (X ↘ Spec (.of k)) d).hom

end Dimension

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- **`Pic⁰` of a curve over a field is geometrically integral.** The degree-zero Picard
component of a smooth proper geometrically connected curve `f : X ⟶ Spec k` is geometrically
integral over `k`. No rational point of the curve is assumed. -/
theorem geometricallyIntegral_picardComponent_zero_of_field :
    GeometricallyIntegral (picardComponent f 0).hom := by
  -- `Pic⁰` is smooth, being smooth of relative dimension the genus.
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (X ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  have := smoothOfRelativeDimension_picardComponent_of_field k X 0
  have : Smooth (picardComponent (X ↘ Spec (.of k)) 0).hom :=
    SmoothOfRelativeDimension.smooth (X.genus k) _
  have : Smooth (picardComponent f 0).hom := this
  have := geometricallyIrreducible_picZero_of_representableBy f
    (picardComponentZeroRepresentableBy f)
  infer_instance

/-- **The Picard components of a curve over a field are geometrically integral.** For a smooth
proper geometrically connected curve `f : X ⟶ Spec k`, every degree component `Picᵈ_{X/k}` is
geometrically integral over `k`. No rational point of the curve is assumed. -/
theorem geometricallyIntegral_picardComponent_of_field (d : ℤ) :
    GeometricallyIntegral (picardComponent f d).hom := by
  -- `Picᵈ_{X/k}` is a torsor under `Pic⁰_{X/k}`, which is geometrically integral, and geometric
  -- integrality descends along a covering that trivialises the torsor.
  have : MorphismProperty.DescendsAlong @GeometricallyIntegral.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    .of_le (Q := @Surjective) fun _ _ _ h ↦ h.1.1
  exact MorphismProperty.of_isTorsor @GeometricallyIntegral
    (geometricallyIntegral_picardComponent_zero_of_field f) (isTorsor_picardComponent f d)

/-- **The Jacobian of a curve over a field.** For a smooth proper geometrically connected curve
`f : X ⟶ Spec k`, possibly without a rational point, the Jacobian is the scheme
`picardComponent f 0` representing the degree-zero Picard sheaf `Pic⁰_{X/k}`, with the group law
given by tensor product of line-bundle classes, as an abelian variety over `k`. -/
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

/-- Every scheme representing the degree-zero Picard sheaf of a smooth proper geometrically
connected curve over a field is locally of finite type over that field. -/
theorem locallyOfFiniteType_picardRepresentative {P : Over (Spec (.of k))}
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    LocallyOfFiniteType P.hom := by
  rw [← Over.w (hPic.uniqueUpToIso (jacobianRepresentableBy f)).hom]
  infer_instance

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

/-- **The group law of the Jacobian is tensor product of line-bundle classes**: under
`jacobianRepresentableBy`, the product of two points of the Jacobian represents the sum of the
degree-zero classes they represent. -/
theorem jacobianRepresentableBy_homEquiv_mul {T : Over (Spec (.of k))}
    (φ ψ : T ⟶ (jacobian f).toOver) :
    (jacobianRepresentableBy f).homEquiv (φ * ψ) =
      (jacobianRepresentableBy f).homEquiv φ + (jacobianRepresentableBy f).homEquiv ψ :=
  picardComponentZeroRepresentableBy_homEquiv_mul f φ ψ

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
`picardComponentBaseChangeIso` at degree zero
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
`picardComponentBaseChangeIso` at degree zero, up to the transport
isomorphisms of `jacobian_toOver` and `AbelianVariety.baseChange_toOver`. -/
theorem isoToOver_jacobianBaseChangeIso :
    AbelianVariety.isoToOver (jacobianBaseChangeIso f K) =
      eqToIso (jacobian_toOver _) ≪≫
        picardComponentBaseChangeIso f (Spec.map (CommRingCat.ofHom (algebraMap k K))) 0 ≪≫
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

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "J" => jacobian f
local notation "JK" => jacobian (pullback.fst b f)
local notation "e" => jacobianBaseChangeIso f K
local notation "πJ" => (AbelianVariety.Hom.toSchemeHom (Iso.hom e) ≫ AbelianVariety.baseChangeπ J K)

/-- The canonical comparison from the Jacobian of the base-changed curve to the original
Jacobian is a pullback of the extension of the base field. -/
theorem isPullback_jacobianBaseChangeIso_comp_baseChangeπ :
    IsPullback πJ (JK).toOver.hom (J).toOver.hom b := by
  have h : IsPullback (AbelianVariety.Hom.toSchemeHom (e).hom)
      (JK).toOver.hom ((J).baseChange K).toOver.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w (AbelianVariety.Hom.toOverHom (e).hom)).trans
      (Category.comp_id _).symm⟩
  simpa only [Category.id_comp] using h.paste_horiz ((J).isPullback_baseChangeπ K)

/-- The comparison from the Jacobian of the base-changed curve to the original Jacobian
carries the origin to the origin over the extension of the base field. -/
theorem zeroSection_comp_jacobianBaseChangeIso_comp_baseChangeπ :
    (JK).zeroSection ≫ πJ = b ≫ (J).zeroSection := by
  exact (Over.one_hom_left_assoc (AbelianVariety.Hom.toOverHom (e).hom) _).trans
    ((J).zeroSection_comp_baseChangeπ K)

/-- **`jacobianBaseChangeIso` on Abel–Jacobi points.** The Abel–Jacobi image in `Jac (X_K)` of a
point `x` of the base-changed curve `X_K`, pointed at the base change of `x₀`, carried to the base
change of the Jacobian of `X` by `jacobianBaseChangeIso f K`, corresponds under
`AbelianVariety.baseChangePointMulEquiv` to the Abel–Jacobi image in `Jac X` of the same point
regarded over `k`. This is `homEquiv_symm_comp_abelJacobi_baseChange` for the Jacobian. -/
theorem baseChangePointMulEquiv_comp_abelJacobi_jacobianBaseChangeIso_hom
    {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _) {T : Over (Spec (.of K))}
    (x : T ⟶ Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)) :
    AbelianVariety.baseChangePointMulEquiv (jacobian f) K T
        (x ≫ abelJacobi (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) f)
            (baseChangeSection_fst f x₀ hx₀ (Over.mk _))
            (jacobianRepresentableBy (pullback.fst _ f)) ≫
          AbelianVariety.Hom.toOverHom (jacobianBaseChangeIso f K).hom) =
      baseChangePointToBase f _ x ≫ abelJacobi f hx₀ (jacobianRepresentableBy f) := by
  rw [AbelianVariety.baseChangePointMulEquiv_apply, Category.assoc, Category.assoc,
    ← AbelianVariety.isoToOver_hom, isoToOver_jacobianBaseChangeIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, eqToHom_map, Category.assoc,
    eqToHom_trans]
  -- The remaining `eqToHom`s are transports along `jacobian_toOver`, which holds by `rfl`, so the
  -- goal is the statement for `picardComponentBaseChangeIso`.
  exact homEquiv_symm_comp_abelJacobi_baseChange f hx₀ _ x

end BaseChange

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- **A curve of genus zero has zero Jacobian.** The Jacobian of a smooth proper geometrically
connected curve of genus zero over `k`, with or without a rational point, is the zero abelian
variety `Spec k`, since its degree-zero Picard component is `Spec k`
(`AlgebraicGeometry.Scheme.isIso_picardComponent_hom_of_genus_eq_zero`). -/
theorem isZero_jacobian_of_genus_eq_zero (hg : X.genus k = 0) :
    IsZero (jacobian (X ↘ Spec (.of k))) := by
  rw [AbelianVariety.isZero_iff_dim_eq_zero, ← AbelianVariety.isIso_toOver_hom_iff,
    jacobian_toOver]
  exact X.isIso_picardComponent_hom_of_genus_eq_zero (by rwa [genus_def] at hg) 0

/-- The Jacobian of a smooth proper geometrically connected curve is smooth of relative
dimension the genus of the curve. -/
theorem smoothOfRelativeDimension_jacobian :
    SmoothOfRelativeDimension (X.genus k) (jacobian (X ↘ Spec (.of k))).toOver.hom := by
  rw [jacobian_toOver]
  exact smoothOfRelativeDimension_picardComponent_of_field k X 0

/-- **The Jacobian of a curve has dimension the genus.** The Jacobian `Pic⁰_{X/k}` of a smooth
proper geometrically connected curve `X` over `k`, with or without a rational point, has
dimension the genus of `X`. -/
theorem dim_jacobian : (jacobian (X ↘ Spec (.of k))).dim = X.genus k := by
  rw [AbelianVariety.dim_def, jacobian_toScheme]
  exact topologicalKrullDim_picardComponent_of_field k X 0

end AlgebraicGeometry.Scheme
