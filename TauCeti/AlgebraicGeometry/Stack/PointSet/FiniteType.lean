/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Point
import TauCeti.AlgebraicGeometry.Scheme.LocallyClosed
import TauCeti.AlgebraicGeometry.Stack.DeligneMumford
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp
import TauCeti.RingTheory.Spectrum.Prime.GenericPoint

/-!
# Finite type points of an algebraic stack

A point of a stack `X` is a *finite type point* if it is represented by a morphism `Spec K ⟶ X`
locally of finite type, for some field `K` (Stacks, Definition 101.18.2 (06FY)). This is a
condition on the point and not on its representatives: the point of `Spec ℚ` is a finite type
point, although its representative over an algebraic closure of `ℚ` is not locally of finite type.
Finite type points replace closed points in arguments on schemes and algebraic stacks which are not
Jacobson. On a stack with a smooth atlas, in particular on an algebraic stack or a scheme, they are
dense in every locally closed subset, and they include the locally closed points.

For a scheme the finite type points are the points `u` for which `{u}` is locally closed, and for a
Jacobson scheme, such as a scheme locally of finite type over a field, they are the closed points.
For a stack with a smooth atlas `a : h_U ⟶ X` they are the images of the finite type points of `U`.
Hence they are also the images of the closed points of the affine schemes smooth over `X`.

A morphism `f : X ⟶ Y` locally of finite type sends finite type points to finite type points. The
converse needs no condition on `f` when `X` has a smooth atlas: every finite type point `q` of `Y`
in the image of `f` is the image of a finite type point of `X`. Indeed, let `h_U ⟶ X` be an atlas
and let `y : Spec K ⟶ Y` be locally of finite type and represent `q`. The base change of `y` along
`h_U ⟶ Y` is a morphism `U ×_Y Spec K ⟶ U` locally of finite type from a nonempty algebraic space.

For a morphism `f : X ⟶ Y` which need not be representable by algebraic spaces, being locally of
finite type is expressed by a hypothesis on its composite with a smooth atlas of `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.IsFiniteTypePoint`: finite type points.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.finiteTypePoints`: the set of finite type points.

## Main results

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.isFiniteTypePoint_schemeEquivPointSet_iff`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.isFiniteTypePoint_schemeEquivPointSet_iff_isClosed`:
  the finite type points of a scheme and of a Jacobson scheme.
* `isFiniteTypePoint_schemeEquivPointSet_iff_isClosed_of_locallyOfFiniteType`, in the same
  namespace: the finite type points of a scheme locally of finite type over a Jacobson scheme, for
  instance over a field, are its closed points.
* `isFiniteTypePoint_schemeEquivPointSet_genericPoint_iff_isOpen`, in the same namespace: the
  generic point of an irreducible scheme is a finite type point exactly when it is open.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isFiniteTypePoint_iff`: the finite type points of `X` are
  the images of those of any smooth atlas.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isFiniteTypePoint_iff_exists_isClosed`,
  `TauCeti.AlgebraicGeometry.SmoothAtlas.finiteTypePoints_eq_iUnion`: they are the images of the
  closed points of the affine schemes smooth over `X`.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.IsFiniteTypePoint.map`,
  `TauCeti.AlgebraicGeometry.SmoothAtlas.image_finiteTypePoints`: images under morphisms locally of
  finite type.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_isFiniteTypePoint_pointSetMap_eq`: finite type
  points in the image of a morphism lift to finite type points.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_isFiniteTypePoint_mem`,
  `TauCeti.AlgebraicGeometry.SmoothAtlas.closure_inter_finiteTypePoints`: on a stack with a
  smooth atlas, finite type points are dense in every locally closed subset.

## References

* [Stacks Project, Section 101.18](https://stacks.math.columbia.edu/tag/06FW)
-/

public section

open CategoryTheory Bicategory Opposite Topology
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids

universe u

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- A point of `X` is a *finite type point* if it is represented by a morphism `Spec K ⟶ X` from
the spectrum of a field which is representable by algebraic spaces and locally of finite type
(Stacks, Definition 101.18.2 (06FY)). -/
@[stacks 06FY]
def IsFiniteTypePoint (p : X.pointSet) : Prop :=
  ∃ (K : Type u) (_ : Field K) (a : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X)
    (s : Spec (.of K)), RepresentableProperty Spaces.LocallyOfFiniteTypeSpace a ∧
      pointSetOfHom a s = p

theorem isFiniteTypePoint_def {p : X.pointSet} :
    IsFiniteTypePoint p ↔ ∃ (K : Type u) (_ : Field K)
      (a : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X) (s : Spec (.of K)),
        RepresentableProperty Spaces.LocallyOfFiniteTypeSpace a ∧ pointSetOfHom a s = p :=
  Iff.rfl

/-- The point represented by an object `x` of `X` over the spectrum of a field is a finite type
point if the corresponding morphism to `X` is locally of finite type. -/
theorem FieldValuedObject.isFiniteTypePoint_toPoint (x : X.FieldValuedObject)
    (hx : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace
      ((Pseudofunctor.yonedaPullback.{u + 1} X (Spec (.of x.K))).obj x.obj)) :
    IsFiniteTypePoint x.toPoint := by
  obtain ⟨s⟩ : Nonempty (Spec (.of x.K)) := inferInstance
  exact ⟨x.K, inferInstance, _, s, hx, pointSetOfHom_yonedaPullback_obj x.obj s⟩

/-- The set of finite type points of `X`. -/
def finiteTypePoints (X : SchPseudofunctor.{u}) : Set X.pointSet :=
  {p | IsFiniteTypePoint p}

@[simp]
theorem mem_finiteTypePoints_iff {p : X.pointSet} : p ∈ finiteTypePoints X ↔ IsFiniteTypePoint p :=
  Iff.rfl

/-! ### Schemes over a stack -/

/-- A morphism `h_U ⟶ X` locally of finite type sends the locally closed points of `U` to finite
type points. -/
theorem isFiniteTypePoint_pointSetOfHom {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace a) {x : U}
    (hx : IsLocallyClosed {x}) : IsFiniteTypePoint (pointSetOfHom a x) := by
  have := Scheme.locallyOfFiniteType_fromSpecResidueField_iff.2 hx
  obtain ⟨s⟩ : Nonempty (Spec (.of (U.residueField x))) := inferInstance
  let g : Spec (.of (U.residueField x)) ⟶ U := U.fromSpecResidueField x
  have hg : LocallyOfFiniteType g := this
  refine ⟨U.residueField x, inferInstance, _, s,
    ((representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff g).2 hg).comp ha,
    (pointSetOfHom_ofSheafMap_yoneda_map_comp g a s).trans (congrArg _ ?_)⟩
  exact U.fromSpecResidueField_apply x s

/-- **The finite type points of a scheme** are its locally closed points. -/
@[simp]
theorem isFiniteTypePoint_schemeEquivPointSet_iff {x : U} :
    IsFiniteTypePoint (schemeEquivPointSet U x) ↔ IsLocallyClosed {x} := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨K, _, a, s, ha, hs⟩
    obtain ⟨g, rfl⟩ := exists_ofSheafMap_yoneda_map_eq a
    have := (representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff g).1 ha
    rw [← (schemeEquivPointSet U).injective ((pointSetOfHom_ofSheafMap_yoneda_map g s).symm.trans
      hs)]
    exact LocallyOfFiniteType.isLocallyClosed_singleton_apply g s
  · have h := isFiniteTypePoint_pointSetOfHom
      ((representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff (𝟙 U)).2
        inferInstance) hx
    have hid : _ = schemeEquivPointSet U x := (pointSetOfHom_ofSheafMap_yoneda_map (𝟙 U) x).trans
      (congrArg (schemeEquivPointSet U) (by simp))
    exact hid ▸ h

/-- **The finite type points of a Jacobson scheme**, for instance of a scheme locally of finite type
over a field, are its closed points. -/
theorem isFiniteTypePoint_schemeEquivPointSet_iff_isClosed [JacobsonSpace U] {x : U} :
    IsFiniteTypePoint (schemeEquivPointSet U x) ↔ IsClosed {x} :=
  isFiniteTypePoint_schemeEquivPointSet_iff.trans
    ⟨isClosed_singleton_of_isLocallyClosed_singleton, (·.isLocallyClosed)⟩

/-- The finite type points of a scheme locally of finite type over a Jacobson scheme, for instance
over a field or over `ℤ`, are its closed points. -/
theorem isFiniteTypePoint_schemeEquivPointSet_iff_isClosed_of_locallyOfFiniteType {S : Scheme.{u}}
    [JacobsonSpace S] (f : U ⟶ S) [LocallyOfFiniteType f] {x : U} :
    IsFiniteTypePoint (schemeEquivPointSet U x) ↔ IsClosed {x} :=
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace f
  isFiniteTypePoint_schemeEquivPointSet_iff_isClosed

/-- The generic point of an irreducible scheme is a finite type point exactly when it is open. -/
theorem isFiniteTypePoint_schemeEquivPointSet_genericPoint_iff_isOpen [IrreducibleSpace U] :
    IsFiniteTypePoint (schemeEquivPointSet U (genericPoint U)) ↔ IsOpen {genericPoint U} := by
  rw [isFiniteTypePoint_schemeEquivPointSet_iff]
  refine ⟨fun h ↦ ?_, (·.isLocallyClosed)⟩
  -- A locally closed subset is open in its closure, which here is all of `U`.
  rw [← coborder_inter_closure (s := {genericPoint U}), genericPoint_closure, Set.inter_univ]
  exact h.isOpen_coborder

/-- The generic point of the spectrum of a domain with finitely many prime ideals is a finite type
point. This applies to local domains of dimension at most one, for instance to discrete valuation
rings, by `PrimeSpectrum.finite_of_krullDimLE_one`. -/
theorem isFiniteTypePoint_schemeEquivPointSet_genericPoint_of_finite_primeSpectrum (R : Type u)
    [CommRing R] [IsDomain R] [Finite (PrimeSpectrum R)] :
    IsFiniteTypePoint (schemeEquivPointSet _ (genericPoint (Spec (.of R)))) := by
  rw [isFiniteTypePoint_schemeEquivPointSet_genericPoint_iff_isOpen, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.isOpen_singleton_bot_of_finite_primeSpectrum R

/-- The generic point of the spectrum of a domain which is not a field is not closed. -/
theorem not_isClosed_singleton_schemeEquivPointSet_genericPoint {R : Type u} [CommRing R]
    [IsDomain R] (hR : ¬ IsField R) :
    ¬ IsClosed {schemeEquivPointSet _ (genericPoint (Spec (.of R)))} := by
  rw [← coe_schemeHomeomorphPointSet, ← Set.image_singleton, Homeomorph.isClosed_image,
    genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.not_isClosed_singleton_bot hR

/-- The generic point of the spectrum of a Jacobson domain which is not a field is not a finite type
point. -/
theorem not_isFiniteTypePoint_schemeEquivPointSet_genericPoint_of_isJacobsonRing {R : Type u}
    [CommRing R] [IsDomain R] [IsJacobsonRing R] (hR : ¬ IsField R) :
    ¬ IsFiniteTypePoint (schemeEquivPointSet _ (genericPoint (Spec (.of R)))) := by
  rw [isFiniteTypePoint_schemeEquivPointSet_iff_isClosed, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.not_isClosed_singleton_bot hR

/-! ### Images of finite type points -/

/-- **Functoriality.** A morphism representable by algebraic spaces and locally of finite type sends
finite type points to finite type points (Stacks, Lemma 101.18.4 (06G0)). For a morphism which need
not be representable, see `SmoothAtlas.isFiniteTypePoint_pointSetMap`. -/
@[stacks 06G0]
theorem IsFiniteTypePoint.map {p : X.pointSet} (hp : IsFiniteTypePoint p) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) :
    IsFiniteTypePoint (pointSetMap f p) := by
  obtain ⟨K, _, a, s, ha, rfl⟩ := hp
  exact ⟨K, _, a ≫ f, s, ha.comp hf, (pointSetMap_pointSetOfHom a f s).symm⟩

/-- **Lifting finite type points.** Let `b : h_U ⟶ Y` be any morphism from a scheme. Every finite
type point of `Y` in the image of `U` is the image of a locally closed point of `U`. -/
theorem IsFiniteTypePoint.exists_pointSetOfHom_eq {q : Y.pointSet} (hq : IsFiniteTypePoint q)
    (b : (ofScheme U).toSchPseudofunctor ⟶ Y) (h : q ∈ Set.range (pointSetOfHom b)) :
    ∃ x : U, IsLocallyClosed {x} ∧ pointSetOfHom b x = q := by
  obtain ⟨K, _, y, s, hy, rfl⟩ := hq
  obtain ⟨x₀, hx₀⟩ := h
  -- `U ×_Y Spec K` is a nonempty algebraic space locally of finite type over `U`. Let `W` be an
  -- atlas of it.
  obtain ⟨W, w, hw⟩ :=
    ((isRepresentableBySpaces_iff y).1 hy.isRepresentableBySpaces b).exists_etaleAtlas
  have hw := hw.smoothAtlas
  obtain ⟨r, -, -⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq b y
    ((pointSetMap_schemeEquivPointSet b x₀).trans
      (hx₀.trans (pointSetMap_schemeEquivPointSet y s).symm))
  obtain ⟨z₀, -⟩ := hw.pointSetOfHom_surjective r
  obtain ⟨z, -, hz⟩ := (isClosed_univ (X := W)).isLocallyClosed
    |>.exists_isLocallyClosed_singleton_mem ⟨z₀, trivial⟩
  have hfst := isFiniteTypePoint_pointSetOfHom
    (hw.locallyOfFiniteTypeSpace.comp (hy.baseChange b)) hz
  rw [← pointSetMap_pointSetOfHom] at hfst
  obtain ⟨x, hx⟩ := (schemeEquivPointSet U).surjective
    (pointSetMap (twoFiberProduct.fst.{u + 1, u} b y) (pointSetOfHom w z))
  refine ⟨x, isFiniteTypePoint_schemeEquivPointSet_iff.1 (hx ▸ hfst), ?_⟩
  -- All points of `U ×_Y Spec K` have the same image in `Y`, as `Spec K` has one point.
  obtain ⟨t, ht⟩ := (schemeEquivPointSet (Spec (.of K))).surjective
    (pointSetMap (twoFiberProduct.snd.{u + 1, u} b y) (pointSetOfHom w z))
  rw [← pointSetMap_schemeEquivPointSet, hx, pointSetMap_fst_eq_pointSetMap_snd, ← ht,
    pointSetMap_schemeEquivPointSet, Subsingleton.elim t s]

/-- A morphism whose components are equivalences sends finite type points to finite type points. -/
theorem IsFiniteTypePoint.map_of_isEquivalence {p : X.pointSet} (hp : IsFiniteTypePoint p)
    (f : X ⟶ Y) [∀ S, (f.app S).toFunctor.IsEquivalence] :
    IsFiniteTypePoint (pointSetMap f p) := by
  obtain ⟨K, _, a, s, ha, rfl⟩ := hp
  exact ⟨K, _, a ≫ f, s, ha.comp_of_isEquivalence f, (pointSetMap_pointSetOfHom a f s).symm⟩

/-- A morphism whose components are equivalences identifies the finite type points. -/
@[simp]
theorem isFiniteTypePoint_pointSetMap_iff (f : X ⟶ Y) [∀ S, (f.app S).toFunctor.IsEquivalence]
    {p : X.pointSet} : IsFiniteTypePoint (pointSetMap f p) ↔ IsFiniteTypePoint p := by
  refine ⟨fun h ↦ ?_, (·.map_of_isEquivalence f)⟩
  have := f.equivalenceOfIsEquivalence.isEquivalence_inv_app
  have hp := (pointSetHomeomorphOfIsEquivalence f).symm_apply_apply p
  rw [coe_pointSetHomeomorphOfIsEquivalence_symm, coe_pointSetHomeomorphOfIsEquivalence] at hp
  exact hp ▸ h.map_of_isEquivalence f.equivalenceOfIsEquivalence.inv

end TauCeti.AlgebraicGeometry.SchPseudofunctor

/-! ### Stacks with a smooth atlas -/

namespace TauCeti.AlgebraicGeometry.SmoothAtlas

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}
  {a : (ofScheme U).toSchPseudofunctor ⟶ X}

/-- **Independence of the atlas.** For any smooth atlas `h_U ⟶ X`, the finite type points of `X`
are the images of the finite type points of `U`, which are its locally closed points. -/
theorem isFiniteTypePoint_iff (ha : SmoothAtlas a) {p : X.pointSet} :
    IsFiniteTypePoint p ↔ ∃ x : U, IsLocallyClosed {x} ∧ pointSetOfHom a x = p := by
  refine ⟨fun hp ↦ hp.exists_pointSetOfHom_eq a (ha.pointSetOfHom_surjective p), ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact isFiniteTypePoint_pointSetOfHom ha.locallyOfFiniteTypeSpace hx

/-- **Finite type points and closed points of smooth schemes over `X`.** If `X` has a smooth atlas,
for instance if it is an algebraic stack, a point of `X` is a finite type point exactly when it is
the image of a closed point of an affine scheme `V` under a smooth morphism `h_V ⟶ X` (Stacks, Lemma
101.18.1 (06FX)). -/
@[stacks 06FX]
theorem isFiniteTypePoint_iff_exists_isClosed (ha : SmoothAtlas a) {p : X.pointSet} :
    IsFiniteTypePoint p ↔ ∃ (V : Scheme.{u}) (_ : IsAffine V)
      (b : (ofScheme V).toSchPseudofunctor ⟶ X) (x : V),
        RepresentableProperty Spaces.SmoothSpace b ∧ IsClosed {x} ∧ pointSetOfHom b x = p := by
  constructor
  · rw [ha.isFiniteTypePoint_iff]
    rintro ⟨x, hx, rfl⟩
    obtain ⟨V, hV, y, rfl, hy⟩ := hx.exists_isAffineOpen_isClosed_singleton
    exact ⟨V, hV, _, y, RepresentableProperty.comp
      ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj _) (.yoneda_obj U)
        (Scheme.fppfTopology.yoneda.map V.ι)).2
          (Spaces.SmoothSpace.yoneda_map_iff.2 inferInstance))
      ha.smoothSpace, hy, pointSetOfHom_ofSheafMap_yoneda_map_comp V.ι a y⟩
  · rintro ⟨V, -, b, x, hb, hx, rfl⟩
    exact isFiniteTypePoint_pointSetOfHom
      hb.locallyOfFiniteTypeSpace_of_smoothSpace hx.isLocallyClosed

/-- If `X` has a smooth atlas, its finite type points are the union of the images of the closed
points of all affine schemes smooth over `X` (Stacks, Lemma 101.18.3 (06FZ)). -/
@[stacks 06FZ]
theorem finiteTypePoints_eq_iUnion (ha : SmoothAtlas a) :
    finiteTypePoints X = ⋃ (V : Scheme.{u}) (_ : IsAffine V)
      (b : (ofScheme V).toSchPseudofunctor ⟶ X) (_ : RepresentableProperty Spaces.SmoothSpace b),
        pointSetOfHom b '' closedPoints V := by
  ext p
  simp only [mem_finiteTypePoints_iff, ha.isFiniteTypePoint_iff_exists_isClosed, Set.mem_iUnion,
    Set.mem_image, mem_closedPoints_iff, exists_and_left, exists_prop]

/-! ### Density -/

/-- Every nonempty locally closed subset of the points of a stack with a smooth atlas, for instance
of an algebraic stack, contains a finite type point (Stacks, Lemma 101.18.6 (06G2)). -/
@[stacks 06G2]
theorem exists_isFiniteTypePoint_mem (ha : SmoothAtlas a) {T : Set X.pointSet}
    (hT : IsLocallyClosed T) (hne : T.Nonempty) : ∃ p ∈ T, IsFiniteTypePoint p := by
  obtain ⟨x, hxT, hx⟩ := (hT.preimage (continuous_pointSetOfHom a))
    |>.exists_isLocallyClosed_singleton_mem (hne.preimage ha.pointSetOfHom_surjective)
  exact ⟨_, hxT, ha.isFiniteTypePoint_iff.2 ⟨x, hx, rfl⟩⟩

/-- **Density.** The finite type points in a locally closed subset `T` of the points of a stack with
a smooth atlas are dense in `T`. For a closed subset `T`, the right-hand side is `T`. -/
theorem closure_inter_finiteTypePoints (ha : SmoothAtlas a) {T : Set X.pointSet}
    (hT : IsLocallyClosed T) : closure (T ∩ finiteTypePoints X) = closure T := by
  refine (closure_mono Set.inter_subset_left).antisymm (closure_minimal (fun p hp ↦ ?_)
    isClosed_closure)
  by_contra h
  obtain ⟨q, ⟨hqT, hq⟩, hqf⟩ := ha.exists_isFiniteTypePoint_mem
    (hT.inter (isClosed_closure (s := T ∩ finiteTypePoints X)).isOpen_compl.isLocallyClosed)
    ⟨p, hp, h⟩
  exact hq (subset_closure ⟨hqT, hqf⟩)

/-- The finite type points of a stack with a smooth atlas are dense. -/
theorem dense_finiteTypePoints (ha : SmoothAtlas a) : Dense (finiteTypePoints X) := by
  rw [dense_iff_closure_eq]
  simpa using ha.closure_inter_finiteTypePoints isClosed_univ.isLocallyClosed

/-- A locally closed point, in particular a closed point, of a stack with a smooth atlas is a finite
type point. -/
theorem isFiniteTypePoint_of_isLocallyClosed (ha : SmoothAtlas a) {p : X.pointSet}
    (hp : IsLocallyClosed {p}) : IsFiniteTypePoint p := by
  obtain ⟨_, rfl, h⟩ := ha.exists_isFiniteTypePoint_mem hp ⟨p, rfl⟩
  exact h

/-! ### Images of finite type points -/

/-- **Functoriality.** If the composite of `f : X ⟶ Y` with a smooth atlas of `X` is locally of
finite type, then `f` sends finite type points to finite type points (Stacks, Lemma 101.18.4
(06G0)). The morphism `f` need not be representable by algebraic spaces; if it is, see
`IsFiniteTypePoint.map`. -/
@[stacks 06G0]
theorem isFiniteTypePoint_pointSetMap (ha : SmoothAtlas a) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace (a ≫ f)) {p : X.pointSet}
    (hp : IsFiniteTypePoint p) : IsFiniteTypePoint (pointSetMap f p) := by
  obtain ⟨x, hx, rfl⟩ := ha.isFiniteTypePoint_iff.1 hp
  rw [pointSetMap_pointSetOfHom]
  exact isFiniteTypePoint_pointSetOfHom hf hx

/-- **Lifting finite type points.** Let `f : X ⟶ Y` be any morphism from a stack with a smooth
atlas. Every finite type point of `Y` in the image of `f` is the image of a finite type point
of `X`. -/
theorem exists_isFiniteTypePoint_pointSetMap_eq (ha : SmoothAtlas a) (f : X ⟶ Y) {q : Y.pointSet}
    (hq : IsFiniteTypePoint q) (h : q ∈ Set.range (pointSetMap f)) :
    ∃ p, IsFiniteTypePoint p ∧ pointSetMap f p = q := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨x, rfl⟩ := ha.pointSetOfHom_surjective p
  obtain ⟨z, hz, hzq⟩ := hq.exists_pointSetOfHom_eq (a ≫ f)
    ⟨x, (pointSetMap_pointSetOfHom a f x).symm⟩
  exact ⟨pointSetOfHom a z, isFiniteTypePoint_pointSetOfHom ha.locallyOfFiniteTypeSpace hz,
    (pointSetMap_pointSetOfHom a f z).trans hzq⟩

/-- **The image of the finite type points** under a morphism `f : X ⟶ Y` whose composite with a
smooth atlas of `X` is locally of finite type: it consists of the finite type points in the image of
`f`. -/
theorem image_finiteTypePoints (ha : SmoothAtlas a) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace (a ≫ f)) :
    pointSetMap f '' finiteTypePoints X = finiteTypePoints Y ∩ Set.range (pointSetMap f) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ha.isFiniteTypePoint_pointSetMap hf hp, p, rfl⟩
  · rintro ⟨hq, h⟩
    exact ha.exists_isFiniteTypePoint_pointSetMap_eq f hq h

/-- If `f : X ⟶ Y` is surjective on points and its composite with a smooth atlas of `X` is locally
of finite type, then `f` maps the finite type points onto the finite type points (Stacks, Lemma
101.18.5 (06G1)). -/
@[stacks 06G1]
theorem image_finiteTypePoints_of_surjective (ha : SmoothAtlas a) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace (a ≫ f))
    (h : Function.Surjective (pointSetMap f)) :
    pointSetMap f '' finiteTypePoints X = finiteTypePoints Y := by
  rw [ha.image_finiteTypePoints hf, h.range_eq, Set.inter_univ]

end TauCeti.AlgebraicGeometry.SmoothAtlas
