/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# The points of a representable moduli problem

Let `R` be a ring and `𝒫` a moduli problem on elliptic curves over `Spec R`, represented by an
elliptic curve `Y`, with base the moduli scheme `S`. An elliptic Weierstrass equation `W` over `R`
with a level structure `α ∈ 𝒫(W)` is classified by an arrow from `W` to `Y`, whose morphism of bases
is an `R`-point of `S`, the *classifying point* of `(W, α)`.

Isomorphic pairs have the same classifying point, and conversely: the classifying points of
`(W, α)` and `(W', α')` agree exactly when a change of variables carries `W` to `W'` and `α` to
`α'`. When `R` is a local ring, for instance a field, every elliptic curve over `R` has a
Weierstrass equation, so every `R`-point of `S` is a classifying point. Thus `S(R)` is the set of
isomorphism classes of pairs `(W, α)`.

A morphism of moduli problems `φ : 𝒫 ⟶ 𝒬` induces a morphism of representing objects, which sends
the classifying point of `(W, α)` to that of `(W, φ(α))`.

Weierstrass equations also detect two properties of a moduli problem. If `𝒫` is rigid, a change of
variables which carries `W` to itself and fixes a level structure on `W` is trivial. If `𝒫` is
representable and surjective over `Ell/B`, for an arbitrary base `B`, its moduli scheme is
surjective over `B`, as there are elliptic curves over every field.

## Main definitions

* `CategoryTheory.Functor.RepresentableBy.classifyingPoint`: the `R`-point of the moduli scheme
  given by a Weierstrass equation over `R` with a level structure.

## Main results

* `CategoryTheory.Functor.RepresentableBy.classifyingPoint_eq_iff`: two pairs have the same
  classifying point exactly when they are isomorphic by a change of variables.
* `CategoryTheory.Functor.RepresentableBy.exists_classifyingPoint_eq`: over a local ring every point
  of the moduli scheme is a classifying point.
* `CategoryTheory.Functor.RepresentableBy.map_classifyingPoint`: classifying points are natural in
  the moduli problem.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.eq_one_of_map_eq`: for a rigid problem, a change
  of variables fixing a Weierstrass equation and a level structure on it is trivial.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.surjective_structureMap`: the moduli scheme of
  a problem which is surjective over `Ell/B` is surjective over `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §4.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.SchemePointTopology WeierstrassCurve

universe u

namespace CategoryTheory.Functor.RepresentableBy

variable {R : Type u} [CommRing R] {P Q : ModuliProblem (Spec (.of R))}
  {Y Z : EllObj (Spec (.of R))}
  (h : P.RepresentableBy Y) (h' : Q.RepresentableBy Z)

/-- **The classifying point** of an elliptic Weierstrass equation `W` over `R` with a level
structure `α`: the `R`-point of the moduli scheme underlying the arrow from `W` to the representing
object that classifies `α`. -/
noncomputable def classifyingPoint (W : WeierstrassCurve R) [W.IsElliptic]
    (α : P.obj (op W.toEllObj)) : Points (R := R) Y.structureMap :=
  ⟨(h.homEquiv.symm α).base, by
    rw [EllObj.Hom.base_structureMap, toEllObj_structureMap, Spec.algebraMap_self]⟩

variable (W : WeierstrassCurve R) [W.IsElliptic]

/-- The classifying point is the morphism of bases of the classifying arrow. -/
@[simp]
theorem classifyingPoint_val (α : P.obj (op W.toEllObj)) :
    (h.classifyingPoint W α).val = (h.homEquiv.symm α).base :=
  (rfl)

/-- **Isomorphic pairs have the same classifying point**: a change of variables, with the
transported level structure, does not change the classifying point. -/
@[simp]
theorem classifyingPoint_smul (C : VariableChange R) (α : P.obj (op W.toEllObj)) :
    h.classifyingPoint (C • W) (P.map (W.toEllObjVariableChangeIso C).hom.op α) =
      h.classifyingPoint W α := by
  apply Subtype.ext
  rw [classifyingPoint_val, classifyingPoint_val, ← h.comp_homEquiv_symm, EllObj.comp_base,
    EllObj.Hom.toEllObj_hom_base, Category.id_comp]

/-- **Pairs with the same classifying point are isomorphic.** The classifying points of `(W, α)`
and `(W', α')` agree exactly when some change of variables carries `W` to `W'` and `α` to `α'`. -/
theorem classifyingPoint_eq_iff {W' : WeierstrassCurve R} [W'.IsElliptic]
    {α : P.obj (op W.toEllObj)} {α' : P.obj (op W'.toEllObj)} :
    h.classifyingPoint W α = h.classifyingPoint W' α' ↔
      ∃ (C : VariableChange R) (hC : W' = C • W),
        α' = P.map (eqToHom (toEllObj_congr hC) ≫ (W.toEllObjVariableChangeIso C).hom).op α := by
  constructor
  · intro hα
    -- the classifying arrow of `α'` factors through that of `α` over the identity
    let k : W'.toEllObj ⟶ W.toEllObj := EllObj.Hom.lift (h.homEquiv.symm α) (h.homEquiv.symm α')
      (𝟙 _) (by simpa only [classifyingPoint_val, Category.id_comp] using congrArg Subtype.val hα)
    obtain ⟨C, ⟨hC, hk⟩, -⟩ := k.existsUnique_variableChange_of_toEllObj_hom
    refine ⟨C, hC.symm, h.homEquiv.symm.injective ?_⟩
    rw [← h.comp_homEquiv_symm, ← hk, EllObj.Hom.lift_comp]
  · rintro ⟨C, hC, hα'⟩
    subst hC
    rw [hα']
    simp

/-- Over a local ring, every `R`-point of the moduli scheme is a classifying point: it is the
classifying point of a pair `(W, α)` with `W` a Weierstrass equation over `R`. -/
theorem exists_classifyingPoint_eq [IsLocalRing R] (x : Points (R := R) Y.structureMap) :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (α : P.obj (op W.toEllObj)),
      h.classifyingPoint W α = x := by
  -- the fibre of `Y` at `x` has a Weierstrass equation `W`, which maps to `Y` over `x`
  obtain ⟨W, hW, e, he, h0⟩ := (Y.curve.baseChange x.val).exists_iso_toEllipticCurveGeom
  have he' : IsPullback e.hom W.toEllipticCurveGeom.structureMap
      (Y.curve.baseChange x.val).structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  let j : W.toEllObj ⟶ Y.baseChangeFunctor.obj (Over.mk x.val) :=
    { base := 𝟙 _
      base_structureMap := (Category.id_comp _).trans (x.property.trans (by simp))
      total := e.hom
      isPullback := he'
      zero_total := h0.trans (Category.id_comp _).symm }
  let k : W.toEllObj ⟶ Y := j ≫ Y.baseChangeFunctorHom (Over.mk x.val)
  have hk : k.base = x.val := by
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
    -- the base of the fibre is `Spec R` only by the definition of `baseChangeFunctor`
    exact Category.id_comp _
  exact ⟨W, hW, h.homEquiv k, Subtype.ext (by
    rw [classifyingPoint_val, Equiv.symm_apply_apply, hk])⟩

/-- **Classifying points are natural in the moduli problem.** For a morphism `φ : P ⟶ Q` of
representable moduli problems, the induced morphism of representing objects sends the classifying
point of `(W, α)` to that of `(W, φ(α))`. -/
@[simp]
theorem map_classifyingPoint (φ : P ⟶ Q) (α : P.obj (op W.toEllObj)) :
    SchemePointTopology.map (h.homOfNatTrans h' φ).base (EllObj.Hom.base_structureMap _)
        (h.classifyingPoint W α) = h'.classifyingPoint W (φ.app _ α) := by
  apply Subtype.ext
  rw [map_val, classifyingPoint_val, classifyingPoint_val, ← EllObj.comp_base]
  exact congrArg EllObj.Hom.base (h'.homEquiv.injective (by simp))

end CategoryTheory.Functor.RepresentableBy

namespace TauCeti.AlgebraicGeometry.ModuliProblem

/-- **Rigidity on Weierstrass equations.** Let `𝒫` be a rigid moduli problem over `Ell/Spec R`. If a
change of variables `C` carries the Weierstrass equation `W` to itself and fixes a `𝒫`-structure on
`W`, then `C` is trivial. -/
theorem IsRigid.eq_one_of_map_eq {R : Type u} [CommRing R] {P : ModuliProblem (Spec (.of R))}
    (hP : P.IsRigid) {W : WeierstrassCurve R} [W.IsElliptic] {C : VariableChange R}
    (h : C • W = W) (α : P.obj (op W.toEllObj))
    (hα : P.map (eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom).op α = α) :
    C = 1 :=
  (W.eqToHom_comp_toEllObjVariableChangeIso_hom_eq_id_iff h).mp
    ((isRigid_iff P).mp hP _ (EllObj.Hom.toEllObj_hom_base _) α hα)

/-- **The moduli scheme of a surjective problem is surjective over the base.** Let `𝒫` be a
relatively representable moduli problem which is surjective over `Ell/B`. If `𝒫` is represented by
an elliptic curve over `S`, then `S ⟶ B` is surjective. -/
theorem RelRepData.surjective_structureMap {B : Scheme.{u}} {P : ModuliProblem B}
    (D : P.RelRepData) (hD : D.HasProperty @Surjective) {U : EllObj B} (R : P.RepresentableBy U) :
    Surjective U.structureMap := by
  classical
  refine ⟨fun b ↦ ?_⟩
  -- a curve over the residue field at `b` has a `𝒫`-structure over some scheme `T` over the field
  let X : EllObj B := ⟨_, B.fromSpecResidueField b,
    (WeierstrassCurve.ofJ (0 : B.residueField b)).toEllipticCurveGeom⟩
  obtain ⟨s⟩ : Nonempty (Spec (B.residueField b)) := inferInstance
  obtain ⟨T, ⟨t, -⟩, ⟨α⟩⟩ := D.hasProperty_surjective_iff.mp hD X s
  have h := (R.homEquiv.symm α).base_structureMap
  rw [EllObj.baseChangeFunctor_obj_structureMap] at h
  have ht : (T.hom ≫ X.structureMap) t = b := by
    rw [Scheme.Hom.comp_apply]
    exact B.fromSpecResidueField_apply b (T.hom t)
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition, so `t` is one of its points
  let t' : (X.baseChangeFunctor.obj T).base := t
  refine ⟨(R.homEquiv.symm α).base t', ?_⟩
  rw [← Scheme.Hom.comp_apply, h]
  exact ht

end TauCeti.AlgebraicGeometry.ModuliProblem
