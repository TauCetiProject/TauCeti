/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cone.Quotient
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group.BaseChange
public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Base change of the quotient stack of a cone by a vector bundle

Let the linear scheme `E = 𝕍(F)` act on a cone `C = Spec_X (⨁ₙ Aₙ)` over a scheme `X`, and let
`g : Y ⟶ X` be a morphism of schemes. The base changes of `E` and `C` along `g` are the linear
scheme `𝕍(g^* F)` and the cone `Spec_Y (⨁ₙ g^* Aₙ)`. There is a unique action of the first on the
second for which the projections to `E` and `C` are equivariant, the pulled-back action
(`TauCeti.AlgebraicGeometry.coneQuotient.pullbackAction`). If `E` acts on `C` by a morphism of
cones, then so does the pulled-back action.

This file proves that the quotient stack `[g^* C / g^* E]` of the pulled-back action is the base
change of `[C/E]` along `g`: its fibre over `T ⟶ Y` is equivalent to the fibre of `[C/E]` over
`T ⟶ Y ⟶ X`. The equivalence is compatible with the projections from the cones and with the
vertices, by invertible modifications, and with the actions of the affine lines over `Y` and `X`. No
finiteness or flatness hypothesis is needed.

The compatibility with the affine lines is given by an isomorphism for each point of the cone
separately, as for the action on `[C/E]` itself (`coneQuotient.lineActionπIso`): its naturality in
the point is not proved here.

The morphism from `[g^* C / g^* E]` to the base change of `[C/E]` is
`CategoryTheory.Over.addActionQuotient.baseChange`, and its compatibility with the projections from
the cones is `CategoryTheory.Over.addActionQuotient.πCompBaseChangeIso`, with the form
`CategoryTheory.Over.addActionQuotient.baseChangePointIso` on fibres.

The statements are for any action of `𝕍(g^* F)` on `Spec_Y (⨁ₙ g^* Aₙ)` which is compatible with the
given one (`TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`); by uniqueness this is the
pulled-back action.

## Main declarations

* `TauCeti.AlgebraicGeometry.coneQuotient.pullbackAction F A g`: the pulled-back action, with
  `isCompatibleAlong_pullbackAction` and `smulVAddDistribClass_of_isCompatibleAlong`.
* `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeEquivalence`: the equivalence between
  `[g^* C / g^* E]` and the base change of `[C/E]`.
* `TauCeti.AlgebraicGeometry.coneQuotient.vertexCompBaseChangeIso`: its compatibility with the
  vertices, with the form `baseChangeVertexIso` on fibres
  (`vertexCompBaseChangeIso_hom_as_app_toNatTrans_app`).
* `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeSmulIso`: its compatibility with the actions of
  the affine lines, on points of the cone.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme AffineSpace)
open Over.addActionQuotient (point baseChange baseChangePointIso πCompBaseChangeIso)
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj

open scoped MonObj AddMonObj CommRingObj _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

local notation "𝕍(" F ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (relativeSpec _) (op (Functor.obj (symmetricAlgebra _) F)))

local notation "𝐒(" A ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (relativeSpec _) (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A)))

variable (F : QuasicoherentSheaf X) (A : GradedQuasicoherentAlgebra X) (g : Y ⟶ X)

namespace coneQuotient

section Action

variable [AddModObj 𝕍(F) 𝐒(A)]

/-- **The pulled-back action.** An action of `𝕍(F)` on the cone `Spec_X (⨁ₙ Aₙ)` induces, for
`g : Y ⟶ X`, an action of the base change `𝕍(g^* F)` on the base change `Spec_Y (⨁ₙ g^* Aₙ)`: the
points of the latter over `T ⟶ Y` are the points of the former over `T ⟶ Y ⟶ X`. -/
@[implicit_reducible]
def pullbackAction : AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
    𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) :=
  AddModObj.ofBijective (map_add_comp_relativeSpecSymmetricAlgebraPullbackFst g F)
    (bijective_map_comp_gradedRelativeSpecPullbackFst A g)

/-- The projections from the base changes of `𝕍(F)` and of the cone are compatible with the
pulled-back action. -/
lemma isCompatibleAlong_pullbackAction :
    letI := pullbackAction F A g
    IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
      (gradedRelativeSpecPullbackFst A g) :=
  AddModObj.isCompatibleAlong_ofBijective _ _

variable {F A g} in
/-- An action which is compatible with the given action of `𝕍(F)` is the pulled-back action. -/
lemma eq_pullbackAction (m : AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A))
    (h : IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
      (gradedRelativeSpecPullbackFst A g)) : m = pullbackAction F A g :=
  _root_.CategoryTheory.AddModObj.ext_of_isCompatibleAlong
    (fun T ↦ (bijective_map_comp_gradedRelativeSpecPullbackFst A g T).1) _ _ h
    (isCompatibleAlong_pullbackAction F A g)

end Action

variable {F A g} [AddModObj 𝕍(F) 𝐒(A)] [AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
  𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)]
  (h : IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
    (gradedRelativeSpecPullbackFst A g))

include h in
/-- If `𝕍(F)` acts on the cone by a morphism of cones, then so does its base change on the base
change of the cone. -/
lemma smulVAddDistribClass_of_isCompatibleAlong
    [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)] :
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; Y).asOver Y) 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) :=
  h.smulVAddDistribClass (fun T ↦ (bijective_map_comp_gradedRelativeSpecPullbackFst A g T).1)
    (AffineSpace.asOverMap PUnit.{u + 1} g)
    (map_smul_comp_relativeSpecSymmetricAlgebraPullbackFst g F)
    (map_smul_comp_gradedRelativeSpecPullbackFst A g)

/-- **The quotient stack of a cone by a vector bundle commutes with base change**: the functors from
the fibres of `[g^* C / g^* E]` over `T ⟶ Y` to the fibres of `[C/E]` over `T ⟶ Y ⟶ X` are
equivalences. -/
theorem isEquivalence_baseChange_app (T : Over Y) :
    ((baseChange g h).app (.mk (op T))).toFunctor.IsEquivalence :=
  Over.addActionQuotient.isEquivalence_baseChange_app g h
    (isPullback_relativeSpecSymmetricAlgebraPullbackFst g F)
    (isPullback_gradedRelativeSpecPullbackFst A g) T

/-- The equivalence between the quotient stack `[g^* C / g^* E]` and the base change of the quotient
stack `[C/E]`. -/
def baseChangeEquivalence : Bicategory.Equivalence
    (coneQuotient ((QuasicoherentSheaf.pullback g).obj F)
      ((GradedQuasicoherentAlgebra.pullback g).obj A))
    ((Over.map g).op.toPseudofunctor.comp (coneQuotient F A)) :=
  Over.addActionQuotient.baseChangeEquivalence g h
    (isPullback_relativeSpecSymmetricAlgebraPullbackFst g F)
    (isPullback_gradedRelativeSpecPullbackFst A g)

/-- The equivalence `baseChangeEquivalence` is given by `Over.addActionQuotient.baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom : (baseChangeEquivalence h).hom = baseChange g h :=
  Over.addActionQuotient.baseChangeEquivalence_hom g h _ _

/-- The projection of the cones maps the vertex over `Y` to the vertex over `X`, as morphisms of
presheaves of points. -/
private lemma yoneda_map_vertex_comp_homPrecomp_homX [IsIso A.obj.toMon.one] :
    yoneda.map (gradedRelativeSpecVertex ((GradedQuasicoherentAlgebra.pullback g).obj A)) ≫
        (actionGroupoid.homPrecomp h).homX =
      (Over.map g).unitPrecomp ≫
        (Over.map g).op.whiskerLeft (yoneda.map (gradedRelativeSpecVertex A)) := by
  ext T t
  obtain rfl := toUnit_unique (X := T.unop) t (toUnit _)
  -- at the point `toUnit`, the left side is the value of `homPrecomp` at the vertex over `Y`, and
  -- the right side is the value `toUnit` of `unitPrecomp` followed by the vertex over `X`
  exact (actionGroupoid.homPrecomp_homX_app h (toUnit T.unop ≫ gradedRelativeSpecVertex _)).trans <|
    (map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst A g T.unop).trans
      (congrArg (· ≫ gradedRelativeSpecVertex A)
        ((Over.map g).unitPrecomp_app (toUnit T.unop)).symm)

/-- The isomorphism `vertexCompBaseChangeIso`, with the vertices written as composites of the
vertices of the cones and the projections from the cones. -/
private def vertexπCompBaseChangeIso [IsIso A.obj.toMon.one] :
    (ofPresheafMap
          (yoneda.map (gradedRelativeSpecVertex ((GradedQuasicoherentAlgebra.pullback g).obj A))) ≫
        Over.addActionQuotient.π 𝕍((QuasicoherentSheaf.pullback g).obj F)
          𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) ≫ baseChange g h ≅
      ofPresheafMap (Over.map g).unitPrecomp ≫
        ofPresheafPrecomp (Over.map g) (yoneda.obj (𝟙_ (Over X))) ≫
          (Over.map g).op.toPseudofunctor.whiskerLeft
            (ofPresheafMap (yoneda.map (gradedRelativeSpecVertex A)) ≫
              Over.addActionQuotient.π 𝕍(F) 𝐒(A)) :=
  let q : yoneda.obj 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) ⟶
      (Over.map g).op ⋙ yoneda.obj 𝐒(A) := (actionGroupoid.homPrecomp h).homX
  ofPresheafMapCompPrecompIso (q := q) (πCompBaseChangeIso g h)
    (yoneda_map_vertex_comp_homPrecomp_homX h)

/-- The value of `vertexπCompBaseChangeIso` on the fibre over `T` is `baseChangePointIso` at the
vertex, followed by the identification of the image of the vertex over `Y` with the vertex over
`X`. -/
private lemma vertexπCompBaseChangeIso_hom_as_app_toNatTrans_app [IsIso A.obj.toMon.one]
    (T : Over Y) :
    ((vertexπCompBaseChangeIso h).hom.as.app (.mk (op T))).toNatTrans.app
        ((ofPresheaf.objEquiv (op T)).symm (toUnit T)) =
      (baseChangePointIso g h (toUnit T ≫ gradedRelativeSpecVertex _)).hom ≫
        eqToHom (congrArg point
          (map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst A g T)) := by
  let q : yoneda.obj 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) ⟶
      (Over.map g).op ⋙ yoneda.obj 𝐒(A) := (actionGroupoid.homPrecomp h).homX
  have key := ofPresheafMapCompPrecompIso_hom_as_app_toNatTrans_app (q := q)
    (πCompBaseChangeIso g h) (yoneda_map_vertex_comp_homPrecomp_homX h)
    ((ofPresheaf.objEquiv (op T)).symm (toUnit T))
  rw [Over.addActionQuotient.baseChangePointIso_def, Iso.app_hom, Cat.Hom.toNatIso_hom,
    StrongTrans.isoApp_hom]
  refine key.trans (congrArg (_ ≫ ·) ?_)
  exact eqToHom_map _ _

/-- **Compatibility with the vertices.** The composite `Y ⟶ [g^* C / g^* E] ⟶ g^* [C/E]` of the
vertex and the equivalence is the base change of the vertex `X ⟶ [C/E]`. Its value on the fibre
over `T` is `baseChangeVertexIso` (`vertexCompBaseChangeIso_hom_as_app_toNatTrans_app`). -/
def vertexCompBaseChangeIso [IsIso A.obj.toMon.one] :
    vertex ((QuasicoherentSheaf.pullback g).obj F) ((GradedQuasicoherentAlgebra.pullback g).obj A) ≫
        baseChange g h ≅
      ofPresheafMap (Over.map g).unitPrecomp ≫
        ofPresheafPrecomp (Over.map g) (yoneda.obj (𝟙_ (Over X))) ≫
          (Over.map g).op.toPseudofunctor.whiskerLeft (vertex F A) :=
  Bicategory.whiskerRightIso (eqToIso (vertex_def _ _)) (baseChange g h) ≪≫
    vertexπCompBaseChangeIso h ≪≫
    eqToIso (by rw [← vertex_def])

/-- On fibres over `T`, the equivalence sends the vertex of `[g^* C / g^* E]` to
the vertex of `[C/E]`. -/
def baseChangeVertexIso [IsIso A.obj.toMon.one] (T : Over Y) :
    ((baseChange g h).app (.mk (op T))).toFunctor.obj (vertexObj
        ((QuasicoherentSheaf.pullback g).obj F) ((GradedQuasicoherentAlgebra.pullback g).obj A) T) ≅
      vertexObj F A ((Over.map g).obj T) :=
  baseChangePointIso g h _ ≪≫ eqToIso (congrArg point
    (map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst A g T))

/-- The forward morphism of `baseChangeVertexIso` is that of `baseChangePointIso` at the vertex,
followed by the identification of the image of the vertex over `Y` with the vertex over `X`. -/
@[simp]
lemma baseChangeVertexIso_hom [IsIso A.obj.toMon.one] (T : Over Y) :
    (baseChangeVertexIso h T).hom = (baseChangePointIso g h _).hom ≫
      eqToHom (congrArg point
        (map_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecPullbackFst A g T)) :=
  (rfl)

/-- The components of an invertible modification `i` between strong transformations into `Cat`,
composed with equalities of its source and of its target. The composite `e` and the endpoints `y`
and `z` of the component `k` of `i` are arguments with defining equations, so that the lemma applies
by unification without unfolding the strong transformations. -/
private lemma eqToIso_whiskerRight_trans_trans_eqToIso_hom_as_app_toNatTrans_app
    {K : Type*} [Bicategory K] {F₁ F₂ F₃ : K ⥤ᵖ Cat.{u, u + 1}} {a a' : F₁ ⟶ F₂} {b : F₂ ⟶ F₃}
    {c c' : F₁ ⟶ F₃} {e : a ≫ b ≅ c} {i : a' ≫ b ≅ c'} (ha : a = a') (hc : c' = c)
    (he : e = Bicategory.whiskerRightIso (eqToIso ha) b ≪≫ i ≪≫ eqToIso hc) (U : K) (x : F₁.obj U)
    {y : F₂.obj U} (hy : (a.app U).toFunctor.obj x = y) (hy' : (a'.app U).toFunctor.obj x = y)
    {z : F₃.obj U} (hz : z = (c.app U).toFunctor.obj x) (hz' : (c'.app U).toFunctor.obj x = z)
    (k : (b.app U).toFunctor.obj y ⟶ z)
    (hk : (i.hom.as.app U).toNatTrans.app x =
      (b.app U).toFunctor.map (eqToHom hy') ≫ k ≫ eqToHom hz'.symm) :
    (e.hom.as.app U).toNatTrans.app x = (b.app U).toFunctor.map (eqToHom hy) ≫ k ≫ eqToHom hz := by
  subst ha hc he hy hz'
  simpa using hk

/-- The value of `vertexCompBaseChangeIso` on the fibre over `T` is `baseChangeVertexIso`, up to the
identifications `vertex_app_obj` of the values of the vertices. -/
theorem vertexCompBaseChangeIso_hom_as_app_toNatTrans_app [IsIso A.obj.toMon.one] (T : Over Y) :
    ((vertexCompBaseChangeIso h).hom.as.app (.mk (op T))).toNatTrans.app
        ((ofPresheaf.objEquiv (op T)).symm (toUnit T)) =
      ((baseChange g h).app (.mk (op T))).toFunctor.map (eqToHom (vertex_app_obj _ _ T)) ≫
        (baseChangeVertexIso h T).hom ≫
          eqToHom (vertex_app_obj F A ((Over.map g).obj T)).symm := by
  have hk := vertexπCompBaseChangeIso_hom_as_app_toNatTrans_app h T
  rw [← baseChangeVertexIso_hom] at hk
  exact eqToIso_whiskerRight_trans_trans_eqToIso_hom_as_app_toNatTrans_app
    (i := vertexπCompBaseChangeIso h) (vertex_def _ _) (by rw [← vertex_def])
    (by rw [vertexCompBaseChangeIso]) (.mk (op T)) ((ofPresheaf.objEquiv (op T)).symm (toUnit T))
    (vertex_app_obj _ _ T) rfl (vertex_app_obj F A ((Over.map g).obj T)).symm rfl
    (baseChangeVertexIso h T).hom (by
      -- the two transports are identities
      refine hk.trans (Eq.symm ?_)
      exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))

section LineAction

variable [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)]
  [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; Y).asOver Y) 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)]

/-- **Compatibility with the actions of the affine lines.** On the image in `[g^* C / g^* E]` of a
point `t` of `g^* C`, scaling by `a : T ⟶ 𝔸¹_Y` and then applying the equivalence is applying the
equivalence and then scaling by the image of `a` in `𝔸¹_X`. -/
def baseChangeSmulIso {T : Over Y} (a : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    ((baseChange g h).app (.mk (op T))).toFunctor.obj
        (((lineAction ((QuasicoherentSheaf.pullback g).obj F)
          ((GradedQuasicoherentAlgebra.pullback g).obj A)).smul (U := T) a).obj (point t)) ≅
      ((lineAction F A).smul (U := (Over.map g).obj T)
          ((Over.map g).map a ≫ AffineSpace.asOverMap PUnit.{u + 1} g)).obj
        (((baseChange g h).app (.mk (op T))).toFunctor.obj (point t)) :=
  ((baseChange g h).app (.mk (op T))).toFunctor.mapIso (lineActionπIso _ _ a t) ≪≫
    baseChangePointIso g h (a • t) ≪≫
    eqToIso (congrArg point (map_smul_comp_gradedRelativeSpecPullbackFst A g a t)) ≪≫
    (lineActionπIso F A _ _).symm ≪≫
    ((lineAction F A).smul (U := (Over.map g).obj T) _).mapIso (baseChangePointIso g h t).symm

/-- The isomorphism `baseChangeSmulIso` as the composite of its factors. -/
lemma baseChangeSmulIso_def {T : Over Y} (a : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    baseChangeSmulIso h a t =
      ((baseChange g h).app (.mk (op T))).toFunctor.mapIso (lineActionπIso _ _ a t) ≪≫
        baseChangePointIso g h (a • t) ≪≫
        eqToIso (congrArg point (map_smul_comp_gradedRelativeSpecPullbackFst A g a t)) ≪≫
        (lineActionπIso F A _ _).symm ≪≫
        ((lineAction F A).smul (U := (Over.map g).obj T) _).mapIso
          (baseChangePointIso g h t).symm := by
  rw [baseChangeSmulIso]

end LineAction

end coneQuotient

end TauCeti.AlgebraicGeometry

end
