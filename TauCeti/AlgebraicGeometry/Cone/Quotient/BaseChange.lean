/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cone.Quotient
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group.BaseChange
public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient.BaseChange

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

The statements are for any action of `𝕍(g^* F)` on `Spec_Y (⨁ₙ g^* Aₙ)` which is compatible with the
given one (`TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`); by uniqueness this is the
pulled-back action.

## Main declarations

* `TauCeti.AlgebraicGeometry.coneQuotient.pullbackAction F A g`: the pulled-back action, with
  `isCompatibleAlong_pullbackAction` and `smulVAddDistribClass_of_isCompatibleAlong`.
* `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeEquivalence`: the equivalence between
  `[g^* C / g^* E]` and the base change of `[C/E]`.
* `TauCeti.AlgebraicGeometry.coneQuotient.πCompBaseChangeIso` and
  `TauCeti.AlgebraicGeometry.coneQuotient.vertexCompBaseChangeIso`: its compatibility with the
  projections and the vertices, with the forms `baseChangePointIso` and `baseChangeVertexIso` on
  fibres.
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
open Over.addActionQuotient (point)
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
    (bijective_map_comp_gradedRelativeSpecOverMap A g)

/-- The projections from the base changes of `𝕍(F)` and of the cone are compatible with the
pulled-back action. -/
lemma isCompatibleAlong_pullbackAction :
    letI := pullbackAction F A g
    IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
      (gradedRelativeSpecOverMap A g) :=
  AddModObj.isCompatibleAlong_ofBijective _ _

variable {F A g} in
/-- An action which is compatible with the given action of `𝕍(F)` is the pulled-back action. -/
lemma eq_pullbackAction (m : AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A))
    (h : IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
      (gradedRelativeSpecOverMap A g)) : m = pullbackAction F A g :=
  _root_.CategoryTheory.AddModObj.ext_of_isCompatibleAlong
    (fun T ↦ (bijective_map_comp_gradedRelativeSpecOverMap A g T).1) _ _ h
    (isCompatibleAlong_pullbackAction F A g)

end Action

variable {F A g} [AddModObj 𝕍(F) 𝐒(A)] [AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
  𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)]
  (h : IsCompatibleAlong (relativeSpecSymmetricAlgebraPullbackFst g F)
    (gradedRelativeSpecOverMap A g))

include h in
/-- If `𝕍(F)` acts on the cone by a morphism of cones, then so does its base change on the base
change of the cone. -/
lemma smulVAddDistribClass_of_isCompatibleAlong
    [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)] :
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; Y).asOver Y) 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) :=
  h.smulVAddDistribClass (fun T ↦ (bijective_map_comp_gradedRelativeSpecOverMap A g T).1)
    (AffineSpace.asOverMap PUnit.{u + 1} g)
    (map_smul_comp_relativeSpecSymmetricAlgebraPullbackFst g F)
    (map_smul_comp_gradedRelativeSpecOverMap A g)

/-- The morphism from the quotient stack `[g^* C / g^* E]` over `Y` to the base change along
`g : Y ⟶ X` of the quotient stack `[C/E]`, for a cone `C` and `E = 𝕍(F)`. -/
def baseChange : coneQuotient ((QuasicoherentSheaf.pullback g).obj F)
    ((GradedQuasicoherentAlgebra.pullback g).obj A) ⟶
      (Over.map g).op.toPseudofunctor.comp (coneQuotient F A) :=
  Over.addActionQuotient.baseChange g h

lemma baseChange_def : baseChange h = Over.addActionQuotient.baseChange g h :=
  (rfl)

/-- **The quotient stack of a cone by a vector bundle commutes with base change**: the functors from
the fibres of `[g^* C / g^* E]` over `T ⟶ Y` to the fibres of `[C/E]` over `T ⟶ Y ⟶ X` are
equivalences. -/
theorem isEquivalence_baseChange_app (T : Over Y) :
    ((baseChange h).app (.mk (op T))).toFunctor.IsEquivalence :=
  Over.addActionQuotient.isEquivalence_baseChange_app g h
    (isPullback_relativeSpecSymmetricAlgebraPullbackFst g F)
    (isPullback_gradedRelativeSpecOverMap A g) T

/-- The equivalence between the quotient stack `[g^* C / g^* E]` and the base change of the quotient
stack `[C/E]`. -/
def baseChangeEquivalence : Bicategory.Equivalence
    (coneQuotient ((QuasicoherentSheaf.pullback g).obj F)
      ((GradedQuasicoherentAlgebra.pullback g).obj A))
    ((Over.map g).op.toPseudofunctor.comp (coneQuotient F A)) :=
  Over.addActionQuotient.baseChangeEquivalence g h
    (isPullback_relativeSpecSymmetricAlgebraPullbackFst g F)
    (isPullback_gradedRelativeSpecOverMap A g)

/-- The equivalence `baseChangeEquivalence` is given by `baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom : (baseChangeEquivalence h).hom = baseChange h :=
  Over.addActionQuotient.baseChangeEquivalence_hom g h _ _

/-- **Compatibility with the projections from the cones.** The composite
`g^* C ⟶ [g^* C / g^* E] ⟶ g^* [C/E]` is the base change of the projection `C ⟶ [C/E]`. -/
def πCompBaseChangeIso :
    Over.addActionQuotient.π 𝕍((QuasicoherentSheaf.pullback g).obj F)
        𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) ≫ baseChange h ≅
      ofPresheafMap (actionGroupoid.homPrecomp h).homX ≫
        ofPresheafPrecomp (Over.map g) (yoneda.obj 𝐒(A)) ≫
          (Over.map g).op.toPseudofunctor.whiskerLeft (Over.addActionQuotient.π 𝕍(F) 𝐒(A)) :=
  Over.addActionQuotient.πCompBaseChangeIso g h

/-- The component of `πCompBaseChangeIso` at a point: the equivalence sends the image in
`[g^* C / g^* E]` of a point `t` of `g^* C` to the image in `[C/E]` of the point of `C` under
`t`. -/
def baseChangePointIso {T : Over Y}
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    ((baseChange h).app (.mk (op T))).toFunctor.obj (point t) ≅
      point (E := 𝕍(F)) ((Over.map g).map t ≫ gradedRelativeSpecOverMap A g) :=
  Over.addActionQuotient.baseChangePointIso g h t

lemma baseChangePointIso_def {T : Over Y}
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    baseChangePointIso h t =
      (Cat.Hom.toNatIso (StrongTrans.isoApp (πCompBaseChangeIso h) (.mk (op T)))).app
        ((ofPresheaf.objEquiv (op T)).symm t) :=
  Over.addActionQuotient.baseChangePointIso_def g h t

variable (g) in
/-- The morphism from the final object `Y` of `Over Y` to the restriction along `Over.map g` of the
final object `X` of `Over X`, as presheaves: it sends `T ⟶ Y` to `T ⟶ Y ⟶ X`. -/
def unitPrecomp : yoneda.obj (𝟙_ (Over Y)) ⟶ (Over.map g).op ⋙ yoneda.obj (𝟙_ (Over X)) where
  app T := ↾fun _ ↦ toUnit ((Over.map g).obj T.unop)
  naturality _ _ _ := by ext; exact toUnit_unique (X := (Over.map g).obj _) _ _

variable (g) in
/-- The value of `unitPrecomp`. It is not a `simp` lemma because `simp` unfolds the sections of
representable presheaves in its left-hand side. -/
lemma unitPrecomp_app {T : Over Y} (t : T ⟶ 𝟙_ (Over Y)) :
    (unitPrecomp g).app (op T) t = toUnit ((Over.map g).obj T) :=
  (rfl)

/-- **Compatibility with the vertices.** The composite `Y ⟶ [g^* C / g^* E] ⟶ g^* [C/E]` of the
vertex and the equivalence is the base change of the vertex `X ⟶ [C/E]`. -/
def vertexCompBaseChangeIso [IsIso A.obj.toMon.one] :
    vertex ((QuasicoherentSheaf.pullback g).obj F) ((GradedQuasicoherentAlgebra.pullback g).obj A) ≫
        baseChange h ≅
      ofPresheafMap (unitPrecomp g) ≫ ofPresheafPrecomp (Over.map g) (yoneda.obj (𝟙_ (Over X))) ≫
        (Over.map g).op.toPseudofunctor.whiskerLeft (vertex F A) :=
  let π' := Over.addActionQuotient.π 𝕍((QuasicoherentSheaf.pullback g).obj F)
    𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)
  let v' := yoneda.map (gradedRelativeSpecVertex ((GradedQuasicoherentAlgebra.pullback g).obj A))
  let v := yoneda.map (gradedRelativeSpecVertex A)
  let q : yoneda.obj 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) ⟶
      (Over.map g).op ⋙ yoneda.obj 𝐒(A) := (actionGroupoid.homPrecomp h).homX
  have w : v' ≫ q = unitPrecomp g ≫ (Over.map g).op.whiskerLeft v := by
    ext T t
    obtain rfl := toUnit_unique (X := T.unop) t (toUnit _)
    exact map_toUnit_comp_gradedRelativeSpecVertex_comp A g T.unop
  let i : (ofPresheafMap v' ≫ π') ≫ baseChange h ≅ ofPresheafMap (unitPrecomp g) ≫
      ofPresheafPrecomp (Over.map g) (yoneda.obj (𝟙_ (Over X))) ≫
        (Over.map g).op.toPseudofunctor.whiskerLeft
          (ofPresheafMap v ≫ Over.addActionQuotient.π 𝕍(F) 𝐒(A)) :=
    ofPresheafMapCompPrecompIso (q := q) (πCompBaseChangeIso h) w
  let j : vertex ((QuasicoherentSheaf.pullback g).obj F)
      ((GradedQuasicoherentAlgebra.pullback g).obj A) ≅ ofPresheafMap v' ≫ π' :=
    eqToIso (vertex_def _ _)
  Bicategory.whiskerRightIso j (baseChange h) ≪≫ i ≪≫ eqToIso (by rw [← vertex_def])

/-- On fibres over `T`, the equivalence sends the vertex of `[g^* C / g^* E]` to
the vertex of `[C/E]`. -/
def baseChangeVertexIso [IsIso A.obj.toMon.one] (T : Over Y) :
    ((baseChange h).app (.mk (op T))).toFunctor.obj (vertexObj
        ((QuasicoherentSheaf.pullback g).obj F) ((GradedQuasicoherentAlgebra.pullback g).obj A) T) ≅
      vertexObj F A ((Over.map g).obj T) :=
  baseChangePointIso h _ ≪≫
    eqToIso (congrArg point (map_toUnit_comp_gradedRelativeSpecVertex_comp A g T))

/-- The forward morphism of `baseChangeVertexIso` is that of `baseChangePointIso` at the vertex,
followed by the identification of the image of the vertex over `Y` with the vertex over `X`. -/
@[simp]
lemma baseChangeVertexIso_hom [IsIso A.obj.toMon.one] (T : Over Y) :
    (baseChangeVertexIso h T).hom = (baseChangePointIso h _).hom ≫
      eqToHom (congrArg point (map_toUnit_comp_gradedRelativeSpecVertex_comp A g T)) :=
  (rfl)

section LineAction

variable [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)]
  [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; Y).asOver Y) 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)]

/-- **Compatibility with the actions of the affine lines.** On the image in `[g^* C / g^* E]` of a
point `t` of `g^* C`, scaling by `a : T ⟶ 𝔸¹_Y` and then applying the equivalence is applying the
equivalence and then scaling by the image of `a` in `𝔸¹_X`. -/
def baseChangeSmulIso {T : Over Y} (a : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    ((baseChange h).app (.mk (op T))).toFunctor.obj
        (((lineAction ((QuasicoherentSheaf.pullback g).obj F)
          ((GradedQuasicoherentAlgebra.pullback g).obj A)).smul (U := T) a).obj (point t)) ≅
      ((lineAction F A).smul (U := (Over.map g).obj T)
          ((Over.map g).map a ≫ AffineSpace.asOverMap PUnit.{u + 1} g)).obj
        (((baseChange h).app (.mk (op T))).toFunctor.obj (point t)) :=
  ((baseChange h).app (.mk (op T))).toFunctor.mapIso (lineActionπIso _ _ a t) ≪≫
    baseChangePointIso h (a • t) ≪≫
    eqToIso (congrArg point (map_smul_comp_gradedRelativeSpecOverMap A g a t)) ≪≫
    (lineActionπIso F A _ _).symm ≪≫
    ((lineAction F A).smul (U := (Over.map g).obj T) _).mapIso (baseChangePointIso h t).symm

lemma baseChangeSmulIso_def {T : Over Y} (a : T ⟶ 𝔸(PUnit.{u + 1}; Y).asOver Y)
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    baseChangeSmulIso h a t =
      ((baseChange h).app (.mk (op T))).toFunctor.mapIso (lineActionπIso _ _ a t) ≪≫
        baseChangePointIso h (a • t) ≪≫
        eqToIso (congrArg point (map_smul_comp_gradedRelativeSpecOverMap A g a t)) ≪≫
        (lineActionπIso F A _ _).symm ≪≫
        ((lineAction F A).smul (U := (Over.map g).obj T) _).mapIso (baseChangePointIso h t).symm :=
  (rfl)

end LineAction

end coneQuotient

end TauCeti.AlgebraicGeometry

end
