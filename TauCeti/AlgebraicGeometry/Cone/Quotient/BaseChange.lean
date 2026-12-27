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
`T ⟶ Y ⟶ X`. The equivalence is compatible with the projections from the cones, with the vertices
and, on points of the cone, with the actions of the affine lines over `Y` and `X`. No finiteness or
flatness hypothesis is needed.

The compatibilities are isomorphisms for each point of the cone separately, as for the action of the
affine line itself: their naturality in the point is not proved here.

The statements are for any action of `𝕍(g^* F)` on `Spec_Y (⨁ₙ g^* Aₙ)` which is compatible with the
given one (`TauCeti.CategoryTheory.AddModObj.IsCompatibleAlong`); by uniqueness this is the
pulled-back action.

## Main declarations

* `TauCeti.AlgebraicGeometry.coneQuotient.pullbackAction F A g`: the pulled-back action, with
  `isCompatibleAlong_pullbackAction` and `smulVAddDistribClass_of_isCompatibleAlong`.
* `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeEquivalence`: the equivalence between
  `[g^* C / g^* E]` and the base change of `[C/E]`.
* `TauCeti.AlgebraicGeometry.coneQuotient.baseChangePointIso`,
  `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeVertexIso` and
  `TauCeti.AlgebraicGeometry.coneQuotient.baseChangeSmulIso`: its compatibility with the
  projections, the vertices and the actions of the affine lines.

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
  AddModObj.ofBijective (map_add_comp_symmetricAlgebraRelativeSpecOverMap F g)
    (bijective_map_comp_gradedRelativeSpecOverMap A g)

/-- The projections from the base changes of `𝕍(F)` and of the cone are compatible with the
pulled-back action. -/
lemma isCompatibleAlong_pullbackAction :
    letI := pullbackAction F A g
    IsCompatibleAlong (symmetricAlgebraRelativeSpecOverMap F g) (gradedRelativeSpecOverMap A g) :=
  AddModObj.isCompatibleAlong_ofBijective _ _

variable {F A g} in
/-- An action which is compatible with the given action of `𝕍(F)` is the pulled-back action. -/
lemma eq_pullbackAction (m : AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A))
    (h : IsCompatibleAlong (symmetricAlgebraRelativeSpecOverMap F g)
      (gradedRelativeSpecOverMap A g)) : m = pullbackAction F A g :=
  IsCompatibleAlong.ext (fun T ↦ (bijective_map_comp_gradedRelativeSpecOverMap A g T).1) _ _ h
    (isCompatibleAlong_pullbackAction F A g)

end Action

variable {F A g} [AddModObj 𝕍(F) 𝐒(A)] [AddModObj 𝕍((QuasicoherentSheaf.pullback g).obj F)
  𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)]
  (h : IsCompatibleAlong (symmetricAlgebraRelativeSpecOverMap F g) (gradedRelativeSpecOverMap A g))

include h in
/-- If `𝕍(F)` acts on the cone by a morphism of cones, then so does its base change on the base
change of the cone. -/
lemma smulVAddDistribClass_of_isCompatibleAlong
    [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)] :
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; Y).asOver Y) 𝕍((QuasicoherentSheaf.pullback g).obj F)
      𝐒((GradedQuasicoherentAlgebra.pullback g).obj A) :=
  h.smulVAddDistribClass (fun T ↦ (bijective_map_comp_gradedRelativeSpecOverMap A g T).1)
    (AffineSpace.asOverMap PUnit.{u + 1} g)
    (map_smul_comp_symmetricAlgebraRelativeSpecOverMap F g)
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
    (isPullback_symmetricAlgebraRelativeSpecOverMap F g) (isPullback_gradedRelativeSpecOverMap A g)
    T

/-- The equivalence between the quotient stack `[g^* C / g^* E]` and the base change of the quotient
stack `[C/E]`. -/
def baseChangeEquivalence : Bicategory.Equivalence
    (coneQuotient ((QuasicoherentSheaf.pullback g).obj F)
      ((GradedQuasicoherentAlgebra.pullback g).obj A))
    ((Over.map g).op.toPseudofunctor.comp (coneQuotient F A)) :=
  Over.addActionQuotient.baseChangeEquivalence g h
    (isPullback_symmetricAlgebraRelativeSpecOverMap F g) (isPullback_gradedRelativeSpecOverMap A g)

/-- The equivalence `baseChangeEquivalence` is given by `baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom : (baseChangeEquivalence h).hom = baseChange h :=
  Over.addActionQuotient.baseChangeEquivalence_hom g h _ _

/-- **Compatibility with the projections from the cones.** The equivalence sends the image in
`[g^* C / g^* E]` of a point `t` of `g^* C` to the image in `[C/E]` of the point of `C` under
`t`. -/
def baseChangePointIso {T : Over Y}
    (t : T ⟶ 𝐒((GradedQuasicoherentAlgebra.pullback g).obj A)) :
    ((baseChange h).app (.mk (op T))).toFunctor.obj (point t) ≅
      point (E := 𝕍(F)) ((Over.map g).map t ≫ gradedRelativeSpecOverMap A g) :=
  Over.addActionQuotient.baseChangePointIso g h t

/-- **Compatibility with the vertices.** The equivalence sends the vertex of `[g^* C / g^* E]` to
the vertex of `[C/E]`. -/
def baseChangeVertexIso [IsIso A.obj.toMon.one] (T : Over Y) :
    ((baseChange h).app (.mk (op T))).toFunctor.obj (vertexObj
        ((QuasicoherentSheaf.pullback g).obj F) ((GradedQuasicoherentAlgebra.pullback g).obj A) T) ≅
      vertexObj F A ((Over.map g).obj T) :=
  baseChangePointIso h _ ≪≫
    eqToIso (congrArg point (map_toUnit_comp_gradedRelativeSpecVertex_comp A g T))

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

end LineAction

end coneQuotient

end TauCeti.AlgebraicGeometry

end
