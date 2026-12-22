/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.Cone.Action
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Grading
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Gerbe
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.MonoidAction

/-!
# The quotient stack of a cone by a vector bundle

Let `X` be a scheme, and let `E` be an additive group scheme over `X` acting on a scheme `C` over
`X`. This file defines the quotient stack `[C/E]`, a stack in groupoids on the fppf site of schemes
over `X`: the stackification of the action groupoid with objects the points of `C` and arrows
`(e, x) : x ⟶ e +ᵥ x`.

For a cone `C = Spec_X (⨁ₙ Aₙ)` with an action of the linear scheme `E = 𝕍(F) = Spec_X (Sym F)` by
a morphism of cones, that is, with `c • (e +ᵥ x) = c • e +ᵥ c • x`
(`TauCeti.CategoryTheory.SMulVAddDistribClass`), the quotient stack `[C/E]` is the local form of a
cone stack. It carries

* an action of the multiplicative monoid of the affine line `𝔸¹_X`, with its coherence
  isomorphisms (`TauCeti.AlgebraicGeometry.coneQuotient.lineAction`), for which the projection
  `C ⟶ [C/E]` is equivariant;
* a vertex `X ⟶ [C/E]` (`TauCeti.AlgebraicGeometry.coneQuotient.vertex`), which is fixed by the
  action, and to which `0` contracts `[C/E]`
  (`TauCeti.AlgebraicGeometry.coneQuotient.lineActionZeroIso`).

When `F` is finite locally free, `E` is a vector bundle; this is not needed for the construction.

The quotient stack is determined in simple cases by the theorems on action groupoids in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction`: it is `C` for a trivial
group `E`, it is a point for `E` acting on itself by translation, and it is a gerbe over `X` for `E`
acting on `C = X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.coneQuotient E C`: the quotient stack `[C/E]`.
* `TauCeti.AlgebraicGeometry.coneQuotient.π`: the projection `C ⟶ [C/E]`.
* `TauCeti.AlgebraicGeometry.coneQuotient.map τ f h`: the morphism `[C/E] ⟶ [C'/E']` induced by an
  equivariant pair, with `TauCeti.AlgebraicGeometry.coneQuotient.mapId` and
  `TauCeti.AlgebraicGeometry.coneQuotient.mapComp`.
* `TauCeti.AlgebraicGeometry.coneQuotient.lineAction F A`: the action of the affine line.
* `TauCeti.AlgebraicGeometry.coneQuotient.vertex F A`: the vertex.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme AffineSpace)
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj

open scoped MonObj AddMonObj CommRingObj _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The quotient stack `[C/E]` of a scheme `C` over `X` by an action of an additive group
scheme `E` over `X`: the stackification, for the fppf topology on schemes over `X`, of the action
groupoid. The main case is that of a vector bundle `E` acting on a cone `C`. -/
abbrev coneQuotient (E C : Over X) [AddGrpObj E] [AddModObj E C] :
    LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.quotient (Scheme.fppfTopology.over X) (actionGroupoid E C)

namespace coneQuotient

section Basic

variable (E C : Over X) [AddGrpObj E] [AddModObj E C]

/-- `[C/E]` is a stack for the fppf topology. -/
instance isStack : (coneQuotient E C).IsStack (Scheme.fppfTopology.over X) :=
  inferInstance

/-- `[C/E]` is fibred in groupoids. -/
instance isGroupoid_obj (T : Over X) : IsGroupoid ((coneQuotient E C).obj (.mk (op T))) :=
  inferInstance

/-- The projection `C ⟶ [C/E]`, on the discrete stack of points of `C`. -/
abbrev π : ofPresheaf.{u + 1} (yoneda.obj C) ⟶ coneQuotient E C :=
  Stack.quotient.π (Scheme.fppfTopology.over X) (actionGroupoid E C)

variable {E C} in
/-- The object of `[C/E]` over `T` which is the image of a point `T ⟶ C`. -/
def toFiber {T : Over X} (t : T ⟶ C) : (coneQuotient E C).obj (.mk (op T)) :=
  (Stack.quotient.unitFunctor (Scheme.fppfTopology.over X) (actionGroupoid E C) T).obj ⟨t⟩

variable {E C} {E' C' : Over X} [AddGrpObj E'] [AddModObj E' C']

/-- The morphism `[C/E] ⟶ [C'/E']` induced by a homomorphism `τ : E ⟶ E'` and a morphism
`f : C ⟶ C'` with `f (e +ᵥ x) = τ e +ᵥ f x`. -/
abbrev map (τ : E ⟶ E') [IsAddMonHom τ] (f : C ⟶ C')
    (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C']) : coneQuotient E C ⟶ coneQuotient E' C' :=
  Stack.quotient.map (Scheme.fppfTopology.over X) (actionGroupoid.hom τ f h)

/-- The morphism of quotient stacks induced by identities is isomorphic to the identity. -/
def mapId : map (𝟙 E) (𝟙 C) (by simp) ≅ 𝟙 (coneQuotient E C) :=
  eqToIso (congrArg (Stack.quotient.map _) actionGroupoid.hom_id) ≪≫ Stack.quotient.mapId _ _

/-- The morphism of quotient stacks induced by composites is isomorphic to the composite. -/
def mapComp {E'' C'' : Over X} [AddGrpObj E''] [AddModObj E'' C''] (τ : E ⟶ E') [IsAddMonHom τ]
    (f : C ⟶ C') (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C']) (τ' : E' ⟶ E'') [IsAddMonHom τ']
    (f' : C' ⟶ C'') (h' : δ[E',C'] ≫ f' = (τ' ⊗ₘ f') ≫ δ[E'',C'']) :
    map (τ ≫ τ') (f ≫ f') (by simp [reassoc_of% h, h']) ≅ map τ f h ≫ map τ' f' h' :=
  eqToIso (congrArg (Stack.quotient.map _) (actionGroupoid.hom_comp τ f h τ' f' h')) ≪≫
    Stack.quotient.mapComp _ _ _

end Basic

section Cone

local notation "𝕍(" F ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (relativeSpec _) (op (Functor.obj (symmetricAlgebra _) F)))

local notation "𝐒(" A ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (relativeSpec _) (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A)))

variable (F : QuasicoherentSheaf X) (A : GradedQuasicoherentAlgebra X) [AddModObj 𝕍(F) 𝐒(A)]

section Vertex

variable [IsIso A.obj.toMon.one]

/-- **The vertex** `X ⟶ [C/E]`: the composite of the vertex `X ⟶ C` of the cone and the projection
`C ⟶ [C/E]`. -/
def vertex : ofPresheaf.{u + 1} (yoneda.obj (𝟙_ (Over X))) ⟶ coneQuotient 𝕍(F) 𝐒(A) :=
  ofPresheafMap (yoneda.map (gradedRelativeSpecVertex A)) ≫ π 𝕍(F) 𝐒(A)

/-- The vertex of `[C/E]` as an object of its fibre over `T`. -/
def vertexObj (T : Over X) : (coneQuotient 𝕍(F) 𝐒(A)).obj (.mk (op T)) :=
  toFiber (toUnit T ≫ gradedRelativeSpecVertex A)

/-- The value of the vertex `X ⟶ [C/E]` at the structure morphism of `T` is `vertexObj F A T`. -/
lemma vertex_app_obj (T : Over X) :
    ((vertex F A).app (.mk (op T))).toFunctor.obj ((ofPresheaf.objEquiv (op T)).symm (toUnit T)) =
      vertexObj F A T :=
  (rfl)

end Vertex

variable [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)]

/-- The action of the multiplicative monoid of the affine line on the action groupoid of `𝕍(F)` on
the cone `Spec_X (⨁ₙ Aₙ)`, by the contractions of both. -/
def actionGroupoidLineAction :
    GroupoidObject.MonoidAction (yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X))
      (actionGroupoid 𝕍(F) 𝐒(A)) :=
  actionGroupoid.monoidAction 𝕍(F) 𝐒(A) (𝔸(PUnit.{u + 1}; X).asOver X)
    ((smulVAddDistribClass_regular_iff _ _).1
      (smulVAddDistribClass_relativeSpecSymmetricAlgebra F))

/-- **The scaling action.** The action of the multiplicative monoid of the affine line `𝔸¹_X` on the
quotient stack `[C/E]` of a cone `C = Spec_X (⨁ₙ Aₙ)` by `E = 𝕍(F)`, induced by the contractions of
`C` and `E`. -/
def lineAction : Stack.MonoidAction (yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X))
    (coneQuotient 𝕍(F) 𝐒(A)) :=
  Stack.quotient.monoidAction _ (actionGroupoidLineAction F A)

/-- The projection `C ⟶ [C/E]` commutes with scaling: `a` times the image of a point `t` of `C` is
isomorphic to the image of `a • t`. -/
def lineActionπIso {T : Over X} (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) (t : T ⟶ 𝐒(A)) :
    ((lineAction F A).smul (U := T) a).obj (toFiber t) ≅ toFiber (a • t) :=
  (Stack.quotient.unitFunctorSmulIso (Scheme.fppfTopology.over X) (actionGroupoidLineAction F A)
    (U := T) a).app ⟨t⟩

variable [IsIso A.obj.toMon.one]

/-- The vertex of `[C/E]` is fixed by scaling. -/
def lineActionVertexIso {T : Over X} (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) :
    ((lineAction F A).smul (U := T) a).obj (vertexObj F A T) ≅ vertexObj F A T :=
  lineActionπIso F A a _ ≪≫ eqToIso (congrArg toFiber
    ((congrArg (_ ≫ ·) (smul_gradedRelativeSpec A)).trans
    (lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul A a)))

omit [AddModObj 𝕍(F) 𝐒(A)] [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)] in
private lemma zero_smul_eq {T : Over X} (t : T ⟶ 𝐒(A)) :
    (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) • t = toUnit T ≫ gradedRelativeSpecVertex A :=
  (congrArg (_ ≫ ·) (smul_gradedRelativeSpec A)).trans (lift_zero_comp_gradedRelativeSpecSMul A t)

/-- **Scaling by zero contracts to the vertex.** The endofunctor `0 • -` of the fibre of `[C/E]`
over `T` is isomorphic to the constant functor at the vertex. -/
def lineActionZeroIso (T : Over X) :
    (lineAction F A).smul (U := T) (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) ≅
      (Functor.const _).obj (vertexObj F A T) :=
  Stack.quotient.contractIso _ (actionGroupoidLineAction F A) (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    ⟨toUnit T ≫ gradedRelativeSpecVertex A⟩
    -- in both conditions, `change` unfolds sections of representable presheaves to morphisms
    (fun S (q : S ⟶ T) (x : S ⟶ 𝐒(A)) ↦ by
      change (q ≫ 0) • x = q ≫ toUnit T ≫ gradedRelativeSpecVertex A
      rw [AddMonObj.comp_zero, zero_smul_eq, comp_toUnit_assoc])
    (fun S (q : S ⟶ T) (r : S ⟶ 𝕍(F) ⊗ 𝐒(A)) ↦ by
      change lift ((q ≫ 0) • (r ≫ fst _ _)) ((q ≫ 0) • (r ≫ snd _ _)) =
        (q ≫ toUnit T ≫ gradedRelativeSpecVertex A) ≫ lift 0 (𝟙 _)
      rw [AddMonObj.comp_zero, zero_smul_eq, comp_lift, Category.comp_id, comp_toUnit_assoc,
        AddMonObj.comp_zero]
      congr 1
      · rw [gradedRelativeSpecVertex_gradedSymmetricAlgebra]
        exact AddMonObj.comp_zero (M := 𝕍(F)) _
      · exact zero_smul_eq A _)

end Cone

end coneQuotient

end TauCeti.AlgebraicGeometry

end
