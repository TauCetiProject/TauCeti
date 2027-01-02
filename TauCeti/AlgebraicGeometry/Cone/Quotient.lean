/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Cone.Action
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Grading
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Over
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.MonoidAction

/-!
# The quotient stack of a cone by a vector bundle

Let `X` be a scheme, and let the linear scheme `E = 𝕍(F) = Spec_X (Sym F)` act on a cone
`C = Spec_X (⨁ₙ Aₙ)` over `X`. This file studies the quotient stack `[C/E]`, the special case of
`CategoryTheory.Over.addActionQuotient` for this action, which is a stack in groupoids on the fppf
site of schemes over `X`.

If `E` acts by a morphism of cones, that is, with `c • (e +ᵥ x) = c • e +ᵥ c • x`
(`TauCeti.CategoryTheory.SMulVAddDistribClass`), the quotient stack `[C/E]` is the local form of a
cone stack. It carries

* an action of the multiplicative monoid of the affine line `𝔸¹_X`, with its coherence
  isomorphisms (`TauCeti.AlgebraicGeometry.coneQuotient.lineAction`); scaling the image in `[C/E]`
  of a point `t` of `C` by `a` is isomorphic to the image of `a • t`
  (`TauCeti.AlgebraicGeometry.coneQuotient.lineActionπIso`);
* a vertex `X ⟶ [C/E]` (`TauCeti.AlgebraicGeometry.coneQuotient.vertex`); scaling the vertex over
  `T` by any `a` is isomorphic to the vertex
  (`TauCeti.AlgebraicGeometry.coneQuotient.lineActionVertexIso`), and `0` contracts `[C/E]` to the
  vertex (`TauCeti.AlgebraicGeometry.coneQuotient.lineActionZeroIso`).

These are isomorphisms for each `a` separately: their compatibility with restriction and with the
unit and multiplication isomorphisms of the action is not proved here.

When `F` is finite locally free, `E` is a vector bundle; this is not needed for the construction.

The quotient stack is determined in simple cases by the theorems on action groupoids in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction`: it is `C` for a trivial
group `E`, it is a point for `E` acting on itself by translation, and it is a gerbe over `X` for `E`
acting on `C = X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.coneQuotient F A`: the quotient stack `[C/E]`.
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
open Over.addActionQuotient (point)
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj

open scoped MonObj AddMonObj CommRingObj _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

-- `D` is given in both notations so that they agree syntactically with the types of the projections
-- `relativeSpecSymmetricAlgebraPullbackFst` and `gradedRelativeSpecPullbackFst`.
local notation "𝕍(" F ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (D := AffineSchemeOver _) (relativeSpec _) (op (Functor.obj (symmetricAlgebra _) F)))

local notation "𝐒(" A ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (D := AffineSchemeOver _) (relativeSpec _)
    (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A)))

variable (F : QuasicoherentSheaf X) (A : GradedQuasicoherentAlgebra X) [AddModObj 𝕍(F) 𝐒(A)]

/-- The quotient stack `[C/E]` of a cone `C = Spec_X (⨁ₙ Aₙ)` by an action of the linear scheme
`E = 𝕍(F)`, for the fppf topology on schemes over `X`. -/
abbrev coneQuotient : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Over.addActionQuotient 𝕍(F) 𝐒(A)

namespace coneQuotient

section Vertex

variable [IsIso A.obj.toMon.one]

/-- **The vertex** `X ⟶ [C/E]`: the composite of the vertex `X ⟶ C` of the cone and the projection
`C ⟶ [C/E]`. -/
def vertex : ofPresheaf.{u + 1} (yoneda.obj (𝟙_ (Over X))) ⟶ coneQuotient F A :=
  ofPresheafMap (yoneda.map (gradedRelativeSpecVertex A)) ≫ Over.addActionQuotient.π 𝕍(F) 𝐒(A)

lemma vertex_def : vertex F A =
    ofPresheafMap (yoneda.map (gradedRelativeSpecVertex A)) ≫
      Over.addActionQuotient.π 𝕍(F) 𝐒(A) :=
  (rfl)

/-- The vertex of `[C/E]` as an object of its fibre over `T`: the image of the point
`T ⟶ X ⟶ C` through the vertex of the cone. -/
abbrev vertexObj (T : Over X) : (coneQuotient F A).obj (.mk (op T)) :=
  point (toUnit T ≫ gradedRelativeSpecVertex A)

/-- The value of the vertex `X ⟶ [C/E]` at the structure morphism of `T` is `vertexObj F A T`. -/
@[simp]
lemma vertex_app_obj (T : Over X) :
    ((vertex F A).app (.mk (op T))).toFunctor.obj ((ofPresheaf.objEquiv (op T)).symm (toUnit T)) =
      vertexObj F A T :=
  Stack.quotient.π_app_obj (Scheme.fppfTopology.over X) (actionGroupoid 𝕍(F) 𝐒(A))
    (toUnit T ≫ gradedRelativeSpecVertex A)

end Vertex

variable [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) 𝕍(F) 𝐒(A)]

/-- The action of the multiplicative monoid of the affine line on the action groupoid of `𝕍(F)` on
the cone `Spec_X (⨁ₙ Aₙ)`, by the contractions of both. It is exposed because `lineActionπIso`
uses that it acts on points by `a • t`. -/
@[expose]
def actionGroupoidLineAction :
    GroupoidObject.MonoidAction (yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X))
      (actionGroupoid 𝕍(F) 𝐒(A)) :=
  actionGroupoid.monoidAction 𝕍(F) 𝐒(A) (𝔸(PUnit.{u + 1}; X).asOver X)
    ((smulVAddDistribClass_regular_iff _ _).1
      (smulVAddDistribClass_relativeSpecSymmetricAlgebra F))

/-- **The scaling action.** The action of the multiplicative monoid of the affine line `𝔸¹_X` on the
quotient stack `[C/E]` of a cone `C = Spec_X (⨁ₙ Aₙ)` by `E = 𝕍(F)`, induced by the contractions of
`C` and `E`. It is exposed because `lineActionπIso` and the statement of
`lineActionZeroIso_hom_app` use that it is `Stack.quotient.monoidAction`. -/
@[expose]
def lineAction : Stack.MonoidAction (yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X))
    (coneQuotient F A) :=
  Stack.quotient.monoidAction _ (actionGroupoidLineAction F A)

-- `E` and `C` are given explicitly in the target. Read off from `coneQuotient F A`, they contain
-- the instances in the body of that abbreviation, and comparing the values of a morphism of stacks
-- at the two forms of `point (a • t)` is too slow.
/-- Scaling by `a` the image in `[C/E]` of a point `t` of `C` gives an object isomorphic to the
image of `a • t`. -/
def lineActionπIso {T : Over X} (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) (t : T ⟶ 𝐒(A)) :
    ((lineAction F A).smul (U := T) a).obj (point t) ≅
      point (E := 𝕍(F)) (C := 𝐒(A)) (a • t) :=
  (Stack.quotient.toObjFunctorSmulIso (Scheme.fppfTopology.over X) (actionGroupoidLineAction F A)
    (U := T) a).app ⟨t⟩

variable [IsIso A.obj.toMon.one]

/-- Scaling the vertex of `[C/E]` over `T` by `a` gives an object isomorphic to the vertex. -/
def lineActionVertexIso {T : Over X} (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) :
    ((lineAction F A).smul (U := T) a).obj (vertexObj F A T) ≅ vertexObj F A T :=
  lineActionπIso F A a _ ≪≫
    eqToIso (congrArg point (smul_toUnit_comp_gradedRelativeSpecVertex A a))

/-- The forward morphism of `lineActionVertexIso` is that of `lineActionπIso` at the vertex,
followed by the identification of `a • t` with `t` for the point `t` of `C` at the vertex. -/
@[simp]
lemma lineActionVertexIso_hom {T : Over X} (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) :
    (lineActionVertexIso F A a).hom =
      (lineActionπIso F A a (toUnit T ≫ gradedRelativeSpecVertex A)).hom ≫
        eqToHom (congrArg point (smul_toUnit_comp_gradedRelativeSpecVertex A a)) :=
  (rfl)

-- In both contraction conditions, `change` unfolds sections of representable presheaves to
-- morphisms.
private lemma zero_smulX (T : Over X) ⦃S : Over X⦄ (q : S ⟶ T) (x : S ⟶ 𝐒(A)) :
    (actionGroupoidLineAction F A).smulX
        ((yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X)).map q.op
          (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)) x =
      (actionGroupoid 𝕍(F) 𝐒(A)).X.map q.op (toUnit T ≫ gradedRelativeSpecVertex A) := by
  change (q ≫ 0) • x = q ≫ toUnit T ≫ gradedRelativeSpecVertex A
  rw [AddMonObj.comp_zero, zero_smul_eq_toUnit_comp_gradedRelativeSpecVertex, comp_toUnit_assoc]

private lemma zero_smulR (T : Over X) ⦃S : Over X⦄ (q : S ⟶ T) (r : S ⟶ 𝕍(F) ⊗ 𝐒(A)) :
    (actionGroupoidLineAction F A).smulR
        ((yonedaMonObj (𝔸(PUnit.{u + 1}; X).asOver X)).map q.op
          (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)) r =
      (actionGroupoid 𝕍(F) 𝐒(A)).e.app _
        ((actionGroupoid 𝕍(F) 𝐒(A)).X.map q.op (toUnit T ≫ gradedRelativeSpecVertex A)) := by
  change lift ((q ≫ 0) • (r ≫ fst _ _)) ((q ≫ 0) • (r ≫ snd _ _)) =
    (q ≫ toUnit T ≫ gradedRelativeSpecVertex A) ≫ lift 0 (𝟙 _)
  rw [AddMonObj.comp_zero, zero_smul_eq_toUnit_comp_gradedRelativeSpecVertex, comp_lift,
    Category.comp_id, comp_toUnit_assoc, AddMonObj.comp_zero]
  congr 1
  · rw [gradedRelativeSpecVertex_gradedSymmetricAlgebra]
    exact AddMonObj.comp_zero (M := 𝕍(F)) _
  · exact zero_smul_eq_toUnit_comp_gradedRelativeSpecVertex A _

/-- **Scaling by zero contracts to the vertex.** The endofunctor `0 • -` of the fibre of `[C/E]`
over `T` is isomorphic to the constant functor at the vertex. -/
def lineActionZeroIso (T : Over X) :
    (lineAction F A).smul (U := T) (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) ≅
      (Functor.const _).obj (vertexObj F A T) :=
  Stack.quotient.contractIso _ (actionGroupoidLineAction F A) (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    ⟨toUnit T ≫ gradedRelativeSpecVertex A⟩ (zero_smulX F A T) (zero_smulR F A T)

/-- The components of `lineActionZeroIso` are given by `Stack.quotient.contractIsoApp`, whose arrows
are identity arrows. -/
@[simp]
lemma lineActionZeroIso_hom_app (T : Over X) (B : (coneQuotient F A).obj (.mk (op T))) :
    -- the contraction conditions are tactic blocks because their proofs are private
    (lineActionZeroIso F A T).hom.app B = (Stack.quotient.contractIsoApp _
      (actionGroupoidLineAction F A) (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
      ⟨toUnit T ≫ gradedRelativeSpecVertex A⟩ (by exact zero_smulX F A T)
      (by exact zero_smulR F A T) B).hom :=
  Stack.quotient.contractIso_hom_app _ _ _ _ _ _ _

end coneQuotient

end TauCeti.AlgebraicGeometry

end
