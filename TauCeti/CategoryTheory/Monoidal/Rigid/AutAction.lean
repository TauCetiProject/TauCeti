/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Rescaling right duals by monoidal automorphisms of the identity functor

Let `u` be a monoidal natural automorphism of the identity functor of a monoidal category `C`, and
let `R` be a choice of right duals in `C`. Replacing the coevaluation `η` of each object `X` by
`η ≫ u_X ▷ Xᘁ` and its evaluation `ε` by `Xᘁ ◁ u_X⁻¹ ≫ ε` gives another choice of right duals
`u • R`, with the same dual objects. This is an action of the group `Aut_⊗(𝟭_C)` of monoidal
automorphisms of the identity functor on the choices of right duals. If `C` and its tensor product
are linear over a semiring (`CategoryTheory.MonoidalLinear`) and `u_X` is an invertible scalar `c`,
the pairing of `X` is rescaled by `c`, as in `CategoryTheory.ExactPairing.rescale`.

Since `u` is natural, `R` and `u • R` have the same mates; since it is monoidal, they have the same
comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. So `u • R` has the same right dual functor as `R`, together with
its tensor structure. The canonical comparison between the two choices, which intertwines the
evaluations and the coevaluations, is the mate of `u` and not the identity.

## Main declarations

* `CategoryTheory.RightRigidCategory.instMulActionAut`: the action, computed by
  `CategoryTheory.RightRigidCategory.smul_coevaluation` and
  `CategoryTheory.RightRigidCategory.smul_evaluation`;
* `CategoryTheory.RightRigidCategory.rightMate_smul`: mates do not change if both choices of right
  duals are rescaled by the same automorphism;
* `CategoryTheory.RightRigidCategory.rightDualIso_smul_tensor`: the comparisons of the dual of a
  tensor product with the tensor product of the duals do not change;
* `CategoryTheory.RightRigidCategory.rightDualIso_smul_hom`: the comparison between the right duals
  of `X` in `R` and `u • R` is the mate of `u_X`.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing LaxMonoidalFunctor TauCeti

universe v u

namespace CategoryTheory.RightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal automorphism `u` of the identity functor acts on a choice of right duals by keeping
the dual objects, and replacing each coevaluation `η` by `η ≫ u_X ▷ Xᘁ` and each evaluation `ε` by
`Xᘁ ◁ u_X⁻¹ ≫ ε`. -/
instance instSMulAut : SMul (Aut (LaxMonoidalFunctor.of (𝟭 C))) (RightRigidCategory C) where
  smul u R :=
    { rightDual X :=
        { rightDual := (R.rightDual X).rightDual
          exact := @exactPairingCongrLeft C _ _ X X _ (R.rightDual X).exact
            (autIdApp u X).symm } }

variable (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (R S : RightRigidCategory C)

/-- Rescaling does not change the dual objects. -/
@[simp]
theorem smul_rightDual (X : C) :
    ((u • R).rightDual X).rightDual = (R.rightDual X).rightDual :=
  rfl

/-- The chosen pairing of `X` in `u • R` is that of `R`, transported along `u_X⁻¹`. -/
theorem smul_exact (X : C) :
    ((u • R).rightDual X).exact = @exactPairingCongrLeft C _ _ X X _ (R.rightDual X).exact
      (autIdApp u X).symm :=
  rfl

/-- The coevaluation of `X` in `u • R` is that of `R`, followed by `u_X`. -/
theorem smul_coevaluation (X : C) :
    ((u • R).rightDual X).exact.coevaluation =
      (R.rightDual X).exact.coevaluation ≫ (autIdApp u X).hom ▷ (R.rightDual X).rightDual :=
  rfl

/-- The evaluation of `X` in `u • R` is that of `R`, preceded by `u_X⁻¹`. -/
theorem smul_evaluation (X : C) :
    ((u • R).rightDual X).exact.evaluation =
      (R.rightDual X).rightDual ◁ (autIdApp u X).inv ≫ (R.rightDual X).exact.evaluation :=
  rfl

/-- The monoidal automorphisms of the identity functor act on the choices of right duals. -/
instance instMulActionAut :
    MulAction (Aut (LaxMonoidalFunctor.of (𝟭 C))) (RightRigidCategory C) where
  one_smul R := by
    obtain ⟨r⟩ := R
    refine congrArg (@RightRigidCategory.mk C _ _) (funext fun X ↦ ?_)
    refine congrArg (@HasRightDual.mk C _ _ X _) (ext_of_coevaluation_eq _ _ ?_)
    rw [exactPairingCongrLeft_coevaluation]
    simp
  mul_smul u v R := by
    refine congrArg (@RightRigidCategory.mk C _ _) (funext fun X ↦ ?_)
    refine congrArg (@HasRightDual.mk C _ _ X _) (ext_of_coevaluation_eq _ _ ?_)
    refine (smul_coevaluation (u * v) R X).trans (.trans ?_ (smul_coevaluation u (v • R) X).symm)
    rw [smul_coevaluation v R X, autIdApp_mul, Iso.trans_hom, comp_whiskerRight, Category.assoc]
    -- The two sides differ only in the dual object, that of `v • R` or that of `R`.
    rfl

/-- Rescaling the right duals of the source and the target by the same monoidal automorphism of the
identity functor does not change the mate of an arrow. -/
@[simp]
theorem rightMate_smul {X Y : C} (f : X ⟶ Y) :
    rightMate ((u • R).rightDual X).exact ((u • S).rightDual Y).exact f =
      rightMate (R.rightDual X).exact (S.rightDual Y).exact f := by
  rw [smul_exact, smul_exact, rightMate_exactPairingCongrLeft_left,
    rightMate_exactPairingCongrLeft_right]
  simp [autIdApp_inv_naturality]

/-- Rescaling two choices of right duals by the same monoidal automorphism of the identity functor
does not change the comparisons between them. -/
@[simp]
theorem rightDualIso_smul (X : C) :
    rightDualIso ((u • R).rightDual X).exact ((u • S).rightDual X).exact =
      rightDualIso (R.rightDual X).exact (S.rightDual X).exact := by
  ext
  rw [rightDualIso_hom, rightDualIso_hom]
  exact rightMate_smul u S R (𝟙 X)

/-- The canonical comparison from the right dual of `X` in `R` to that in `u • R` is the mate of the
component of `u`. -/
theorem rightDualIso_smul_hom (X : C) :
    (rightDualIso (R.rightDual X).exact ((u • R).rightDual X).exact).hom =
      rightMate (R.rightDual X).exact (R.rightDual X).exact (autIdApp u X).hom := by
  rw [rightDualIso_hom, smul_exact, rightMate_exactPairingCongrLeft_left]
  simp

/-- Rescaling by a monoidal automorphism of the identity functor does not change the comparison of
the right dual of a tensor product with the tensor product of the right duals. -/
@[simp]
theorem rightDualIso_smul_tensor (X Y : C) :
    rightDualIso ((u • R).rightDual (X ⊗ Y)).exact (@ExactPairing.tensor C _ _ X Y _ _
        ((u • R).rightDual X).exact ((u • R).rightDual Y).exact) =
      rightDualIso (R.rightDual (X ⊗ Y)).exact
        (@ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact) := by
  rw [← rightDualIso_trans _ (R.rightDual (X ⊗ Y)).exact,
    ← rightDualIso_trans (R.rightDual (X ⊗ Y)).exact
      (@ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact)
      (@ExactPairing.tensor C _ _ X Y _ _ ((u • R).rightDual X).exact
        ((u • R).rightDual Y).exact), rightDualIso_tensor]
  ext
  have h := rightDualIso_hom_comp_rightMate (R.rightDual (X ⊗ Y)).exact
    (@ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact)
    (R.rightDual (X ⊗ Y)).exact
    (@ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact)
    (autIdApp u (X ⊗ Y)).hom
  rw [← rightDualIso_smul_hom] at h
  simp only [autIdApp_tensor, tensorIso_hom, rightMate_tensorHom, ← rightDualIso_smul_hom] at h
  rw [Iso.trans_hom, Iso.trans_hom, tensorIso_hom, h, rightDualIso_hom, ← rightDualIso_inv,
    Iso.inv_hom_id_assoc]

end CategoryTheory.RightRigidCategory
