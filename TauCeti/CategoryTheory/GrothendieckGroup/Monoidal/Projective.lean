/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Exact.Monoidal.Rigid
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.Projective.Cover

/-!
# Tensor actions on the split Grothendieck group of projectives

Tensoring with any object preserves projectives in a rigid category. A short exact
sequence tensored on either side by a projective splits because its quotient is
projective. These splittings make the actions factor through exact Grothendieck classes.

The left action is a module over the exact Grothendieck ring. The right action is a module
over its opposite ring. The two commute, and the Cartan homomorphism is equivariant for
multiplication on both sides. If every projective has finite length, a complete and
irredundant family of simple heads with chosen projective covers gives an integral basis
indexed by the covers, by Krull–Schmidt uniqueness.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Proposition 4.2.12, Definitions 6.1.6–7, and Proposition 6.1.11.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

namespace ProjectiveK0

variable {C}

private theorem of_eq_add_of_biprod_iso
    {P Q R : (isProjective C).FullSubcategory} (e : Q.obj ≅ P.obj ⊞ R.obj) :
    (SplitK0.of Q : ProjectiveK0 C) = SplitK0.of P + SplitK0.of R := by
  let i := (isProjective C).ι
  let : PreservesBinaryBiproducts i := preservesBinaryBiproducts_of_preservesBiproducts i
  exact (SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso
    (e ≪≫ (i.mapBiprod P R).symm))).trans (SplitK0.of_biprod P R)

private theorem toExactK0_comp_action
    (act : ExactK0 (ExactStructure.abelian C) →+ AddMonoid.End (ProjectiveK0 C))
    (mul : ExactK0 (ExactStructure.abelian C) →+ ExactK0 (ExactStructure.abelian C) →+
      ExactK0 (ExactStructure.abelian C))
    (h : ∀ (X : C) (P : (isProjective C).FullSubcategory),
      toExactK0 (act (ExactK0.of X) (SplitK0.of P)) =
        mul (ExactK0.of X) (toExactK0 (SplitK0.of P))) :
    act.compr₂ toExactK0 = mul.compl₂ toExactK0 :=
  ExactK0.hom_ext fun X => SplitK0.hom_ext fun P => h X P

variable [MonoidalCategory C] [RigidCategory C]

variable [MonoidalPreadditive C]

private noncomputable def leftEnd (X : C) : AddMonoid.End (ProjectiveK0 C) :=
  ProjectiveK0.map (tensorLeft X) (fun P => (P.tensorWithProjectiveLeft X).property)

private noncomputable def rightEnd (X : C) : AddMonoid.End (ProjectiveK0 C) :=
  ProjectiveK0.map (tensorRight X) (fun P => (P.tensorWithProjectiveRight X).property)

private theorem leftEnd_of (X : C) (P : (isProjective C).FullSubcategory) :
    leftEnd X (SplitK0.of P : ProjectiveK0 C) =
      SplitK0.of (P.tensorWithProjectiveLeft X) :=
  ProjectiveK0.map_of _ _ _

private theorem rightEnd_of (X : C) (P : (isProjective C).FullSubcategory) :
    rightEnd X (SplitK0.of P : ProjectiveK0 C) =
      SplitK0.of (P.tensorWithProjectiveRight X) :=
  ProjectiveK0.map_of _ _ _

private noncomputable def leftInvariant :
    ExactK0.AdditiveInvariant (ExactStructure.abelian C) (AddMonoid.End (ProjectiveK0 C)) where
  obj := leftEnd
  map_conflation S hS := by
    refine SplitK0.hom_ext fun P => ?_
    -- Evaluate the endomorphism sum on the generator before rewriting its tensor factors.
    -- Rewriting does not unfold the coercion from End to the split-group homomorphism.
    change leftEnd S.X₂ (SplitK0.of P) =
      leftEnd S.X₁ (SplitK0.of P) + leftEnd S.X₃ (SplitK0.of P)
    simp only [leftEnd_of]
    exact of_eq_add_of_biprod_iso
      (P.splitTensorRight ((ExactStructure.abelian_conflation S).mp hS)).isoBinaryBiproduct

private noncomputable def rightInvariant :
    ExactK0.AdditiveInvariant (ExactStructure.abelian C) (AddMonoid.End (ProjectiveK0 C)) where
  obj := rightEnd
  map_conflation S hS := by
    refine SplitK0.hom_ext fun P => ?_
    -- Evaluate the endomorphism sum on the generator before rewriting its tensor factors.
    -- Rewriting does not unfold the coercion from End to the split-group homomorphism.
    change rightEnd S.X₂ (SplitK0.of P) =
      rightEnd S.X₁ (SplitK0.of P) + rightEnd S.X₃ (SplitK0.of P)
    simp only [rightEnd_of]
    exact of_eq_add_of_biprod_iso
      (P.splitTensorLeft ((ExactStructure.abelian_conflation S).mp hS)).isoBinaryBiproduct

/-- Tensoring on the left induces a ring action on the split projective group. -/
noncomputable def leftRepresentation :
    ExactK0 (ExactStructure.abelian C) →+* AddMonoid.End (ProjectiveK0 C) :=
  ExactK0.liftRingHom leftInvariant
    (SplitK0.hom_ext fun P => by
      -- The identity of End is hidden behind its homomorphism coercion at the
      -- simplifier's transparency level. Evaluate it before rewriting tensor classes.
      change leftEnd (𝟙_ C) (SplitK0.of P) = SplitK0.of P
      simp only [leftEnd_of]
      exact SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso (λ_ P.obj)))
    (fun X Y => SplitK0.hom_ext fun P => by
      -- Unfold endomorphism composition before using the generator equations.
      -- Their rewrite patterns match applications, which the product hides.
      change leftEnd (X ⊗ Y) (SplitK0.of P) =
        leftEnd X (leftEnd Y (SplitK0.of P))
      simp only [leftEnd_of]
      exact SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso (α_ X Y P.obj)))

private noncomputable def rightOpInvariant :
    ExactK0.AdditiveInvariant (ExactStructure.abelian C) (AddMonoid.End (ProjectiveK0 C))ᵐᵒᵖ where
  obj X := MulOpposite.op (rightEnd X)
  map_conflation S hS := congrArg MulOpposite.op (rightInvariant.map_conflation (S := S) hS)

private noncomputable def rightAntiRepresentation :
    ExactK0 (ExactStructure.abelian C) →+* (AddMonoid.End (ProjectiveK0 C))ᵐᵒᵖ :=
  ExactK0.liftRingHom rightOpInvariant
    (congrArg MulOpposite.op (SplitK0.hom_ext fun P => by
      -- The identity of End is hidden behind its homomorphism coercion at the
      -- simplifier's transparency level. Evaluate it before rewriting tensor classes.
      change rightEnd (𝟙_ C) (SplitK0.of P) = SplitK0.of P
      simp only [rightEnd_of]
      exact SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso (ρ_ P.obj))))
    (fun X Y => congrArg MulOpposite.op (SplitK0.hom_ext fun P => by
      -- Unfold endomorphism composition before using the generator equations.
      -- Their rewrite patterns match applications, which the product hides.
      change rightEnd (X ⊗ Y) (SplitK0.of P) =
        rightEnd Y (rightEnd X (SplitK0.of P))
      simp only [rightEnd_of]
      exact SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso (α_ P.obj X Y).symm)))

/-- Tensoring on the right induces a ring action of the opposite exact Grothendieck ring. -/
noncomputable def rightRepresentation :
    (ExactK0 (ExactStructure.abelian C))ᵐᵒᵖ →+* AddMonoid.End (ProjectiveK0 C) :=
  (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op rightAntiRepresentation)

/-- The left tensor action on the split Grothendieck group of projectives. -/
noncomputable instance leftModule :
    Module (ExactK0 (ExactStructure.abelian C)) (ProjectiveK0 C) :=
  Module.compHom _ leftRepresentation

/-- The right tensor action, expressed as a left module over the opposite ring. -/
noncomputable instance rightModule :
    Module (ExactK0 (ExactStructure.abelian C))ᵐᵒᵖ (ProjectiveK0 C) :=
  Module.compHom _ rightRepresentation

/-- Applying the left tensor representation is the left scalar action. -/
@[simp]
theorem leftRepresentation_apply (a : ExactK0 (ExactStructure.abelian C)) (p : ProjectiveK0 C) :
    leftRepresentation a p = a • p := by
  rfl

/-- Applying the right tensor representation is the opposite-ring scalar action. -/
@[simp]
theorem rightRepresentation_apply
    (a : (ExactK0 (ExactStructure.abelian C))ᵐᵒᵖ) (p : ProjectiveK0 C) :
    rightRepresentation a p = a • p := by
  rfl

private theorem leftRepresentation_of (X : C) :
    leftRepresentation (ExactK0.of X) = leftEnd X :=
  ExactK0.liftRingHom_of _ _ _ X

private theorem rightRepresentation_op_of (X : C) :
    rightRepresentation (MulOpposite.op (ExactK0.of X)) = rightEnd X := by
  have h : rightAntiRepresentation (ExactK0.of X) = MulOpposite.op (rightEnd X) :=
    ExactK0.liftRingHom_of _ _ _ X
  exact congrArg MulOpposite.unop h

/-- The left tensor action on projective object classes. -/
@[simp]
theorem of_smul_of (X : C) (P : (isProjective C).FullSubcategory) :
    (ExactK0.of X : ExactK0 (ExactStructure.abelian C)) •
      (SplitK0.of P : ProjectiveK0 C) = SplitK0.of (P.tensorWithProjectiveLeft X) := by
  rw [← leftRepresentation_apply, leftRepresentation_of, leftEnd_of]

/-- The right tensor action on projective object classes. -/
@[simp]
theorem op_of_smul_of (X : C) (P : (isProjective C).FullSubcategory) :
    MulOpposite.op (ExactK0.of X : ExactK0 (ExactStructure.abelian C)) •
      (SplitK0.of P : ProjectiveK0 C) = SplitK0.of (P.tensorWithProjectiveRight X) := by
  rw [← rightRepresentation_apply, rightRepresentation_op_of, rightEnd_of]

private theorem leftActionAdd_apply (a : ExactK0 (ExactStructure.abelian C)) (p : ProjectiveK0 C) :
    leftRepresentation.toAddMonoidHom a p = a • p :=
  leftRepresentation_apply _ _

private noncomputable def rightActionAdd :
    ExactK0 (ExactStructure.abelian C) →+ AddMonoid.End (ProjectiveK0 C) :=
  rightRepresentation.toAddMonoidHom.comp MulOpposite.opAddEquiv.toAddMonoidHom

private theorem rightActionAdd_apply (a : ExactK0 (ExactStructure.abelian C)) (p : ProjectiveK0 C) :
    rightActionAdd a p = MulOpposite.op a • p :=
  rightRepresentation_apply _ _

/-- Tensoring on opposite sides gives commuting actions on projective classes. -/
instance commuteActions :
    SMulCommClass (ExactK0 (ExactStructure.abelian C))
      (ExactK0 (ExactStructure.abelian C))ᵐᵒᵖ (ProjectiveK0 C) where
  smul_comm a b p := by
    let m : AddMonoid.End (ProjectiveK0 C) →+ _ →+ _ := AddMonoidHom.mul
    have h : (m.compl₂ rightActionAdd).comp leftRepresentation.toAddMonoidHom =
        (m.flip.compl₂ rightActionAdd).comp leftRepresentation.toAddMonoidHom := by
      refine ExactK0.hom_ext fun X => ExactK0.hom_ext fun Y => SplitK0.hom_ext fun P => ?_
      -- The biadditive maps have values in End. Expose pointwise composition,
      -- since their application lemmas leave the endomorphism coercion folded.
      change leftRepresentation (ExactK0.of X)
        (rightRepresentation (MulOpposite.op (ExactK0.of Y)) (SplitK0.of P)) =
        rightRepresentation (MulOpposite.op (ExactK0.of Y))
          (leftRepresentation (ExactK0.of X) (SplitK0.of P))
      simp only [leftRepresentation_of, rightRepresentation_op_of, rightEnd_of, leftEnd_of]
      exact SplitK0.of_congr ((isProjective C).fullyFaithfulι.preimageIso (α_ X P.obj Y).symm)
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b.unop) p

/-- The Cartan homomorphism takes the left tensor action to left multiplication. -/
@[simp]
theorem toExactK0_smul (a : ExactK0 (ExactStructure.abelian C)) (p : ProjectiveK0 C) :
    toExactK0 (a • p) = a * toExactK0 p := by
  have h := toExactK0_comp_action leftRepresentation.toAddMonoidHom
    (ExactK0.mulHom (ExactStructure.abelian C))
    (fun X P => by
      simp only [leftActionAdd_apply, of_smul_of,
        ← ExactK0.mul_def, ObjectProperty.FullSubcategory.toExactK0_of, ExactK0.of_mul_of])
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) p

/-- The Cartan homomorphism takes the right tensor action to right multiplication. -/
@[simp]
theorem toExactK0_op_smul (a : (ExactK0 (ExactStructure.abelian C))ᵐᵒᵖ) (p : ProjectiveK0 C) :
    toExactK0 (a • p) = toExactK0 p * a.unop := by
  have h := toExactK0_comp_action rightActionAdd (ExactK0.mulHom (ExactStructure.abelian C)).flip
    (fun X P => by
      simp only [rightActionAdd_apply, op_of_smul_of, AddMonoidHom.flip_apply,
        ← ExactK0.mul_def, ObjectProperty.FullSubcategory.toExactK0_of, ExactK0.of_mul_of])
  exact DFunLike.congr_fun (DFunLike.congr_fun h a.unop) p

end ProjectiveK0

end TauCeti
