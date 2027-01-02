/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.AutAction
public import TauCeti.CategoryTheory.Monoidal.Rigid.Comparison

/-!
# Unitary equivalence and rescaling of unitary dual functors

Let `C` be a dagger monoidal category. Two choices `R` and `S` of right duals in `C` have a
canonical comparison `T_X` from the right dual of `X` in `R` to that in `S`, the only arrow which
intertwines the evaluations, or the coevaluations. This file studies when the `T_X` are unitary,
which is the relation `CategoryTheory.RightRigidCategory.IsUnitarilyEquivalent`. It says that the
canonical monoidal isomorphism between the two right dual functors has unitary components.

The monoidal automorphisms `u` of the identity functor act on the choices of right duals, by
composing the coevaluation of `X` with `u_X` and the evaluation with `u_X⁻¹`. The action preserves
unitary dual functors, because it changes neither the mates nor the tensor comparisons. It replaces
the closure of an endomorphism `f` of `X` with the coevaluation and its dagger by that of
`u_X ≫ f ≫ u_X†`, and the closure with the evaluation and its dagger by that of
`(u_X⁻¹)† ≫ f ≫ u_X⁻¹`. So if `C` is linear over `ℂ`, with a conjugate linear dagger and a bilinear
tensor product (`CategoryTheory.MonoidalLinear ℂ C`), then on an object on which `u` is a positive
scalar `c` the right dimension is multiplied by `c ^ 2` and the left dimension by `c ^ (-2)`.

Conversely, for unitary dual functors `R` and `S` the endomorphisms `T_X ≫ T_X†` of the right duals
of `R` are the mates of the components of a monoidal automorphism `h` of the identity functor, and
`u • R` is unitarily equivalent to `S` exactly when `u_X† ≫ u_X = h_X` for every `X`. Hence the
equivalence classes of unitary dual functors are found by solving this equation, which in a
C*-category has exactly one positive solution.

## Main declarations

* `CategoryTheory.RightRigidCategory.IsUnitarilyEquivalent`: unitary equivalence, with
  `CategoryTheory.RightRigidCategory.isUnitarilyEquivalent_iff_rightDualFunctorIso`;
* `CategoryTheory.RightRigidCategory.isUnitaryDualFunctor_smul`: rescaling preserves unitary dual
  functors;
* `CategoryTheory.RightRigidCategory.smul_coevaluation_closure`,
  `CategoryTheory.RightRigidCategory.smul_evaluation_closure`: the closures of endomorphisms for the
  rescaled pairings;
* `CategoryTheory.RightRigidCategory.exists_aut_rightMate_eq`: the automorphism `h` comparing two
  unitary dual functors;
* `CategoryTheory.RightRigidCategory.smul_isUnitarilyEquivalent_iff`: the criterion for `u • R` to
  be unitarily equivalent to `S`, and its special case
  `CategoryTheory.RightRigidCategory.smul_isUnitarilyEquivalent_self_iff`;
* `TauCeti.UnitaryDualFunctor`, `TauCeti.UnitaryDualFunctorClass`: the unitary dual functors of `C`
  and their classes up to unitary equivalence, with the action of the monoidal automorphisms of the
  identity functor on both.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), §3.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing LaxMonoidalFunctor TauCeti

universe v u

namespace CategoryTheory.RightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- Two choices of right duals in a dagger category are *unitarily equivalent* when the canonical
comparisons between their dual objects, which intertwine the evaluations and the coevaluations, are
unitary. -/
def IsUnitarilyEquivalent (R S : RightRigidCategory C) : Prop :=
  ∀ X : C, IsUnitary (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom

variable {R S T : RightRigidCategory C}

/-- Unitary equivalence, stated for the comparisons of the dual objects. -/
theorem isUnitarilyEquivalent_iff : R.IsUnitarilyEquivalent S ↔
    ∀ X : C, IsUnitary (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom :=
  Iff.rfl

namespace IsUnitarilyEquivalent

/-- Every choice of right duals is unitarily equivalent to itself. -/
@[refl]
protected theorem refl (R : RightRigidCategory C) : R.IsUnitarilyEquivalent R := fun X ↦ by
  rw [rightDualIso_id]
  exact IsUnitary.id _

/-- Unitary equivalence of choices of right duals is symmetric. -/
@[symm]
protected theorem symm (h : R.IsUnitarilyEquivalent S) : S.IsUnitarilyEquivalent R := fun X ↦ by
  rw [rightDualIso_hom, ← rightDualIso_inv, ← Iso.dagger_hom_eq_inv_of_isUnitary _ (h X)]
  exact (h X).dagger

/-- Unitary equivalence of choices of right duals is transitive. -/
@[trans]
protected theorem trans (h : R.IsUnitarilyEquivalent S) (h' : S.IsUnitarilyEquivalent T) :
    R.IsUnitarilyEquivalent T := fun X ↦ by
  rw [← rightDualIso_trans _ (S.rightDual X).exact, Iso.trans_hom]
  exact (h X).comp (h' X)

/-- Rescaling by a monoidal automorphism of the identity functor preserves unitary equivalence. -/
protected theorem smul (h : R.IsUnitarilyEquivalent S) (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    (u • R).IsUnitarilyEquivalent (u • S) := fun X ↦ by
  rw [rightDualIso_smul]
  exact h X

end IsUnitarilyEquivalent

/-- Two choices of right duals are unitarily equivalent exactly when the canonical monoidal
isomorphism between their right dual functors has unitary components. The components are read back
in `C` because the right dual functors take values in the monoidal opposite of the opposite
category. -/
theorem isUnitarilyEquivalent_iff_rightDualFunctorIso : R.IsUnitarilyEquivalent S ↔
    ∀ X : C, IsUnitary ((R.rightDualFunctorIso S).hom.app X).unmop.unop := by
  refine ⟨fun h X ↦ ?_, fun h ↦ IsUnitarilyEquivalent.symm fun X ↦ ?_⟩
  · rw [rightDualFunctorIso_hom_app]
    exact h.symm X
  · have := h X
    rwa [rightDualFunctorIso_hom_app] at this

section DaggerDual

/-- If taking mates with respect to `R` commutes with the dagger, then so does `rightMate` for the
chosen pairings of `R`. -/
theorem dagger_rightMate (hR : @IsDaggerDualFunctor C _ _ _ R) {X Y : C} (f : X ⟶ Y) :
    dagger (rightMate (R.rightDual X).exact (R.rightDual Y).exact f) =
      rightMate (R.rightDual Y).exact (R.rightDual X).exact (dagger f) := by
  rw [← rightAdjointMate_eq_rightMate, ← rightAdjointMate_eq_rightMate, dagger_rightAdjointMate]

/-- If taking mates with respect to `R` commutes with the dagger, then so does taking mates with
respect to the rescaled choice `u • R`. -/
theorem isDaggerDualFunctor_smul (hR : @IsDaggerDualFunctor C _ _ _ R)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) : @IsDaggerDualFunctor C _ _ _ (u • R) :=
  letI := u • R
  { dagger_rightAdjointMate f := by
      rw [rightAdjointMate_eq_rightMate, rightAdjointMate_eq_rightMate]
      exact (congrArg dagger (rightMate_smul u R R f)).trans
        ((dagger_rightMate hR f).trans (rightMate_smul u R R (dagger f)).symm) }

/-- If the right duals of `R` form a unitary dual functor, then so do those of `u • R`, for every
monoidal automorphism `u` of the identity functor. -/
theorem isUnitaryDualFunctor_smul (hR : @IsUnitaryDualFunctor C _ _ _ R)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) : @IsUnitaryDualFunctor C _ _ _ (u • R) :=
  letI := u • R
  { isDaggerDualFunctor_smul hR.toIsDaggerDualFunctor u with
    isUnitary_rightDualTensorIso_hom X Y := by
      rw [rightDualTensorIso, rightDualIso_smul_tensor]
      exact hR.isUnitary_rightDualTensorIso_hom X Y }

/-- Let taking mates with respect to `R` commute with the dagger. The rescaled choice `u • R` is
unitarily equivalent to `S` exactly when the mate of `dagger u_X ≫ u_X` is `T_X ≫ dagger T_X`, for
the comparison `T_X` from the right dual of `X` in `R` to that in `S`. -/
theorem smul_isUnitarilyEquivalent_iff (hR : @IsDaggerDualFunctor C _ _ _ R)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) : (u • R).IsUnitarilyEquivalent S ↔
      ∀ X : C, rightMate (R.rightDual X).exact (R.rightDual X).exact
          (dagger (autIdApp u X).hom ≫ (autIdApp u X).hom) =
        (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom ≫
          dagger (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom := by
  refine forall_congr' fun X ↦ ?_
  let A := rightDualIso (R.rightDual X).exact ((u • R).rightDual X).exact
  let B := rightDualIso ((u • R).rightDual X).exact (S.rightDual X).exact
  have hA : A.hom = rightMate (R.rightDual X).exact (R.rightDual X).exact (autIdApp u X).hom :=
    rightDualIso_smul_hom u R X
  have hT : rightDualIso (R.rightDual X).exact (S.rightDual X).exact = A ≪≫ B :=
    (rightDualIso_trans _ _ _).symm
  rw [comp_rightMate (pY := (R.rightDual X).exact), ← dagger_rightMate hR, ← hA, hT]
  have hB : IsUnitary B.hom ↔ B.hom ≫ dagger B.hom = 𝟙 _ := by
    rw [Iso.isUnitary_hom_iff, ← cancel_epi B.hom, Iso.hom_inv_id]
  refine hB.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Iso.trans_hom, dagger_comp, Category.assoc, reassoc_of% h]
  · rw [Iso.trans_hom, dagger_comp, Category.assoc, cancel_epi, ← Category.assoc] at h
    exact (cancel_mono (dagger A.hom)).1 (h.symm.trans (Category.id_comp _).symm)

/-- If taking mates with respect to `R` commutes with the dagger, then `u • R` is unitarily
equivalent to `R` exactly when the components of `u` are unitary. -/
theorem smul_isUnitarilyEquivalent_self_iff (hR : @IsDaggerDualFunctor C _ _ _ R)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    (u • R).IsUnitarilyEquivalent R ↔ ∀ X : C, IsUnitary (autIdApp u X).hom := by
  rw [smul_isUnitarilyEquivalent_iff hR]
  refine forall_congr' fun X ↦ ?_
  rw [rightDualIso_id, Iso.refl_hom, dagger_id, Category.comp_id,
    ← rightMate_id (R.rightDual X).exact, (rightMate_injective _ _).eq_iff, isUnitary_iff,
    ← autIdApp_hom_naturality]
  exact (and_self_iff).symm

end DaggerDual

section Closure

variable [DaggerMonoidalCategory C] (R : RightRigidCategory C)
  (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) {X : C} (f : X ⟶ X)

/-- Closing an endomorphism `f` of `X` with the coevaluation of `u • R` and its dagger is closing
`u_X ≫ f ≫ dagger u_X` with the coevaluation of `R` and its dagger. -/
theorem smul_coevaluation_closure :
    ((u • R).rightDual X).exact.coevaluation ≫ f ▷ ((u • R).rightDual X).rightDual ≫
        dagger ((u • R).rightDual X).exact.coevaluation =
      (R.rightDual X).exact.coevaluation ≫
        ((autIdApp u X).hom ≫ f ≫ dagger (autIdApp u X).hom) ▷ (R.rightDual X).rightDual ≫
          dagger (R.rightDual X).exact.coevaluation := by
  rw [smul_coevaluation, dagger_comp, dagger_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  -- The two sides differ only in the dual object, that of `u • R` or that of `R`.
  rfl

/-- Closing an endomorphism `f` of `X` with the evaluation of `u • R` and its dagger is closing
`dagger u_X⁻¹ ≫ f ≫ u_X⁻¹` with the evaluation of `R` and its dagger. -/
theorem smul_evaluation_closure :
    dagger ((u • R).rightDual X).exact.evaluation ≫ ((u • R).rightDual X).rightDual ◁ f ≫
        ((u • R).rightDual X).exact.evaluation =
      dagger (R.rightDual X).exact.evaluation ≫
        (R.rightDual X).rightDual ◁ (dagger (autIdApp u X).inv ≫ f ≫ (autIdApp u X).inv) ≫
          (R.rightDual X).exact.evaluation := by
  rw [smul_evaluation, dagger_comp, dagger_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  -- The two sides differ only in the dual object, that of `u • R` or that of `R`.
  rfl

end Closure

section Comparison

/-- The comparison `T_X` from the right dual of `X` in `R` to that in `S`. -/
private def comparison (R S : RightRigidCategory C) (X : C) :
    (R.rightDual X).rightDual ≅ (S.rightDual X).rightDual :=
  rightDualIso (R.rightDual X).exact (S.rightDual X).exact

/-- The automorphism of `X` whose mate with respect to `R` is `T_X ≫ dagger T_X`. -/
private def modulus (R S : RightRigidCategory C) (X : C) : X ≅ X where
  hom := leftMate (R.rightDual X).exact (R.rightDual X).exact
    ((comparison R S X).hom ≫ dagger (comparison R S X).hom)
  inv := leftMate (R.rightDual X).exact (R.rightDual X).exact
    (dagger (comparison R S X).inv ≫ (comparison R S X).inv)
  hom_inv_id := by
    rw [← comp_leftMate, Category.assoc, Iso.inv_hom_id_assoc, ← dagger_comp, Iso.hom_inv_id,
      dagger_id, leftMate_id]
  inv_hom_id := by
    rw [← comp_leftMate, Category.assoc, ← Category.assoc (dagger _), ← dagger_comp,
      Iso.inv_hom_id, dagger_id, Category.id_comp, Iso.hom_inv_id, leftMate_id]

private theorem rightMate_modulus (R S : RightRigidCategory C) (X : C) :
    rightMate (R.rightDual X).exact (R.rightDual X).exact (modulus R S X).hom =
      (comparison R S X).hom ≫ dagger (comparison R S X).hom :=
  rightMate_leftMate _ _ _

/-- The comparisons intertwine the mates for `R` and for `S`. Both commute with the dagger, so the
automorphisms `modulus R S X` are natural in `X`. -/
private theorem modulus_naturality (hR : @IsDaggerDualFunctor C _ _ _ R)
    (hS : @IsDaggerDualFunctor C _ _ _ S) {X Y : C} (f : X ⟶ Y) :
    f ≫ (modulus R S Y).hom = (modulus R S X).hom ≫ f := by
  have hT {X Y : C} (f : X ⟶ Y) : (comparison R S Y).hom ≫
      rightMate (S.rightDual X).exact (S.rightDual Y).exact f =
        rightMate (R.rightDual X).exact (R.rightDual Y).exact f ≫ (comparison R S X).hom :=
    rightDualIso_hom_comp_rightMate _ _ _ _ f
  have hT' : dagger (comparison R S Y).hom ≫
      rightMate (R.rightDual X).exact (R.rightDual Y).exact f =
        rightMate (S.rightDual X).exact (S.rightDual Y).exact f ≫
          dagger (comparison R S X).hom := by
    have := congrArg dagger (hT (dagger f))
    rw [dagger_comp, dagger_comp, dagger_rightMate hR, dagger_rightMate hS, dagger_dagger] at this
    exact this.symm
  refine rightMate_injective (R.rightDual X).exact (R.rightDual Y).exact ?_
  rw [comp_rightMate (pY := (R.rightDual Y).exact), comp_rightMate (pY := (R.rightDual X).exact),
    rightMate_modulus R S, rightMate_modulus R S, Category.assoc, hT', reassoc_of% (hT f)]

/-- The tensor comparisons of `R` and `S` are unitary, so the automorphisms `modulus R S X` are
compatible with tensor products. -/
private theorem modulus_tensor [DaggerMonoidalCategory C] (hR : @IsUnitaryDualFunctor C _ _ _ R)
    (hS : @IsUnitaryDualFunctor C _ _ _ S) (X Y : C) :
    (modulus R S (X ⊗ Y)).hom = (modulus R S X).hom ⊗ₘ (modulus R S Y).hom := by
  let P := @ExactPairing.tensor C _ _ X Y _ _ (R.rightDual X).exact (R.rightDual Y).exact
  let Q := @ExactPairing.tensor C _ _ X Y _ _ (S.rightDual X).exact (S.rightDual Y).exact
  let J := rightDualIso (R.rightDual (X ⊗ Y)).exact P
  let K := rightDualIso (S.rightDual (X ⊗ Y)).exact Q
  have hJ : dagger J.hom = J.inv :=
    J.dagger_hom_eq_inv_of_isUnitary (hR.isUnitary_rightDualTensorIso_hom X Y)
  have hK : dagger K.inv = K.hom := by
    rw [← K.dagger_hom_eq_inv_of_isUnitary (hS.isUnitary_rightDualTensorIso_hom X Y),
      dagger_dagger]
  have hT : (comparison R S (X ⊗ Y)).hom =
      J.hom ≫ ((comparison R S Y).hom ⊗ₘ (comparison R S X).hom) ≫ K.inv := by
    have h : comparison R S (X ⊗ Y) =
        J ≪≫ rightDualIso P Q ≪≫ rightDualIso Q (S.rightDual (X ⊗ Y)).exact := by
      rw [rightDualIso_trans, rightDualIso_trans, comparison]
    rw [h, rightDualIso_tensor, Iso.trans_hom, Iso.trans_hom, tensorIso_hom, rightDualIso_hom Q,
      ← rightDualIso_inv, comparison, comparison]
  have hmate : J.hom ≫ rightMate P P ((modulus R S X).hom ⊗ₘ (modulus R S Y).hom) =
      rightMate (R.rightDual (X ⊗ Y)).exact (R.rightDual (X ⊗ Y)).exact
        ((modulus R S X).hom ⊗ₘ (modulus R S Y).hom) ≫ J.hom :=
    rightDualIso_hom_comp_rightMate _ _ _ _ _
  rw [rightMate_tensorHom, rightMate_modulus R S, rightMate_modulus R S] at hmate
  refine rightMate_injective (R.rightDual (X ⊗ Y)).exact (R.rightDual (X ⊗ Y)).exact
    ((cancel_mono J.hom).1 ?_)
  rw [← hmate, rightMate_modulus R S, hT]
  simp [hJ, hK]

/-- **The comparison of two unitary dual functors.** For two choices `R` and `S` of right duals
which form unitary dual functors, let `T_X` be the comparison from the right dual of `X` in `R` to
that in `S`. There is a monoidal automorphism `h` of the identity functor whose components have
mates `T_X ≫ dagger T_X` with respect to `R`. -/
theorem exists_aut_rightMate_eq [DaggerMonoidalCategory C] (hR : @IsUnitaryDualFunctor C _ _ _ R)
    (hS : @IsUnitaryDualFunctor C _ _ _ S) :
    ∃ h : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∀ X : C,
      rightMate (R.rightDual X).exact (R.rightDual X).exact (autIdApp h X).hom =
        (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom ≫
          dagger (rightDualIso (R.rightDual X).exact (S.rightDual X).exact).hom := by
  let α : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents (modulus R S)
    fun f ↦ modulus_naturality hR.toIsDaggerDualFunctor hS.toIsDaggerDualFunctor f
  have hα : NatTrans.IsMonoidal α.hom := .of_tensor _ fun X Y ↦
    -- The tensor comparisons of `𝟭 C` are identities by definition.
    (Category.id_comp _).trans ((modulus_tensor hR hS X Y).trans (Category.comp_id _).symm)
  refine ⟨autOfIsMonoidal (.of α) hα, fun X ↦ ?_⟩
  rw [autIdApp_autOfIsMonoidal]
  exact rightMate_modulus R S X

end Comparison

end CategoryTheory.RightRigidCategory

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- A unitary dual functor on a dagger monoidal category `C`: a choice of a right dual for every
object, with its evaluation and its coevaluation, which satisfies `TauCeti.IsUnitaryDualFunctor`. -/
@[ext]
structure UnitaryDualFunctor where
  /-- The chosen right duals. -/
  rightDuals : RightRigidCategory C
  /-- The chosen right duals form a unitary dual functor. -/
  isUnitaryDualFunctor : @IsUnitaryDualFunctor C _ _ _ rightDuals

namespace UnitaryDualFunctor

variable {C}

/-- The monoidal automorphisms of the identity functor act on the unitary dual functors by rescaling
the chosen pairings. -/
instance : SMul (Aut (LaxMonoidalFunctor.of (𝟭 C))) (UnitaryDualFunctor C) where
  smul u R := ⟨u • R.rightDuals, R.rightDuals.isUnitaryDualFunctor_smul R.isUnitaryDualFunctor u⟩

/-- The right duals of `u • R` are those of `R`, rescaled by `u`. -/
@[simp]
theorem smul_rightDuals (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (R : UnitaryDualFunctor C) :
    (u • R).rightDuals = u • R.rightDuals :=
  (rfl)

/-- Rescaling is an action of the group of monoidal automorphisms of the identity functor. -/
instance : MulAction (Aut (LaxMonoidalFunctor.of (𝟭 C))) (UnitaryDualFunctor C) where
  one_smul R := UnitaryDualFunctor.ext (one_smul _ R.rightDuals)
  mul_smul u v R := UnitaryDualFunctor.ext (mul_smul u v R.rightDuals)

variable (C) in
/-- Unitary equivalence of unitary dual functors. -/
instance instSetoid : Setoid (UnitaryDualFunctor C) where
  r R S := R.rightDuals.IsUnitarilyEquivalent S.rightDuals
  iseqv := ⟨fun _ ↦ .refl _, .symm, .trans⟩

/-- The equivalence relation on unitary dual functors is unitary equivalence of the chosen right
duals. -/
theorem equiv_iff {R S : UnitaryDualFunctor C} :
    R ≈ S ↔ R.rightDuals.IsUnitarilyEquivalent S.rightDuals :=
  Iff.rfl

end UnitaryDualFunctor

/-- The unitary dual functors on `C` up to unitary equivalence, that is up to monoidal isomorphisms
with unitary components which intertwine the evaluations and the coevaluations. -/
def UnitaryDualFunctorClass : Type max u v :=
  Quotient (UnitaryDualFunctor.instSetoid C)

namespace UnitaryDualFunctorClass

variable {C}

/-- The class of a unitary dual functor up to unitary equivalence. -/
def mk (R : UnitaryDualFunctor C) : UnitaryDualFunctorClass C :=
  Quotient.mk _ R

/-- Two unitary dual functors have the same class exactly when they are unitarily equivalent. -/
@[simp]
theorem mk_eq_mk_iff {R S : UnitaryDualFunctor C} :
    mk R = mk S ↔ R.rightDuals.IsUnitarilyEquivalent S.rightDuals :=
  Quotient.eq

/-- Every class of unitary dual functors is the class of a unitary dual functor. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : UnitaryDualFunctorClass C → Prop} (h : ∀ R, p (mk R)) (x) : p x :=
  Quotient.ind h x

/-- There is a class of unitary dual functors if there is a unitary dual functor. -/
instance [Nonempty (UnitaryDualFunctor C)] : Nonempty (UnitaryDualFunctorClass C) :=
  .map mk ‹_›

/-- The monoidal automorphisms of the identity functor act on the classes of unitary dual
functors. -/
@[no_expose]
instance : SMul (Aut (LaxMonoidalFunctor.of (𝟭 C))) (UnitaryDualFunctorClass C) where
  smul u := Quotient.map (u • ·) fun R S (h : R.rightDuals.IsUnitarilyEquivalent S.rightDuals) ↦
    h.smul u

/-- The action on classes is computed on representatives. -/
@[simp]
theorem smul_mk (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (R : UnitaryDualFunctor C) :
    u • mk R = mk (u • R) :=
  (rfl)

/-- Rescaling of classes is an action of the group of monoidal automorphisms of the identity
functor. -/
instance : MulAction (Aut (LaxMonoidalFunctor.of (𝟭 C))) (UnitaryDualFunctorClass C) where
  one_smul x := by
    induction x with | h R => rw [smul_mk, one_smul]
  mul_smul u v x := by
    induction x with | h R => rw [smul_mk, smul_mk, smul_mk, mul_smul]

end UnitaryDualFunctorClass

end TauCeti
