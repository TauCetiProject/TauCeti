/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct

/-!
# Dimensions in terms of F-symbols

Let `C` be a rigid monoidal `R`-linear category with a split simple family `S` and a fusion basis,
and let `a ↦ ā` be an involution of the labels that gives duals
(`TauCeti.FSymbols.IsDuality`), with zigzag scalars `s_a`. A pivotal structure on `C` is given by
units `t_a` (`TauCeti.FSymbols.IsDuality.pivotalEquiv`). Its dimensions of the simple objects are
`leftDim (S a) = (t_a s_ā)⁻¹` and `rightDim (S a) = t_a s_a⁻¹`. The dimensions of an object of the
model of F-symbols are the sums of these scalars over its basis vectors.

## Main results

* `TauCeti.FSymbols.IsDuality.leftDim_eq_smul` and `TauCeti.FSymbols.IsDuality.rightDim_eq_smul`:
  the dimensions of the simple objects of a category with a fusion basis.
* `TauCeti.FSymbols.IsDuality.leftDim_simple` and `TauCeti.FSymbols.IsDuality.rightDim_simple`: the
  dimensions of the simple objects of the model.
* `TauCeti.FSymbols.IsDuality.leftDim_model_eq_sum_smul` and
  `TauCeti.FSymbols.IsDuality.rightDim_model_eq_sum_smul`: the dimensions of all objects of the
  model.
* `TauCeti.FSymbols.IsDuality.leftDim_smul_simple` and
  `TauCeti.FSymbols.IsDuality.rightDim_smul_simple`: twisting a pivotal structure of the model by a
  monoidal automorphism of the identity functor with scalars `η` multiplies the left dimension of
  `simple a` by `η_a⁻¹` and the right dimension by `η_a`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 4.7.1,
  pp. 73-74, for the dimension of an object with respect to a pivotal structure.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ExactPairing

universe w v u u'

namespace TauCeti.FSymbols.IsDuality

section FusionBasis

variable {R : Type w} [CommSemiring R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {S : ι → C} (φ : FusionBasis R S N) [HasFiniteBiproducts C]
variable (hS : IsSplitSimpleFamily R S) [MonoidalPreadditive C] [MonoidalLinear R C]
variable (hP : φ.fSymbols hS = P)

section RightRigidCategory

variable [RightRigidCategory C]

/-- The loop of `S a` and `(S a)ᘁ` through `doubleDualIso` has the value `s_a⁻¹`. -/
private theorem coevaluation_comp_doubleDualIso_hom (a : ι) :
    η_ (S a) (S a)ᘁ ≫ (h.doubleDualIso φ hS hP a).hom ▷ (S a)ᘁ ≫
      ε_ ((S a)ᘁ : C) (((S a)ᘁ : C)ᘁ : C) = (↑(h.scalar a)⁻¹ : R) • 𝟙 (𝟙_ C) := by
  rw [doubleDualIso_hom, doubleRightMate_eq, rightMate_comp_evaluation,
    coevaluation_comp_rightMate_assoc]
  simpa using h.pairing_coevaluation_comp_evaluation φ hS hP rfl (h.involutive a)

/-- The loop of `(S a)ᘁ` and `S a` through the inverse of `doubleDualIso` has the value
`s_ā⁻¹`. -/
private theorem coevaluation_comp_doubleDualIso_inv (a : ι) :
    η_ ((S a)ᘁ : C) (((S a)ᘁ : C)ᘁ : C) ≫ (S a)ᘁ ◁ (h.doubleDualIso φ hS hP a).inv ≫
      ε_ (S a) (S a)ᘁ = (↑(h.scalar (bar a))⁻¹ : R) • 𝟙 (𝟙_ C) := by
  rw [doubleDualIso_inv, doubleRightMate_eq, coevaluation_comp_rightMate_assoc,
    rightMate_comp_evaluation]
  simpa using h.pairing_coevaluation_comp_evaluation φ hS hP (h.involutive a) rfl

end RightRigidCategory

variable [RigidCategory C] [Q : PivotalCategory C]

/-- **The right dimension of a simple object** is `t_a s_a⁻¹`. -/
theorem rightDim_eq_smul (a : ι) :
    rightDim (S a) =
      (↑((h.pivotalEquiv φ hS hP Q).val a * (h.scalar a)⁻¹) : R) • 𝟙 (𝟙_ C) := by
  rw [← rightTrace_id, rightTrace_eq_pivotalIsoApp, h.pivotalIsoApp_hom_eq_smul φ hS hP]
  simp [h.coevaluation_comp_doubleDualIso_hom φ hS hP, smul_smul]

/-- **The left dimension of a simple object** is `(t_a s_ā)⁻¹`. -/
theorem leftDim_eq_smul (a : ι) :
    leftDim (S a) =
      (↑((h.pivotalEquiv φ hS hP Q).val a * h.scalar (bar a))⁻¹ : R) • 𝟙 (𝟙_ C) := by
  have hinv : (pivotalIsoApp (S a)).inv = (↑((h.pivotalEquiv φ hS hP Q).val a)⁻¹ : R) •
      (h.doubleDualIso φ hS hP a).inv := by
    rw [← cancel_epi (pivotalIsoApp (S a)).hom, Iso.hom_inv_id, h.pivotalIsoApp_hom_eq_smul φ hS hP]
    simp [smul_smul]
  rw [← leftTrace_id, leftTrace_eq_pivotalIsoApp, hinv]
  simp [h.coevaluation_comp_doubleDualIso_inv φ hS hP, smul_smul, mul_comm]

end FusionBasis

section Model

open Model

variable {R : Type w} [CommRing R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

/-- **The right dimension of a simple object of the model** is `t_a s_a⁻¹`. -/
theorem rightDim_simple :
    letI := h.rigidCategory
    ∀ (Q : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      rightDim (simple P.toPreFSymbols a) =
        (↑((h.modelPivotalEquiv Q).val a * (h.scalar a)⁻¹) : R) •
          𝟙 (𝟙_ (Model P.toPreFSymbols)) := by
  let := h.rigidCategory
  intro Q a
  rw [h.modelPivotalEquiv_eq]
  exact h.rightDim_eq_smul P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols a

/-- **The right dimension of an object of the model** is the sum of `t_a s_a⁻¹` over its basis
vectors, where `a` is the grade of the basis vector. -/
theorem rightDim_model_eq_sum_smul :
    letI := h.rigidCategory
    ∀ (Q : PivotalCategory (Model P.toPreFSymbols)) (X : Model P.toPreFSymbols),
      rightDim X =
        (∑ p : Σ a, X.basis a, (↑((h.modelPivotalEquiv Q).val p.1 * (h.scalar p.1)⁻¹) : R)) •
          𝟙 (𝟙_ (Model P.toPreFSymbols)) := by
  let := h.rigidCategory
  intro Q X
  rw [rightDim_congr X.isoBiproduct, rightDim_biproduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ h.rightDim_simple Q p.1

/-- **The left dimension of a simple object of the model** is `(t_a s_ā)⁻¹`. -/
theorem leftDim_simple :
    letI := h.rigidCategory
    ∀ (Q : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      leftDim (simple P.toPreFSymbols a) =
        (↑((h.modelPivotalEquiv Q).val a * h.scalar (bar a))⁻¹ : R) •
          𝟙 (𝟙_ (Model P.toPreFSymbols)) := by
  let := h.rigidCategory
  intro Q a
  rw [h.modelPivotalEquiv_eq]
  exact h.leftDim_eq_smul P.standardFusionBasis isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols a

/-- **The left dimension of an object of the model** is the sum of `(t_a s_ā)⁻¹` over its basis
vectors, where `a` is the grade of the basis vector. -/
theorem leftDim_model_eq_sum_smul :
    letI := h.rigidCategory
    ∀ (Q : PivotalCategory (Model P.toPreFSymbols)) (X : Model P.toPreFSymbols),
      leftDim X =
        (∑ p : Σ a, X.basis a, (↑((h.modelPivotalEquiv Q).val p.1 * h.scalar (bar p.1))⁻¹ : R)) •
          𝟙 (𝟙_ (Model P.toPreFSymbols)) := by
  let := h.rigidCategory
  intro Q X
  rw [leftDim_congr X.isoBiproduct, leftDim_biproduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ h.leftDim_simple Q p.1

/-- Twisting a pivotal structure of the model by a monoidal automorphism of the identity functor
with scalars `η` multiplies the right dimension of `simple a` by `η_a`. -/
theorem rightDim_smul_simple :
    letI := h.rigidCategory
    ∀ (α : Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))))
      (Q : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      @rightDim (Model P.toPreFSymbols) _ _ _ (α • Q) (simple P.toPreFSymbols a) =
        ((monoidalAutEquiv α).val a : R) •
          @rightDim (Model P.toPreFSymbols) _ _ _ Q (simple P.toPreFSymbols a) := by
  let := h.rigidCategory
  intro α Q a
  rw [h.rightDim_simple (α • Q), h.rightDim_simple Q, h.modelPivotalEquiv_smul, smul_smul,
    mul_assoc, Units.val_mul]

/-- Twisting a pivotal structure of the model by a monoidal automorphism of the identity functor
with scalars `η` multiplies the left dimension of `simple a` by `η_a⁻¹`. -/
theorem leftDim_smul_simple :
    letI := h.rigidCategory
    ∀ (α : Aut (LaxMonoidalFunctor.of (𝟭 (Model P.toPreFSymbols))))
      (Q : PivotalCategory (Model P.toPreFSymbols)) (a : ι),
      @leftDim (Model P.toPreFSymbols) _ _ _ (α • Q) (simple P.toPreFSymbols a) =
        (↑((monoidalAutEquiv α).val a)⁻¹ : R) •
          @leftDim (Model P.toPreFSymbols) _ _ _ Q (simple P.toPreFSymbols a) := by
  let := h.rigidCategory
  intro α Q a
  rw [h.leftDim_simple (α • Q), h.leftDim_simple Q, h.modelPivotalEquiv_smul, smul_smul,
    mul_assoc, mul_inv, Units.val_mul]

end Model

end TauCeti.FSymbols.IsDuality
