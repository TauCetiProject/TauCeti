/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Closure
public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
public import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
public import TauCeti.Analysis.CStarAlgebra.TracialFunctional
import TauCeti.Analysis.CStarAlgebra.Category.Standard

/-!
# The canonical trace of an object of a C*-tensor category

Closing an endomorphism of `X` with a standard solution of the conjugate equations gives the same
endomorphism of the tensor unit whether the coevaluation or the evaluation is used, and the result
does not depend on the standard solution. When the unit is nonzero and its endomorphisms are the
scalars, this is a faithful positive trace on the C*-algebra `End X`, the canonical trace of `X`.
It is not normalized: its value at the identity is the squared norm of the coevaluation, which is
the intrinsic dimension of `X`.

The canonical traces of different objects are compatible:

* `tr_X (f ≫ g) = tr_Z (g ≫ f)` for `f : X ⟶ Z` and `g : Z ⟶ X`;
* if `Z` is a retract of `X`, then `tr_Z` is the restriction of `tr_X` to the corner of `End X`
  determined by `Z`;
* the canonical trace of the dual object takes the same value on the mate of an endomorphism;
* `tr_(X₁ ⊗ X₂)` closes the two tensor factors one at a time, and `tr_(X₁ ⊗ X₂) (a ⊗ b)` is
  `tr_X₁ a * tr_X₂ b`.

The first of these contains the independence of the standard solution, by taking `f` to be the
identity of `X` and using two standard solutions for `X`.

## Main declarations

* `CategoryTheory.ExactPairing.IsStandard.coevaluationClosure_comp_comm`,
  `CategoryTheory.ExactPairing.IsStandard.coevaluationClosure_eq`: the trace property and the
  independence of the standard solution for the closures with values in `End (𝟙_ C)`, with no
  condition on the unit;
* `CategoryTheory.ExactPairing.IsStandard.trace`: the canonical trace, as a
  `TauCeti.PositiveTracialFunctional`;
* `CategoryTheory.ExactPairing.IsStandard.isFaithfulTrace_trace`: it is faithful;
* `CategoryTheory.ExactPairing.IsStandard.trace_one_eq_intrinsicDimension`: its value at the
  identity is the intrinsic dimension;
* `CategoryTheory.ExactPairing.IsStandard.trace_eq`: it does not depend on the standard solution;
* `CategoryTheory.ExactPairing.IsStandard.trace_comp_comm`: the trace property for arrows between
  two objects;
* `CategoryTheory.ExactPairing.IsStandard.trace_tensor_tensorHom`: multiplicativity on tensor
  products;
* `CategoryTheory.ExactPairing.IsStandard.intrinsicDimension_tensor`: over a tensor unit with
  scalar endomorphisms, intrinsic dimension is multiplicative on tensor products of objects with
  standard solutions;
* `CategoryTheory.ExactPairing.IsStandard.intrinsicDimension_tensor_eq_sq`: the tensor product of
  an object with its conjugate has the square of its intrinsic dimension, with no condition on the
  tensor unit.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped ComplexOrder

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {X Y Y' Z W : C}

namespace IsStandard

/-! ### Closures with values in the endomorphisms of the unit -/

/-- For `f : X ⟶ Z` and `g : Z ⟶ X`, the closures of `f ≫ g` and `g ≫ f` with standard solutions for
`X` and `Z` agree. No condition on the unit is needed. -/
theorem coevaluationClosure_comp_comm {P : ExactPairing X Y} {Q : ExactPairing Z W}
    (hP : P.IsStandard) (hQ : Q.IsStandard) (f : X ⟶ Z) (g : Z ⟶ X) :
    P.coevaluationClosure (End.of (f ≫ g)) = Q.coevaluationClosure (End.of (g ≫ f)) := by
  ext
  simpa only [coevaluationClosure_asHom] using
    hP.coevaluation_comp_whiskerRight_comp_dagger_comm hQ f g

/-- Any two standard solutions for `X` have the same closure. No condition on the unit is needed. -/
theorem coevaluationClosure_eq {P : ExactPairing X Y} {Q : ExactPairing X Y'}
    (hP : P.IsStandard) (hQ : Q.IsStandard) : P.coevaluationClosure = Q.coevaluationClosure := by
  ext1 a
  simpa using hP.coevaluationClosure_comp_comm hQ (𝟙 X) a.asHom

/-! ### The canonical trace -/

variable {P : ExactPairing X Y} {Q : ExactPairing Z W} (hP : P.IsStandard) (hQ : Q.IsStandard)
  (hC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))))

/-- The **canonical trace** on `End X` over a scalar unit: the functional closing an endomorphism
with a standard solution of the conjugate equations for `X`. By
`CategoryTheory.ExactPairing.IsStandard.trace_eq` it does not depend on the solution. It is not
normalized. -/
def trace : PositiveTracialFunctional (End X) where
  toPositiveLinearMap := P.coevaluationFunctional hC
  map_mul_comm' a b := by
    have hmul (c d : End X) : c * d = End.of (d.asHom ≫ c.asHom) := End.ext (by simp)
    rw [coevaluationFunctional_apply, coevaluationFunctional_apply, hmul a b, hmul b a,
      hP.coevaluationClosure_comp_comm hP]

/-- The positive functional underlying the canonical trace is the coevaluation functional. -/
@[simp] theorem toPositiveLinearMap_trace :
    (hP.trace hC).toPositiveLinearMap = P.coevaluationFunctional hC := (rfl)

/-- The canonical trace is computed by the coevaluation of any standard solution. -/
theorem trace_apply_eq_coevaluationFunctional (a : End X) :
    hP.trace hC a = P.coevaluationFunctional hC a := (rfl)

/-- The canonical trace is computed by the evaluation of any standard solution. -/
theorem trace_apply_eq_evaluationFunctional (a : End X) :
    hP.trace hC a = P.evaluationFunctional hC a := by
  rw [trace_apply_eq_coevaluationFunctional, (P.isStandard_iff_coevaluationFunctional_eq hC).1 hP]

/-- The canonical trace takes the value `‖η‖ ^ 2` at the identity. -/
@[simp] theorem trace_one : hP.trace hC 1 = (‖η_ X Y‖ : ℂ) ^ 2 := by
  rw [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_one]

/-- The canonical trace takes the intrinsic dimension of `X` as its value at the identity. -/
theorem trace_one_eq_intrinsicDimension : hP.trace hC 1 = (intrinsicDimension X : ℂ) := by
  rw [trace_one, hP.intrinsicDimension_eq_norm_coevaluation_sq, Complex.ofReal_pow]

/-- The canonical trace is faithful. -/
theorem isFaithfulTrace_trace : (hP.trace hC).toPositiveContinuousLinearMap.IsFaithfulTrace := by
  refine PositiveContinuousLinearMap.isFaithfulTrace_iff_eq_zero_of_nonneg.2 fun a ha h ↦ ?_
  rwa [PositiveTracialFunctional.toPositiveContinuousLinearMap_apply,
    trace_apply_eq_coevaluationFunctional, P.coevaluationFunctional_eq_zero_iff hC ha] at h

/-- The canonical trace does not depend on the standard solution. -/
theorem trace_eq {Q : ExactPairing X Y'} (hQ : Q.IsStandard) : hP.trace hC = hQ.trace hC := by
  ext a
  simp only [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_apply,
    hP.coevaluationClosure_eq hQ]

/-- **The trace property for arrows between two objects**: `f ≫ g` and `g ≫ f` have the same
canonical trace, for `f : X ⟶ Z` and `g : Z ⟶ X`. -/
theorem trace_comp_comm (f : X ⟶ Z) (g : Z ⟶ X) :
    hP.trace hC (End.of (f ≫ g)) = hQ.trace hC (End.of (g ≫ f)) := by
  simp only [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_apply,
    hP.coevaluationClosure_comp_comm hQ f g]

/-- The canonical trace of a retract `Z` of `X` is the restriction of the canonical trace of `X` to
the endomorphisms that factor through `Z`. The retraction need not be the dagger of the
inclusion. -/
theorem trace_retract (h : Retract Z X) (a : End Z) :
    hP.trace hC (End.of (h.r ≫ a.asHom ≫ h.i)) = hQ.trace hC a := by
  -- What remains after rewriting is `End.of a.asHom = a`, which is structure eta.
  rw [hP.trace_comp_comm hQ hC, Category.assoc, h.retract, Category.comp_id]

/-- The canonical trace of the dual object, given by the dagger of the standard solution, takes the
same value on the mate of an endomorphism as the canonical trace of `X` on that endomorphism. -/
@[simp] theorem trace_dagger_rightMate (a : End X) :
    hP.dagger.trace hC (End.of (rightMate P P a.asHom)) = hP.trace hC a := by
  rw [trace_apply_eq_evaluationFunctional hP, trace_apply_eq_coevaluationFunctional,
    coevaluationFunctional_apply, evaluationFunctional_apply]
  congr 1
  ext
  simp [rightMate_comp_evaluation]

/-- The canonical trace of `X ⊗ Z` closes the factor `Z` first and then takes the canonical trace
of `X`. -/
theorem trace_tensor_eq_partialCoevaluationClosure (a : End (X ⊗ Z)) :
    (hP.tensor hQ).trace hC a = hP.trace hC (Q.partialCoevaluationClosure X a) := by
  simp only [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_apply,
    coevaluationClosure_tensor]

/-- The canonical trace of `X ⊗ Z` closes the factor `X` first and then takes the canonical trace
of `Z`. -/
theorem trace_tensor_eq_partialEvaluationClosure (a : End (X ⊗ Z)) :
    (hP.tensor hQ).trace hC a = hQ.trace hC (P.partialEvaluationClosure Z a) := by
  simp only [trace_apply_eq_evaluationFunctional, evaluationFunctional_apply,
    evaluationClosure_tensor]

/-- **The canonical trace is multiplicative on tensor products.** -/
@[simp] theorem trace_tensor_tensorHom (a : End X) (b : End Z) :
    (hP.tensor hQ).trace hC (End.of (a.asHom ⊗ₘ b.asHom)) = hP.trace hC a * hQ.trace hC b := by
  simp only [trace_apply_eq_coevaluationFunctional, coevaluationFunctional_tensor_tensorHom]

include hP hQ in
/-- Over a tensor unit with scalar endomorphisms, the intrinsic dimension of a tensor product of
objects with standard solutions of the conjugate equations is the product of their intrinsic
dimensions. -/
theorem intrinsicDimension_tensor (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    intrinsicDimension (X ⊗ Z) = intrinsicDimension X * intrinsicDimension Z := by
  by_cases h0 : Limits.IsZero (𝟙_ C)
  · -- Over a zero unit, every coevaluation is zero, and so is every intrinsic dimension.
    simp [(hP.tensor hQ).intrinsicDimension_eq_norm_coevaluation_sq,
      hP.intrinsicDimension_eq_norm_coevaluation_sq, h0.norm_hom_left]
  · -- Otherwise, evaluate the canonical trace of the tensor product at the identity.
    have hC' := End.bijective_algebraMap_iff.2 ⟨hC, h0⟩
    have hone : End.of ((1 : End X).asHom ⊗ₘ (1 : End Z).asHom) = 1 := by
      ext
      simp
    have key := hP.trace_tensor_tensorHom hQ hC' 1 1
    simp only [hone, trace_one_eq_intrinsicDimension] at key
    exact_mod_cast key

include hP in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- If `X` and `Y` have a standard pairing, then the intrinsic dimension of `X ⊗ Y` is the square of
that of `X`. No condition on the unit is needed. -/
theorem intrinsicDimension_tensor_eq_sq :
    intrinsicDimension (X ⊗ Y) = intrinsicDimension X ^ 2 := by
  let := P.dagger
  -- The loop of the tensor product of `P` and its dagger is the square of the loop `z` of `P`:
  -- standardness moves the inner loop `z` to the right, out of the outer one.
  have key : η_ (X ⊗ Y) (X ⊗ Y) ≫ dagger (η_ (X ⊗ Y) (X ⊗ Y)) =
      (η_ X Y ≫ dagger (η_ X Y)) ≫ (η_ X Y ≫ dagger (η_ X Y)) := by
    rw [tensor_coevaluation_eq_comp, dagger_coevaluation]
    simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
      dagger_associator_inv, dagger_rightUnitor_inv, dagger_dagger, Category.assoc]
    calc
      _ = η_ X Y ≫ ((ρ_ X).inv ≫ X ◁ (dagger (ε_ X Y) ≫ ε_ X Y) ≫ (ρ_ X).hom) ▷ Y ≫
            dagger (η_ X Y) := by monoidal
      _ = dagger (ε_ X Y) ≫ Y ◁ ((ρ_ X).inv ≫ X ◁ (dagger (ε_ X Y) ≫ ε_ X Y) ≫ (ρ_ X).hom) ≫
            ε_ X Y := P.isStandard_iff.1 hP _
      _ = dagger (ε_ X Y) ⊗≫ ((Y ⊗ X) ◁ (dagger (ε_ X Y) ≫ ε_ X Y) ≫ ε_ X Y ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = (dagger (ε_ X Y) ≫ ε_ X Y) ≫ (dagger (ε_ X Y) ≫ ε_ X Y) := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by rw [← hP.coevaluation_comp_dagger, Category.assoc]
  have hz : dagger (η_ X Y ≫ dagger (η_ X Y)) = η_ X Y ≫ dagger (η_ X Y) := by simp
  have hn := CStarCategory.norm_self_comp_dagger (η_ X Y ≫ dagger (η_ X Y))
  rw [hz, ← key, CStarCategory.norm_self_comp_dagger, CStarCategory.norm_self_comp_dagger] at hn
  rw [(hP.tensor hP.dagger).intrinsicDimension_eq_norm_coevaluation_sq,
    hP.intrinsicDimension_eq_norm_coevaluation_sq, hn]

end IsStandard

end CategoryTheory.ExactPairing
