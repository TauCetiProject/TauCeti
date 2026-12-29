/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Closure
public import TauCeti.Analysis.CStarAlgebra.State.Weights
public import TauCeti.Analysis.CStarAlgebra.TracialFunctional
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Functional

/-!
# The traces of a unitary dual functor and spherical states

Let `C` be a C*-tensor category with a unitary dual functor, and take the pivotal structure which it
induces. The left trace is the closure of an endomorphism with the chosen evaluation and its dagger,
and the right trace is the closure with the coevaluation and its dagger. Hence both traces are
faithful positive maps from `End X` to `End (𝟙_ C)`, and the dimensions of nonzero objects are
strictly positive. No condition on the unit is needed.

A positive functional `ψ` on `End (𝟙_ C)` therefore gives two positive tracial functionals on every
`End X`, the composites with the left and the right trace, and they are faithful if `ψ` is. The
functional `ψ` is spherical, in the sense of `TauCeti.IsSphericalFunctional`, exactly when the two
agree for every `X`. A faithful spherical state thus gives one faithful positive trace on each
`End X`, although the two traces with values in `End (𝟙_ C)` can differ.

Suppose that `End (𝟙_ C)` has a finite basis of orthogonal idempotents. The faithful states are then
given by positive weights with sum `1` (`PositiveContinuousLinearMap.eq_ofWeights`,
`PositiveContinuousLinearMap.isFaithfulTrace_iff_forall_basis_pos`,
`PositiveContinuousLinearMap.opNorm_eq_one_iff_sum_eq_one`). The left and the right
dimension of a nonzero object on which one of them acts as the identity have a positive
coefficient there, and `TauCeti.isSphericalFunctional_iff_repr_smul_eq` gives the equations between
these coefficients and the weights of a spherical state. Its hypotheses on objects hold in a
C*-category with unitary splittings and finite-dimensional morphism spaces, by
`TauCeti.CStarCategory.isSemisimpleObject` and
`TauCeti.CStarCategory.simple_iff_bijective_algebraMap`.

## Main declarations

Here `C` is a C*-tensor category with the pivotal structure induced by a unitary dual functor.

* `TauCeti.leftTrace_eq_evaluationClosure`, `TauCeti.rightTrace_eq_coevaluationClosure`: the
  traces are the closures;
* `TauCeti.leftDim_pivotalCategoryOfUnitaryDual_pos`,
  `TauCeti.rightDim_pivotalCategoryOfUnitaryDual_pos`: the dimensions of a nonzero object are
  strictly positive;
* `TauCeti.leftTraceFunctional`, `TauCeti.rightTraceFunctional`: the positive tracial functionals
  given by a positive functional on `End (𝟙_ C)`;
* `TauCeti.isSphericalFunctional_iff_leftTraceFunctional_eq`: a positive functional is spherical
  exactly when they agree on the endomorphisms of every object;
* `TauCeti.basis_repr_leftDim_pos`, `TauCeti.basis_repr_rightDim_pos`: for a finite basis of
  `End (𝟙_ C)` of orthogonal idempotents, the coefficient of the left or right dimension of a
  nonzero object is positive at the member which acts on it as the identity from the right or left.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323). Numbers refer to the
  arXiv version. Definition 3.11 is the notion of a unitary dual functor, Remark 3.14 has the
  positivity of the two traces, Fact 3.22 their faithfulness, and Definition 5.5 the faithful
  spherical states.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped ComplexOrder

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] [RigidCategory C] [IsUnitaryDualFunctor C]

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- For the pivotal structure induced by a unitary dual functor on a C*-tensor category, the left
trace is the closure with the chosen evaluation. -/
theorem leftTrace_eq_evaluationClosure {X : C} (f : X ⟶ X) :
    End.of (leftTrace f) = (HasRightDual.exact (X := X)).evaluationClosure (End.of f) := by
  ext
  rw [ExactPairing.evaluationClosure_asHom, leftTrace_pivotalCategoryOfUnitaryDual]

/-- For the pivotal structure induced by a unitary dual functor on a C*-tensor category, the right
trace is the closure with the chosen coevaluation. -/
theorem rightTrace_eq_coevaluationClosure {X : C} (f : X ⟶ X) :
    End.of (rightTrace f) = (HasRightDual.exact (X := X)).coevaluationClosure (End.of f) := by
  ext
  rw [ExactPairing.coevaluationClosure_asHom, rightTrace_pivotalCategoryOfUnitaryDual]

/-- For the pivotal structure induced by a unitary dual functor on a C*-tensor category, the left
dimension of a nonzero object is strictly positive. -/
theorem leftDim_pivotalCategoryOfUnitaryDual_pos {X : C} (hX : ¬ IsZero X) :
    0 < End.of (leftDim X) := by
  rw [← leftTrace_id, leftTrace_eq_evaluationClosure, End.of_id]
  exact ExactPairing.evaluationClosure_one_pos _ hX

/-- For the pivotal structure induced by a unitary dual functor on a C*-tensor category, the right
dimension of a nonzero object is strictly positive. -/
theorem rightDim_pivotalCategoryOfUnitaryDual_pos {X : C} (hX : ¬ IsZero X) :
    0 < End.of (rightDim X) := by
  rw [← rightTrace_id, rightTrace_eq_coevaluationClosure, End.of_id]
  exact ExactPairing.coevaluationClosure_one_pos _ hX

/-! ### The functionals on the endomorphisms of an object -/

section Functional

variable (ψ : End (𝟙_ C) →P[ℂ] ℂ) (X : C)

/-- The positive tracial functional `f ↦ ψ (leftTrace f)` on `End X`, for the pivotal structure
induced by a unitary dual functor and a positive functional `ψ` on `End (𝟙_ C)`. -/
noncomputable def leftTraceFunctional : PositiveTracialFunctional (End X) where
  toPositiveLinearMap :=
    ψ.toPositiveLinearMap.comp (HasRightDual.exact (X := X)).evaluationClosure
  map_mul_comm' a b := by
    have h : (HasRightDual.exact (X := X)).evaluationClosure (a * b) =
        (HasRightDual.exact (X := X)).evaluationClosure (b * a) := by
      simpa only [leftTrace_eq_evaluationClosure, End.of_comp] using
        congrArg End.of (leftTrace_comm b.asHom a.asHom)
    simp [h]

/-- The positive tracial functional `f ↦ ψ (rightTrace f)` on `End X`, for the pivotal structure
induced by a unitary dual functor and a positive functional `ψ` on `End (𝟙_ C)`. -/
noncomputable def rightTraceFunctional : PositiveTracialFunctional (End X) where
  toPositiveLinearMap :=
    ψ.toPositiveLinearMap.comp (HasRightDual.exact (X := X)).coevaluationClosure
  map_mul_comm' a b := by
    have h : (HasRightDual.exact (X := X)).coevaluationClosure (a * b) =
        (HasRightDual.exact (X := X)).coevaluationClosure (b * a) := by
      simpa only [rightTrace_eq_coevaluationClosure, End.of_comp] using
        congrArg End.of (rightTrace_comm b.asHom a.asHom)
    simp [h]

variable {X}

/-- The value of `leftTraceFunctional ψ X` is the value of `ψ` at the left trace. -/
@[simp]
theorem leftTraceFunctional_apply (a : End X) :
    leftTraceFunctional ψ X a = ψ (End.of (leftTrace a.asHom)) := by
  simp [leftTraceFunctional, leftTrace_eq_evaluationClosure]

/-- The value of `rightTraceFunctional ψ X` is the value of `ψ` at the right trace. -/
@[simp]
theorem rightTraceFunctional_apply (a : End X) :
    rightTraceFunctional ψ X a = ψ (End.of (rightTrace a.asHom)) := by
  simp [rightTraceFunctional, rightTrace_eq_coevaluationClosure]

variable {ψ}

variable (X) in
/-- If the positive functional `ψ` on `End (𝟙_ C)` is faithful, then so is
`leftTraceFunctional ψ X`. -/
theorem isFaithfulTrace_leftTraceFunctional (hψ : ψ.IsFaithfulTrace) :
    (leftTraceFunctional ψ X).toPositiveContinuousLinearMap.IsFaithfulTrace := by
  rw [PositiveContinuousLinearMap.isFaithfulTrace_iff_map_pos] at hψ ⊢
  intro a ha
  rw [PositiveTracialFunctional.toPositiveContinuousLinearMap_apply, leftTraceFunctional_apply,
    leftTrace_eq_evaluationClosure]
  exact hψ _ (ExactPairing.evaluationClosure_pos _ ha)

variable (X) in
/-- If the positive functional `ψ` on `End (𝟙_ C)` is faithful, then so is
`rightTraceFunctional ψ X`. -/
theorem isFaithfulTrace_rightTraceFunctional (hψ : ψ.IsFaithfulTrace) :
    (rightTraceFunctional ψ X).toPositiveContinuousLinearMap.IsFaithfulTrace := by
  rw [PositiveContinuousLinearMap.isFaithfulTrace_iff_map_pos] at hψ ⊢
  intro a ha
  rw [PositiveTracialFunctional.toPositiveContinuousLinearMap_apply, rightTraceFunctional_apply,
    rightTrace_eq_coevaluationClosure]
  exact hψ _ (ExactPairing.coevaluationClosure_pos _ ha)

variable (ψ) in
/-- A positive functional on the endomorphisms of the unit is spherical exactly when its composites
with the left and the right trace agree on the endomorphisms of every object. -/
theorem isSphericalFunctional_iff_leftTraceFunctional_eq :
    IsSphericalFunctional ψ ↔ ∀ X : C, leftTraceFunctional ψ X = rightTraceFunctional ψ X := by
  refine isSphericalFunctional_iff.trans (forall_congr' fun X ↦ ⟨fun h ↦ ?_, fun h f ↦ ?_⟩)
  · ext a
    simpa using h a.asHom
  · simpa using DFunLike.congr_fun h (End.of f)

end Functional

/-! ### Coefficients of the dimensions -/

section Coefficient

variable {ι : Type*} [Finite ι] {b : Basis ι ℂ (End (𝟙_ C))}

/-- Let `b` be a finite basis of `End (𝟙_ C)` of orthogonal idempotents, and let `X` be a nonzero
object on which `b i` acts as the identity from the right. Then the coefficient at `b i` of the left
dimension of `X`, for the pivotal structure induced by a unitary dual functor on a C*-tensor
category, is strictly positive. -/
theorem basis_repr_leftDim_pos (hb : OrthogonalIdempotents b)
    {X : C} (hX : ¬ IsZero X) {i : ι} (hi : (scalarRightRingHom C (b i)).isIdentityOn X) :
    0 < b.repr (End.of (leftDim X)) i := by
  have hpos := leftDim_pivotalCategoryOfUnitaryDual_pos hX
  refine ((hb.nonneg_iff_basis_repr_nonneg).mp hpos.le i).lt_of_ne' fun h ↦ hpos.ne' ?_
  rw [← leftTrace_id] at h ⊢
  rw [leftTrace_eq_repr_smul hb hi, h, zero_smul]

/-- Let `b` be a finite basis of `End (𝟙_ C)` of orthogonal idempotents, and let `X` be a nonzero
object on which `b j` acts as the identity from the left. Then the coefficient at `b j` of the right
dimension of `X`, for the pivotal structure induced by a unitary dual functor on a C*-tensor
category, is strictly positive. -/
theorem basis_repr_rightDim_pos (hb : OrthogonalIdempotents b)
    {X : C} (hX : ¬ IsZero X) {j : ι} (hj : (scalarLeftRingHom C (b j)).isIdentityOn X) :
    0 < b.repr (End.of (rightDim X)) j := by
  have hpos := rightDim_pivotalCategoryOfUnitaryDual_pos hX
  refine ((hb.nonneg_iff_basis_repr_nonneg).mp hpos.le j).lt_of_ne' fun h ↦ hpos.ne' ?_
  rw [← rightTrace_id] at h ⊢
  rw [rightTrace_eq_repr_smul hb hj, h, zero_smul]

end Coefficient

end TauCeti
