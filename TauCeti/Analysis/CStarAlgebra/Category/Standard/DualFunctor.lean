/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Trace
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.Comparison
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.Analysis.CStarAlgebra.Category.Standard.Existence

/-!
# Standard solutions give a spherical unitary dual functor

Objectwise standard solutions in a C*-tensor category already determine a unitary dual
functor. Cyclicity of the standard closures makes taking mates commute with the dagger.
The tensor comparison compares two standard solutions and is therefore unitary. Likewise
the canonical monoidal natural comparison between any two such choices is unitary.

Over a scalar unit, in the presence of unitary splittings, we obtain a spherical unitary
dual functor as soon as every object admits a right dual. Its spherical trace recovers
the canonical trace of a standard solution and its quantum dimensions are the intrinsic
dimensions. The unitarity criterion itself uses equality of closures in the endomorphisms
of the unit and requires no scalar-unit hypothesis.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Proposition 3.24
  and Corollary 3.26, for the trivial character.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [DaggerMonoidalCategory C]

namespace TauCeti

/-- Any choice of standard solutions of the conjugate equations gives a unitary dual functor. -/
theorem isUnitaryDualFunctor_of_isStandard [RightRigidCategory C]
    (h : ∀ X : C, (HasRightDual.exact (X := X)).IsStandard) : IsUnitaryDualFunctor C where
  dagger_rightAdjointMate {X Y} f := by
    rw [rightAdjointMate_eq_rightMate, rightAdjointMate_eq_rightMate]
    exact (h X).dagger_rightMate (h Y) f
  isUnitary_rightDualTensorIso_hom X Y := by
    rw [rightDualTensorIso]
    exact (h (X ⊗ Y)).isUnitary_rightDualIso_hom ((h X).tensor (h Y))

end TauCeti

/-- Relative to a standard choice `S`, the canonical monoidal comparison has unitary
components exactly for standard choices `R`. The components are read back in `C` because
the right dual functors take values in the monoidal opposite of the opposite category. -/
theorem CategoryTheory.RightRigidCategory.isUnitary_rightDualFunctorIso_hom_app_iff
    (R S : RightRigidCategory C) (hS : ∀ X : C, (S.rightDual X).exact.IsStandard) :
    (∀ X : C, IsUnitary ((R.rightDualFunctorIso S).hom.app X).unmop.unop) ↔
      ∀ X : C, (R.rightDual X).exact.IsStandard := by
  refine forall_congr' fun X ↦ ?_
  rw [RightRigidCategory.rightDualFunctorIso_hom_app]
  exact ((hS X).isStandard_iff_isUnitary_rightDualIso_hom (R.rightDual X).exact).symm

namespace TauCeti

variable [MonoidalLinear ℂ C]

/-- A C*-tensor category with unitary splittings and scalar endomorphisms of the unit
admits a unitary dual functor inducing a spherical pivotal structure if every object
admits a right dual. No compatible choices of duals are required as input. -/
theorem exists_spherical_unitaryDualFunctor [HasUnitarySplittings C]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (h : ∀ X : C, Nonempty (HasRightDual X)) :
    ∃ (_ : RigidCategory C) (_ : IsUnitaryDualFunctor C),
      letI := pivotalCategoryOfUnitaryDual C
      SphericalCategory C := by
  choose P hP using fun X ↦ (h X).some.exact.exists_isStandard hC
  let : RightRigidCategory C := {
    rightDual X := { rightDual := (h X).some.rightDual, exact := P X } }
  let := rigidCategoryOfIsoDoubleRightDual (C := C) fun X ↦ daggerPivotalIsoApp X
  have := isUnitaryDualFunctor_of_isStandard (C := C) hP
  exact ⟨‹RigidCategory C›, ‹IsUnitaryDualFunctor C›,
    sphericalCategory_pivotalCategoryOfUnitaryDual_iff.mpr hP⟩

section Trace

variable [RigidCategory C] [IsUnitaryDualFunctor C]

attribute [local instance] pivotalCategoryOfUnitaryDual

variable [SphericalCategory C] (hC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))))

/-- The spherical trace for a spherical unitary dual functor, read as a scalar, is the
canonical trace computed with any standard solution for the object. -/
theorem scalarPart_trace_pivotalCategoryOfUnitaryDual {X Y : C} {P : ExactPairing X Y}
    (hP : P.IsStandard) (a : End X) :
    CStarAlgebra.scalarPart hC (End.of (trace a.asHom)) = hP.trace hC a := by
  have hs := sphericalCategory_pivotalCategoryOfUnitaryDual_iff.mp ‹SphericalCategory C› X
  rw [hP.trace_eq hC hs, IsStandard.trace_apply_eq_coevaluationFunctional,
    coevaluationFunctional_apply, trace_eq_rightTrace, rightTrace_pivotalCategoryOfUnitaryDual]
  exact congrArg (CStarAlgebra.scalarPart hC) (End.ext (coevaluationClosure_asHom _ a).symm)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Over a scalar unit the quantum dimension for a spherical unitary dual functor is
the intrinsic dimension times the identity of the tensor unit. -/
theorem quantumDim_pivotalCategoryOfUnitaryDual (X : C)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    quantumDim X = (intrinsicDimension X : ℂ) • 𝟙 (𝟙_ C) := by
  have hs := sphericalCategory_pivotalCategoryOfUnitaryDual_iff.mp ‹SphericalCategory C› X
  rw [quantumDim_eq_rightDim, rightDim_pivotalCategoryOfUnitaryDual,
    hs.intrinsicDimension_eq_norm_coevaluation_sq, Complex.ofReal_pow]
  exact CStarCategory.self_comp_dagger_eq_norm_sq_smul_id _ hUnit

end Trace

end TauCeti
