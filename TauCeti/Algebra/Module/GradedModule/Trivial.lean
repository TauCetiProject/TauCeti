/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The trivial grading of a module

Every module has an integer grading concentrated in degree zero: the whole module in degree `0`
and the zero submodule in every other degree.  This file packages that family of submodules,
records its membership API, and proves that it is an internal direct-sum decomposition, computing
its projections.  Scalar multiplication by a trivially graded module preserves every homogeneous
piece of any family closed under that action and containing zero (indexed by any type with an
additive `ℤ`-action), any zero-preserving action respects the trivial gradings of two modules,
and every Koszul twist of the trivial grading is the identity.  For an algebra,
`TauCeti.RingTheory.GradedAlgebra.Trivial` makes it a `GradedAlgebra`.

## Main definitions

* `TauCeti.trivialGrading`: the integer grading with the whole module in degree zero.

## Main results

* `TauCeti.mem_trivialGrading_iff`: an element has degree `p` exactly when `p = 0` or it is zero.
* `TauCeti.instDecompositionTrivialGrading`: the trivial grading is an internal grading.
* `TauCeti.proj_trivialGrading`: its degree projection is the identity in degree zero and zero in
  every other degree.
* `TauCeti.instGradedSMulTrivialGrading`: a trivially graded module acts compatibly with any
  family of scalar-stable sets containing zero.
* `TauCeti.instGradedSMulTrivialGradings`: a zero-preserving scalar action respects the trivial
  gradings of two modules.
* `TauCeti.InternalGrading.koszulTwist_ofDecomposition_trivialGrading`: every Koszul twist of the
  trivial grading is the identity.
-/

public section

namespace TauCeti

section Semiring

variable (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]

/-- The trivial integer grading of an `R`-module: all elements have degree zero and every other
homogeneous piece is zero. -/
def trivialGrading (p : ℤ) : Submodule R A :=
  if p = 0 then ⊤ else ⊥

/-- The degree-zero piece of the trivial grading is the whole module. -/
@[simp]
theorem trivialGrading_zero : trivialGrading R A 0 = ⊤ := by
  simp [trivialGrading]

/-- Every nonzero-degree piece of the trivial grading is zero. -/
@[simp]
theorem trivialGrading_eq_bot {p : ℤ} (hp : p ≠ 0) : trivialGrading R A p = ⊥ := by
  simp [trivialGrading, hp]

/-- An element belongs to degree `p` of the trivial grading exactly when `p = 0` or the element
itself is zero. -/
@[simp]
theorem mem_trivialGrading_iff {p : ℤ} {a : A} :
    a ∈ trivialGrading R A p ↔ p = 0 ∨ a = 0 := by
  by_cases hp : p = 0 <;> simp [hp]

/-- The trivial grading of a module is an internal grading: an element is its own degree-zero
component, and all other components vanish. -/
instance instDecompositionTrivialGrading : DirectSum.Decomposition (trivialGrading R A) :=
  DirectSum.Decomposition.ofLinearMap (trivialGrading R A)
    (DirectSum.lof R ℤ (fun p ↦ trivialGrading R A p) 0 ∘ₗ
      (LinearEquiv.ofTop (trivialGrading R A 0) (trivialGrading_zero R A)).symm.toLinearMap)
    (by ext a; simp)
    (by
      refine DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun y ↦ ?_
      by_cases hp : p = 0
      · subst hp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          DirectSum.coeLinearMap_of, DirectSum.lof_eq_of]
        exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofTop_symm_apply _ _))
      · have hy : y = 0 :=
          Subtype.ext (((mem_trivialGrading_iff R A).mp y.property).resolve_left hp)
        simp [hy])

/-- The homogeneous projection for the trivial grading is the identity in degree zero and the
zero map in every other degree. -/
@[simp]
theorem proj_trivialGrading (p : ℤ) (a : A) :
    ((DirectSum.decompose (trivialGrading R A) a) p : A) = if p = 0 then a else 0 := by
  have ha : a ∈ trivialGrading R A 0 := by simp
  split_ifs with hp
  · rw [hp, DirectSum.decompose_of_mem_same _ ha]
  · exact DirectSum.decompose_of_mem_ne _ ha (Ne.symm hp)

/-- Scalar multiplication by a trivially graded module preserves every piece of any family
closed under that action and containing zero, indexed by a type with an additive `ℤ`-action. -/
instance instGradedSMulTrivialGrading {M σ ι : Type*} [Zero M] [SMulWithZero A M]
    [SetLike σ M] [ZeroMemClass σ M] [SMulMemClass σ A M] [AddAction ℤ ι]
    (ℳ : ι → σ) : SetLike.GradedSMul (trivialGrading R A) ℳ where
  smul_mem {p q} a m ha hm := by
    rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
    · simpa using SMulMemClass.smul_mem a hm
    · simp

/-- A scalar action with zero respects the trivial gradings of two modules. -/
instance instGradedSMulTrivialGradings {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    [SMulWithZero A M] : SetLike.GradedSMul (trivialGrading R A) (trivialGrading S M) where
  smul_mem {i j a x} ha hx := by
    rw [mem_trivialGrading_iff] at ha hx ⊢
    rcases ha with rfl | rfl
    · rcases hx with rfl | rfl <;> simp
    · simp

end Semiring

section Ring

/-- Every Koszul twist of the trivial grading, concentrated in degree zero, is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_ofDecomposition_trivialGrading {R M : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] (q : ℤ) :
    (InternalGrading.ofDecomposition (trivialGrading R M)).koszulTwist q = LinearMap.id :=
  LinearMap.ext fun _ ↦ InternalGrading.koszulTwist_apply_of_mem_zero _ (by simp) q

end Ring

end TauCeti
