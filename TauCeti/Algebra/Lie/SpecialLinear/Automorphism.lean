/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.Algebra.Lie.Hom
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Neat
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Restricting matrix algebra automorphisms to the special linear Lie algebra

For a projective group acting by conjugation, one can test neatness on all matrices or on
trace-zero matrices. The trace quotient is a trivial representation of dimension one for
nonempty indices. This works even when the characteristic divides the matrix size and the
scalar matrices themselves have trace zero.

* `AlgEquiv.restrictSl` restricts the action to Lie automorphisms. The restriction is
  faithful (`AlgEquiv.restrictSl_injective`) and intertwines the projection along scalars
  when the matrix size is invertible (`AlgEquiv.restrictSl_slProjection`).
* `AlgEquiv.charpoly_eq_charpoly_restrictSl_mul` accounts for the multiplicity of the extra root.
* `AlgEquiv.eigenvalueSubgroup_restrictSl` and `AlgEquiv.isNeat_restrictSl_iff` compare the
  eigenvalue subgroups and neatness over any field.
-/

public section

namespace AlgEquiv

open LieAlgebra.SpecialLinear Polynomial LinearMap.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Restrict matrix algebra automorphisms to Lie automorphisms of the trace-zero matrices. -/
def restrictSl : (Matrix n n R ≃ₐ[R] Matrix n n R) →* (sl n R ≃ₗ⁅R⁆ sl n R) where
  toFun e := e.toLieEquiv.ofSubalgebras _ _ <| LieSubalgebra.map_eq_of_mem _
    (fun X h ↦ mem_sl_iff.mpr ((e.toAlgHom.trace_apply_matrix X).trans (mem_sl_iff.mp h)))
    (fun X h ↦ mem_sl_iff.mpr ((e.symm.toAlgHom.trace_apply_matrix X).trans (mem_sl_iff.mp h)))
  map_one' := LieEquiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := LieEquiv.ext fun _ ↦ Subtype.ext rfl

/-- Restriction acts by the original automorphism on underlying matrices. -/
@[simp]
theorem coe_restrictSl_apply (e : Matrix n n R ≃ₐ[R] Matrix n n R) (A : sl n R) :
    (restrictSl e A : Matrix n n R) = e A := (rfl)

/-- The inverse restriction acts by the inverse matrix automorphism. -/
@[simp]
theorem coe_restrictSl_symm_apply (e : Matrix n n R ≃ₐ[R] Matrix n n R) (A : sl n R) :
    ((restrictSl e).symm A : Matrix n n R) = e.symm A := (rfl)

/-- Restriction is faithful in every characteristic. In size at least two the off-diagonal
matrix units already generate the full matrix algebra. -/
theorem restrictSl_injective :
    Function.Injective (restrictSl (n := n) (R := R)) := by
  intro e f hef
  have hoff (i j : n) (h : i ≠ j) (a : R) :
      e (Matrix.single i j a) = f (Matrix.single i j a) := by
    let A : sl n R := ⟨_, mem_sl_iff.mpr (Matrix.trace_single_eq_of_ne i j a h)⟩
    exact (coe_restrictSl_apply e A).symm.trans (by rw [hef, coe_restrictSl_apply])
  apply AlgEquiv.toLinearMap_injective
  refine Matrix.ext_linearMap R fun i j ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, Matrix.singleLinearMap_apply, AlgEquiv.toLinearMap_apply]
  by_cases hij : i = j
  · subst j
    cases subsingleton_or_nontrivial n with
    | inl h =>
      have ha : Matrix.single i i a = a • (1 : Matrix n n R) := by
        ext j k
        simp [Subsingleton.elim j i, Subsingleton.elim k i]
      simp [ha]
    | inr h =>
      obtain ⟨k, hk⟩ := exists_ne i
      have hd := Matrix.single_mul_single_same (c := a) i k i 1
      rw [mul_one] at hd
      simp only [← hd, map_mul, hoff i k hk.symm, hoff k i hk]
  · exact hoff i j hij _

/-- When the matrix size is invertible, projection along the scalar summand intertwines
the full action with its restriction. -/
theorem restrictSl_slProjection [Invertible (Fintype.card n : R)]
    (e : Matrix n n R ≃ₐ[R] Matrix n n R) (A : Matrix n n R) :
    restrictSl e (TauCeti.slProjection R n A) = TauCeti.slProjection R n (e A) := by
  apply Subtype.ext
  have ht : (e A).trace = A.trace := e.toAlgHom.trace_apply_matrix A
  simp [coe_restrictSl_apply, TauCeti.coe_slProjection, ht]

/-- In positive size the full characteristic polynomial has one more factor of `X - 1`
than the characteristic polynomial on the special linear Lie algebra. -/
theorem charpoly_eq_charpoly_restrictSl_mul [Nonempty n]
    (e : Matrix n n R ≃ₐ[R] Matrix n n R) :
    e.toLinearMap.charpoly = (restrictSl e).toLinearEquiv.toLinearMap.charpoly * (X - 1) := by
  nontriviality R
  let i := (sl n R).toSubmodule.subtype
  let π := Matrix.traceLinearMap n R R
  have hex : Function.Exact i π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, sl_toSubmodule]
  have hi : e.toLinearMap ∘ₗ i = i ∘ₗ (restrictSl e).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun A ↦ (coe_restrictSl_apply e A).symm
  have hπ : π ∘ₗ e.toLinearMap = (1 : Module.End R R) ∘ₗ π :=
    LinearMap.ext fun A ↦ e.toAlgHom.trace_apply_matrix A
  rw [LinearMap.charpoly_eq_mul_of_exact (N := sl n R) (i := i) (π := π)
    (sl n R).toSubmodule.subtype_injective
    Matrix.trace_surjective hex hi hπ, LinearMap.charpoly_one, Module.finrank_self, pow_one]

variable {K : Type*} [Field K]

/-- Passing to trace-zero matrices preserves the subgroup generated by all eigenvalues,
without a splitting or semisimplicity assumption. -/
theorem eigenvalueSubgroup_restrictSl (e : Matrix n n K ≃ₐ[K] Matrix n n K) :
    eigenvalueSubgroup (LinearMap.GeneralLinearGroup.ofLinearEquiv (restrictSl e).toLinearEquiv) =
      eigenvalueSubgroup (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv) := by
  cases isEmpty_or_nonempty n with
  | inl h =>
    rw [Subsingleton.elim (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (restrictSl e).toLinearEquiv) 1, Subsingleton.elim
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv) 1,
      eigenvalueSubgroup_one, eigenvalueSubgroup_one]
  | inr h =>
    have he (z : Kˣ) : Module.End.HasEigenvalue e.toLinearMap (z : K) ↔
        Module.End.HasEigenvalue (restrictSl e).toLinearEquiv.toLinearMap (z : K) ∨ z = 1 := by
      simp only [Module.End.hasEigenvalue_iff_isRoot_charpoly,
        charpoly_eq_charpoly_restrictSl_mul e, IsRoot.def, eval_mul, mul_eq_zero,
        eval_sub, eval_X, eval_one, sub_eq_zero, Units.val_eq_one]
    -- Each unit built by `ofLinearEquiv` has the original linear map as its value.
    apply le_antisymm
    · exact eigenvalueSubgroup_le_iff.mpr fun z hz ↦
        mem_eigenvalueSubgroup_of_hasEigenvalue ((he z).mpr (.inl hz))
    · refine eigenvalueSubgroup_le_iff.mpr fun z hz ↦ ?_
      rcases (he z).mp hz with hz' | rfl
      · exact mem_eigenvalueSubgroup_of_hasEigenvalue hz'
      · exact Subgroup.one_mem _

/-- A matrix algebra automorphism acts neatly on the special linear Lie algebra exactly
when it acts neatly on all matrices. -/
theorem isNeat_restrictSl_iff (e : Matrix n n K ≃ₐ[K] Matrix n n K) :
    IsNeat (LinearMap.GeneralLinearGroup.ofLinearEquiv (restrictSl e).toLinearEquiv) ↔
      IsNeat (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv) := by
  rw [isNeat_def, isNeat_def, eigenvalueSubgroup_restrictSl]

end AlgEquiv
