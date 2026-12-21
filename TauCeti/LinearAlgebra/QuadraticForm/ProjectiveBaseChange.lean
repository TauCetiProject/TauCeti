/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.QuadraticForm.FreeBaseChange

/-!
# Scalar extension of quadratic forms on projective modules

A projective module need not have a basis, even for a rank-one lattice over a Dedekind
domain. Pulling back along a splitting of a free presentation lets us use
`QuadraticForm.freeBaseChange` without choosing a basis of the lattice or dividing by two.

* `QuadraticForm.eq_projectiveBaseChange_iff` characterizes the result independently of
  the splitting by its values on `1 ⊗ₜ m`.
* `QuadraticForm.polarBilin_projectiveBaseChange` identifies the full polar with the
  scalar extension of the original pairing, including in residue characteristic two.
* `QuadraticMap.IsometryEquiv.projectiveBaseChange` transports isometries along the
  same scalar extension.

The statements and proofs of the scalar laws adapt the free case in
`TauCeti.LinearAlgebra.QuadraticForm.FreeBaseChange` (revision
`c3f54c2e8b4c61f172fb7429e824067a355e3128`).
-/

public section

noncomputable section

open TensorProduct

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [Module.Projective R N]

namespace QuadraticForm

variable (A) in
/-- Scalar extension of a quadratic form on a projective module along any algebra. -/
def projectiveBaseChange (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  let s := (Module.projective_def.mp (inferInstance : Module.Projective R M)).choose
  (freeBaseChange A (Q.comp (Finsupp.linearCombination R id))).comp (s.baseChange A)

/-- Evaluate the extended form on a pure tensor. -/
@[simp]
theorem projectiveBaseChange_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    Q.projectiveBaseChange A (a ⊗ₜ m) = Q m • (a * a) := by
  have hs := (Module.projective_def.mp (inferInstance : Module.Projective R M)).choose_spec
  simp only [projectiveBaseChange, QuadraticMap.comp_apply, LinearMap.baseChange_tmul,
    freeBaseChange_tmul, hs m]

/-- Restriction to the original vectors recovers the original values in the algebra. -/
theorem projectiveBaseChange_one_tmul (Q : QuadraticForm R M) (m : M) :
    Q.projectiveBaseChange A (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  simp [Algebra.smul_def]

/-- The extension is uniquely determined by its values on the original module. -/
theorem eq_projectiveBaseChange_iff {Q : QuadraticForm R M} {P : QuadraticForm A (A ⊗[R] M)} :
    P = Q.projectiveBaseChange A ↔ ∀ m, P (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  constructor
  · rintro rfl
    exact projectiveBaseChange_one_tmul Q
  · exact fun h ↦ baseChange_ext fun m ↦ (h m).trans (projectiveBaseChange_one_tmul Q m).symm

/-- On a free module the projective construction agrees with free scalar extension. -/
theorem projectiveBaseChange_eq_freeBaseChange {X : Type*} [AddCommGroup X] [Module R X]
    [Module.Free R X] (Q : QuadraticForm R X) :
    Q.projectiveBaseChange A = Q.freeBaseChange A :=
  eq_freeBaseChange_iff.mpr (projectiveBaseChange_one_tmul Q)

/-- When two is invertible this is Mathlib's scalar extension. -/
theorem projectiveBaseChange_eq_baseChange [Invertible (2 : R)] (Q : QuadraticForm R M) :
    Q.projectiveBaseChange A = Q.baseChange A :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by
    rw [baseChange_tmul, mul_one, Algebra.smul_def, mul_one]).symm

variable (A) in
/-- Scalar extension preserves the zero form. -/
@[simp]
theorem projectiveBaseChange_zero : (0 : QuadraticForm R M).projectiveBaseChange A = 0 :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by simp).symm

/-- Scalar extension preserves pointwise addition of forms. -/
@[simp]
theorem projectiveBaseChange_add (Q P : QuadraticForm R M) :
    (Q + P).projectiveBaseChange A = Q.projectiveBaseChange A + P.projectiveBaseChange A :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by
    simp only [add_apply, projectiveBaseChange_one_tmul, map_add]).symm

/-- Scalar extension transports coefficients along the algebra map. -/
@[simp]
theorem projectiveBaseChange_smul (r : R) (Q : QuadraticForm R M) :
    (r • Q).projectiveBaseChange A = algebraMap R A r • Q.projectiveBaseChange A :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by
    simp only [smul_apply, projectiveBaseChange_one_tmul, smul_eq_mul, map_mul]).symm

/-- Scalar extension commutes with pullback along a linear map. -/
theorem projectiveBaseChange_comp (Q : QuadraticForm R N) (f : M →ₗ[R] N) :
    projectiveBaseChange A (Q.comp f) = (Q.projectiveBaseChange A).comp (f.baseChange A) := by
  symm
  apply eq_projectiveBaseChange_iff.mpr
  intro m
  simp [Algebra.smul_def]

/-- Taking the full polar pairing commutes with scalar extension. -/
@[simp]
theorem polarBilin_projectiveBaseChange (Q : QuadraticForm R M) :
    (Q.projectiveBaseChange A).polarBilin = LinearMap.BilinForm.baseChange A Q.polarBilin := by
  ext m n
  simp [QuadraticMap.polar, ← tmul_add, Algebra.smul_def]

end QuadraticForm

namespace QuadraticMap.IsometryEquiv

variable {Q : QuadraticForm R M} {P : QuadraticForm R N}

variable (A) in
/-- Extend an isometry using the tensor product of its underlying equivalence. -/
def projectiveBaseChange (e : Q.IsometryEquiv P) :
    (Q.projectiveBaseChange A).IsometryEquiv (P.projectiveBaseChange A) where
  toLinearEquiv := e.toLinearEquiv.baseChange R A M N
  map_app' x := by
    have h : (P.projectiveBaseChange A).comp
        (e.toLinearEquiv.baseChange R A M N).toLinearMap = Q.projectiveBaseChange A := by
      have he : P.comp e.toLinearEquiv.toLinearMap = Q := QuadraticMap.ext e.map_app
      rw [LinearEquiv.coe_baseChange, ← QuadraticForm.projectiveBaseChange_comp, he]
    exact DFunLike.congr_fun h x

/-- The linear equivalence underlying the extended isometry is scalar extension. -/
@[simp]
theorem projectiveBaseChange_toLinearEquiv (e : Q.IsometryEquiv P) :
    (e.projectiveBaseChange A).toLinearEquiv = e.toLinearEquiv.baseChange R A M N := (rfl)

/-- The extended isometry acts on the module factor of a pure tensor. -/
@[simp]
theorem projectiveBaseChange_tmul (e : Q.IsometryEquiv P) (a : A) (m : M) :
    e.projectiveBaseChange A (a ⊗ₜ m) = a ⊗ₜ e m :=
  LinearEquiv.baseChange_tmul R A M N (e := e.toLinearEquiv) a m

end QuadraticMap.IsometryEquiv
