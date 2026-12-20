/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Three points in the projective plane becoming collinear

Evaluate the homogeneous forms corresponding to global sections of `𝒪(1)` at
`[1:0:0]`, `[0:1:0]` and `[1:1:t]`. The kernel and cokernel measure the failure of these
points to impose independent conditions. Over a polynomial ring the kernel is zero,
but after specialization at the origin it is a line.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Polynomial TensorProduct
open TauCeti.SymmetricAlgebra SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.ThreePoints

universe u

variable {R : Type u} [CommRing R]

local notation "H₀(" A ")" =>
  Scheme.Modules.Cohomology (Proj.twistingSheaf (homogeneousSubmodule A (Fin 3 → A)) (1 : ℤ)) 0

/-- Coefficients of the linear form corresponding to a global section of `𝒪(1)` on the plane. -/
def coeffEquiv (R : Type u) [CommRing R] : H₀(R) ≃ₗ[R] (Fin 3 → R) :=
  (cohomologyZeroTwistingSheafLinearEquiv 1 (Pi.basisFun R (Fin 3))).trans
    (homogeneousSubmoduleOneEquiv R (Fin 3 → R))

@[simp]
theorem coeffEquiv_apply (x : H₀(R)) :
    coeffEquiv R x = homogeneousSubmoduleOneEquiv R (Fin 3 → R)
      (cohomologyZeroTwistingSheafLinearEquiv 1 (Pi.basisFun R (Fin 3)) x) :=
  LinearEquiv.trans_apply _

@[simp]
theorem coeffEquiv_symm_apply (x : Fin 3 → R) :
    (coeffEquiv R).symm x = (cohomologyZeroTwistingSheafLinearEquiv 1
      (Pi.basisFun R (Fin 3))).symm ((homogeneousSubmoduleOneEquiv R (Fin 3 → R)).symm x) := by
  rw [coeffEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]

/-- Evaluation of a linear form at `(1,0,0)`, `(0,1,0)` and `(1,1,t)`. -/
def evaluation (t : R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x := ![x 0, x 1, x 0 + x 1 + t * x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [mul_add, mul_left_comm]

@[simp]
theorem evaluation_apply (t : R) (x : Fin 3 → R) :
    evaluation t x = ![x 0, x 1, x 0 + x 1 + t * x 2] := (rfl)

/-- Only the last coefficient can survive, and it must be killed by the parameter. -/
@[simp high]
theorem mem_ker_evaluation_iff (t : R) (x : Fin 3 → R) :
    x ∈ LinearMap.ker (evaluation t) ↔ x 0 = 0 ∧ x 1 = 0 ∧ t * x 2 = 0 := by
  rw [LinearMap.mem_ker, evaluation_apply, funext_iff, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ]
  grind

/-- The obstruction to interpolation is the discrepancy of the third value modulo `t`. -/
theorem mem_range_evaluation_iff (t : R) (y : Fin 3 → R) :
    y ∈ LinearMap.range (evaluation t) ↔ t ∣ y 2 - (y 0 + y 1) := by
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · rintro ⟨z, hz⟩
    refine ⟨![y 0, y 1, z], ?_⟩
    ext i
    fin_cases i <;> simp [(eq_add_of_sub_eq' hz).symm]

/-- A regular parameter forces all three coefficients to vanish. -/
theorem ker_evaluation_eq_bot {t : R} (ht : IsLeftRegular t) :
    LinearMap.ker (evaluation t) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨h₀, h₁, h₂⟩ := (mem_ker_evaluation_iff t x).mp hx
  have h : x 2 = 0 := ht (h₂.trans (mul_zero _).symm)
  rw [Submodule.mem_bot]
  ext i
  fin_cases i <;> simp [h₀, h₁, h]

/-- At the origin, the third coefficient parametrizes all forms through the three points. -/
def kerEvaluationZeroEquiv (R : Type u) [CommRing R] :
    LinearMap.ker (evaluation (0 : R)) ≃ₗ[R] R where
  toFun x := x.val 2
  invFun z := ⟨![0, 0, z], by simp⟩
  left_inv x := by
    obtain ⟨h₀, h₁, _⟩ := (mem_ker_evaluation_iff _ _).mp x.property
    ext i
    fin_cases i <;> simp [h₀, h₁]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem kerEvaluationZeroEquiv_apply (x : LinearMap.ker (evaluation (0 : R))) :
    kerEvaluationZeroEquiv R x = x.val 2 := (rfl)

@[simp]
theorem kerEvaluationZeroEquiv_symm_apply (z : R) :
    ((kerEvaluationZeroEquiv R).symm z).val = ![0, 0, z] := (rfl)

variable {K : Type u} [Field K]

/-- The dimension jumps precisely on the collinearity locus. -/
theorem finrank_ker_evaluation [DecidableEq K] (t : K) :
    Module.finrank K (LinearMap.ker (evaluation t)) = if t = 0 then 1 else 0 := by
  split_ifs with ht
  · subst t
    rw [(kerEvaluationZeroEquiv K).finrank_eq, Module.finrank_self]
  · rw [ker_evaluation_eq_bot (IsRegular.of_ne_zero ht).left, finrank_bot]

/-- The two-term evaluation complex has Euler characteristic zero on every fibre. -/
theorem finrank_quotient_range_evaluation_eq_finrank_ker (t : K) :
    Module.finrank K ((Fin 3 → K) ⧸ LinearMap.range (evaluation t)) =
      Module.finrank K (LinearMap.ker (evaluation t)) := by
  have h : (evaluation t).index = 0 := by
    rw [LinearMap.index_eq_of_finiteDimensional, sub_self]
  rw [LinearMap.index_eq_finrank_sub, sub_eq_zero, Nat.cast_inj] at h
  exact h.symm

/-- The submodule of global sections of `𝒪(1)` whose forms vanish on all three points. -/
def vanishingSections (t : R) : Submodule R H₀(R) :=
  LinearMap.ker ((evaluation t).comp (coeffEquiv R).toLinearMap)

/-- A section vanishes on the three points precisely when its coefficients are in the
evaluation kernel. -/
@[simp]
theorem mem_vanishingSections_iff (t : R) (x : H₀(R)) :
    x ∈ vanishingSections t ↔ coeffEquiv R x ∈ LinearMap.ker (evaluation t) := Iff.rfl

/-- Passing to coefficients identifies the vanishing sections with the evaluation kernel. -/
def vanishingSectionsEquiv (t : R) :
    vanishingSections t ≃ₗ[R] LinearMap.ker (evaluation t) :=
  Submodule.comap_equiv_self_of_inj_of_le (p := LinearMap.ker (evaluation t))
    (f := (coeffEquiv R).toLinearMap)
    (coeffEquiv R).injective (by rw [LinearEquiv.range]; exact le_top)

@[simp]
theorem vanishingSectionsEquiv_apply (t : R) (x : vanishingSections t) :
    (vanishingSectionsEquiv t x).val = coeffEquiv R x.val := by
  -- The comap equivalence uses LinearEquiv.ofBijective on the codomain restriction
  -- of the coefficient map composed with the subtype inclusion, so taking val forgets both.
  rfl

@[simp]
theorem vanishingSectionsEquiv_symm_apply (t : R) (x : LinearMap.ker (evaluation t)) :
    ((vanishingSectionsEquiv t).symm x).val = (coeffEquiv R).symm x.val := by
  apply (coeffEquiv R).injective
  rw [← vanishingSectionsEquiv_apply t, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The dimension of the global sections satisfying all three conditions on a field fibre. -/
theorem finrank_vanishingSections [DecidableEq K] (t : K) :
    Module.finrank K (vanishingSections t) = if t = 0 then 1 else 0 := by
  rw [(vanishingSectionsEquiv t).finrank_eq, finrank_ker_evaluation]

/-- Over the polynomial base no nonzero linear form vanishes along the family. -/
theorem vanishingSections_X (R : Type u) [CommRing R] :
    vanishingSections (X : R[X]) = ⊥ := by
  rw [vanishingSections, LinearMap.ker_comp_of_ker_eq_bot _
    (ker_evaluation_eq_bot isRegular_X.left), LinearEquiv.ker]

/-- At the origin even an arbitrary map from the scalar extension of the global kernel
cannot surject onto the fibre kernel. In particular this rules out surjectivity of the
comparison induced by specializing coefficients. -/
theorem not_surjective_tensor_vanishingSections_X_vanishingSections_zero
    (R : Type u) [CommRing R] [Nontrivial R] :
    letI := (evalRingHom (0 : R)).toAlgebra
    ∀ f : R ⊗[R[X]] vanishingSections (X : R[X]) → vanishingSections (0 : R),
      ¬ Function.Surjective f := by
  let := (evalRingHom (0 : R)).toAlgebra
  intro f hf
  have : Subsingleton (vanishingSections (X : R[X])) := by
    rw [vanishingSections_X]
    infer_instance
  have := hf.subsingleton
  exact not_subsingleton R
    ((vanishingSectionsEquiv (0 : R)).trans (kerEvaluationZeroEquiv R)).surjective.subsingleton

end TauCeti.AlgebraicGeometry.ThreePoints
