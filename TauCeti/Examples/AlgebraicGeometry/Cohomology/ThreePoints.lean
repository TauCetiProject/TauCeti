/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Three points in the projective plane becoming collinear

Evaluate the homogeneous forms corresponding to global sections of `𝒪(1)` at
`[1:0:0]`, `[0:1:0]` and `[1:1:t]`. The kernel and cokernel measure the failure of these
points to impose independent conditions. Over a polynomial ring the kernel is zero,
but after specialization at the origin it is a line.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TensorProduct
open TauCeti.SymmetricAlgebra SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.ThreePoints

universe u

variable {R : Type u} [CommRing R]

local notation "H⁰𝒪(1)(" A ")" =>
  Scheme.Modules.Cohomology (Proj.twistingSheaf (homogeneousSubmodule A (Fin 3 → A)) (1 : ℤ)) 0

/-- Coefficients of the linear form corresponding to a global section of `𝒪(1)` on the plane. -/
def coeffEquiv (R : Type u) [CommRing R] : H⁰𝒪(1)(R) ≃ₗ[R] (Fin 3 → R) :=
  (cohomologyZeroTwistingSheafLinearEquiv 1 (Pi.basisFun R (Fin 3))).trans
    (homogeneousSubmoduleOneEquiv R (Fin 3 → R))

theorem coeffEquiv_apply (x : H⁰𝒪(1)(R)) :
    coeffEquiv R x = homogeneousSubmoduleOneEquiv R (Fin 3 → R)
      (cohomologyZeroTwistingSheafLinearEquiv 1 (Pi.basisFun R (Fin 3)) x) :=
  LinearEquiv.trans_apply _

theorem coeffEquiv_symm_apply (x : Fin 3 → R) :
    (coeffEquiv R).symm x = (cohomologyZeroTwistingSheafLinearEquiv 1
      (Pi.basisFun R (Fin 3))).symm ((homogeneousSubmoduleOneEquiv R (Fin 3 → R)).symm x) := by
  rw [coeffEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]

/-- The coefficients recover the degree-one form corresponding to the section. -/
@[simp]
theorem ι_coeffEquiv_apply (x : H⁰𝒪(1)(R)) :
    SymmetricAlgebra.ι R (Fin 3 → R) (coeffEquiv R x) =
      (cohomologyZeroTwistingSheafLinearEquiv 1 (Pi.basisFun R (Fin 3)) x).val := by
  rw [coeffEquiv_apply, ι_homogeneousSubmoduleOneEquiv_apply]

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
  simp +contextual [LinearMap.mem_ker, funext_iff, Fin.forall_fin_succ]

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

/-- The cokernel jumps in dimension at the same parameter as the kernel. -/
theorem finrank_quotient_range_evaluation [DecidableEq K] (t : K) :
    Module.finrank K ((Fin 3 → K) ⧸ LinearMap.range (evaluation t)) =
      if t = 0 then 1 else 0 := by
  rw [LinearMap.finrank_quotient_range_eq_finrank_ker, finrank_ker_evaluation]

/-- The submodule of global sections of `𝒪(1)` whose forms vanish on all three points. -/
def vanishingSections (t : R) : Submodule R H⁰𝒪(1)(R) :=
  LinearMap.ker ((evaluation t).comp (coeffEquiv R).toLinearMap)

-- `LinearMap.ker_comp` holds by `rfl`, so the membership test and `ofSubmodule'` below
-- use `vanishingSections t` directly as the comap of the evaluation kernel along `coeffEquiv R`.
/-- A section vanishes on the three points precisely when its coefficients are in the
evaluation kernel. -/
@[simp]
theorem mem_vanishingSections_iff (t : R) (x : H⁰𝒪(1)(R)) :
    x ∈ vanishingSections t ↔ coeffEquiv R x ∈ LinearMap.ker (evaluation t) := Iff.rfl

/-- Passing to coefficients identifies the vanishing sections with the evaluation kernel. -/
def vanishingSectionsEquiv (t : R) :
    vanishingSections t ≃ₗ[R] LinearMap.ker (evaluation t) :=
  (coeffEquiv R).ofSubmodule' (LinearMap.ker (evaluation t))

@[simp]
theorem vanishingSectionsEquiv_apply (t : R) (x : vanishingSections t) :
    (vanishingSectionsEquiv t x).val = coeffEquiv R x.val :=
  LinearEquiv.ofSubmodule'_apply _ _ _

@[simp]
theorem vanishingSectionsEquiv_symm_apply (t : R) (x : LinearMap.ker (evaluation t)) :
    ((vanishingSectionsEquiv t).symm x).val = (coeffEquiv R).symm x.val :=
  LinearEquiv.ofSubmodule'_symm_apply _ _ _

/-- The dimension of the global sections satisfying all three conditions on a field fibre. -/
theorem finrank_vanishingSections [DecidableEq K] (t : K) :
    Module.finrank K (vanishingSections t) = if t = 0 then 1 else 0 := by
  rw [(vanishingSectionsEquiv t).finrank_eq, finrank_ker_evaluation]

/-- For a regular parameter, only the zero section vanishes on all three points. -/
theorem vanishingSections_eq_bot {t : R} (ht : IsLeftRegular t) :
    vanishingSections t = ⊥ := by
  rw [vanishingSections, LinearMap.ker_comp_of_ker_eq_bot _
    (ker_evaluation_eq_bot ht), LinearEquiv.ker]

/-- For a regular parameter, no function from the base change of the vanishing sections
to the vanishing sections at zero over a nontrivial algebra is surjective.
Taking the parameter to be `X` and the algebra map to be evaluation at zero gives the
specialization at the origin of the polynomial family. -/
theorem not_surjective_tensor_vanishingSections_vanishingSections_zero
    {S : Type*} [CommRing S] [Nontrivial S] [Algebra R S] {t : R} (ht : IsLeftRegular t)
    (f : S ⊗[R] vanishingSections t → vanishingSections (0 : S)) :
    ¬ Function.Surjective f := by
  intro hf
  have : Subsingleton (vanishingSections t) := by
    rw [vanishingSections_eq_bot ht]
    infer_instance
  have := hf.subsingleton
  exact not_subsingleton S
    ((vanishingSectionsEquiv (0 : S)).trans (kerEvaluationZeroEquiv S)).surjective.subsingleton

end TauCeti.AlgebraicGeometry.ThreePoints
