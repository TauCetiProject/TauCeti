/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The positive definite cone of self-adjoint matrices

The closure of `TauCeti.SelfAdjointMatrix.posCone` is the positive semidefinite cone.
The real determinant `TauCeti.SelfAdjointMatrix.hdet` is continuous, positive on the cone
and scales by the squared norm of the determinant under congruence.
-/

public section

noncomputable section

namespace TauCeti.SelfAdjointMatrix

open Matrix
open scoped ComplexOrder

variable (𝕜 : Type*) [RCLike 𝕜] (n : Type*)

/-- The cone of positive definite matrices, in the real space of self-adjoint matrices. -/
abbrev posCone : Set (selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :=
  {X | (X : Matrix n n 𝕜).PosDef}

/-- The cone of positive definite matrices as a set. -/
theorem posCone_def :
    posCone 𝕜 n = {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜) |
      (X : Matrix n n 𝕜).PosDef} :=
  (rfl)

variable {𝕜 n}

/-- Membership in the cone is positive definiteness. -/
@[simp]
theorem mem_posCone {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    X ∈ posCone 𝕜 n ↔ (X : Matrix n n 𝕜).PosDef :=
  Iff.rfl

open Filter Set
open scoped Topology in
/-- The closure of the positive-definite cone in the self-adjoint subspace is the
positive-semidefinite cone, also in dimension zero. -/
theorem closure_posCone :
    closure (posCone 𝕜 n) =
      {A : selfAdjoint.submodule ℝ (Matrix n n 𝕜) |
        (A : Matrix n n 𝕜).PosSemidef} := by
  classical
  refine Subset.antisymm
    (closure_minimal (fun _ hA ↦ (mem_posCone.mp hA).posSemidef)
      (isClosed_setOfPred_posSemidef.preimage continuous_subtypeVal)) ?_
  intro A hA
  -- Add a positive multiple of the identity while staying in the self-adjoint subspace.
  let I : selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
    ⟨1, Matrix.isHermitian_one⟩
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t • I + A ∈ posCone 𝕜 n := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Matrix.PosDef.one.smul ht).add_posSemidef hA
  have hcont : Continuous (fun t : ℝ ↦ t • I + A) := by fun_prop
  exact mem_closure_of_tendsto
    ((hcont.tendsto' 0 A (by simp)).mono_left nhdsWithin_le_nhds) hmem

/-! ### The real determinant -/

variable [Fintype n] [DecidableEq n]

/-- The determinant of a self-adjoint matrix, as a real number. -/
def hdet (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : ℝ :=
  RCLike.re (X : Matrix n n 𝕜).det

/-- The defining formula of `hdet`. -/
theorem hdet_def (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    hdet X = RCLike.re (X : Matrix n n 𝕜).det :=
  (rfl)

/-- Over the reals the determinant needs no projection. -/
@[simp]
theorem hdet_real (X : selfAdjoint.submodule ℝ (Matrix n n ℝ)) :
    hdet X = (X : Matrix n n ℝ).det := by
  rw [hdet_def, RCLike.re_to_real]

/-- The determinant of a self-adjoint matrix is the real number `hdet X`. -/
@[simp]
theorem ofReal_hdet (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (hdet X : 𝕜) = (X : Matrix n n 𝕜).det :=
  (selfAdjoint.isHermitian_coe X).ofReal_re_det

/-- The norm of the determinant of a self-adjoint matrix. -/
theorem norm_det_coe (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    ‖(X : Matrix n n 𝕜).det‖ = |hdet X| := by
  rw [← ofReal_hdet, RCLike.norm_ofReal]

/-- The determinant is positive on the cone. -/
theorem hdet_pos {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hX : X ∈ posCone 𝕜 n) : 0 < hdet X := by
  rw [← RCLike.ofReal_pos (K := 𝕜), ofReal_hdet]
  exact (mem_posCone.1 hX).det_pos

/-- The determinant is continuous on the self-adjoint matrices. -/
@[fun_prop]
theorem continuous_hdet : Continuous (hdet (𝕜 := 𝕜) (n := n)) :=
  RCLike.continuous_re.comp continuous_subtypeVal.matrix_det

/-- The congruence by `C` multiplies the determinant by `|det C| ^ 2`. -/
@[simp]
theorem _root_.Matrix.hdet_selfAdjointConjugate (C : Matrix n n 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    hdet (selfAdjointConjugate ℝ C X) = ‖C.det‖ ^ 2 * hdet X := by
  rw [hdet_def, hdet_def, re_det_coe_selfAdjointConjugate_apply]

/-- Congruence by an invertible matrix preserves the cone. -/
theorem selfAdjointConjugate_mem_posCone_iff {C : Matrix n n 𝕜} (hC : C.det ≠ 0)
    {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} :
    selfAdjointConjugate ℝ C X ∈ posCone 𝕜 n ↔ X ∈ posCone 𝕜 n := by
  rw [mem_posCone, mem_posCone, coe_selfAdjointConjugate_apply, ← star_eq_conjTranspose]
  exact ((isUnit_iff_isUnit_det C).2 hC.isUnit).posDef_star_right_conjugate_iff

end TauCeti.SelfAdjointMatrix
