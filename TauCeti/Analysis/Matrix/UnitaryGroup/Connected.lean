/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Hermitian logarithms and connectedness of the complex unitary group

Every complex unitary matrix `A` is `exp L` for a skew-Hermitian matrix `L` commuting with every
matrix that commutes with `A`
(`Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup`): take `L = cfc (fun z ↦ arg z * I) A`,
using that the spectrum of `A` lies on the unit circle.
Equivalently, `A = exp (I • H)` for the Hermitian matrix `H = -I • L`
(`Matrix.UnitaryGroup.exists_expUnitary_eq`).
This is an existence theorem for each matrix; it does not choose a globally continuous logarithm.

The existing map `selfAdjoint.expUnitary` is therefore surjective on complex matrices.
Its continuity and the path connectedness of the real vector space of Hermitian matrices give
`PathConnectedSpace (Matrix.unitaryGroup n ℂ)`, and hence connectedness. No nonemptiness
assumption on the finite index type is needed.

The complex special unitary group is path connected as well
(`Matrix.specialUnitaryGroup.instPathConnectedSpace`): multiplying a unitary matrix `U` by the
diagonal matrix `diag(conj (det U), 1, …, 1)` (`Matrix.UnitaryGroup.toSpecialUnitaryAt`) is a
continuous map onto the special unitary group which fixes the special unitary matrices.

## Provenance

The unitary logarithm `Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup` is the general
core of `New.exists_expU_eq_maxCompactU`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from the maximal compact subgroup `K_ε` to arbitrary
complex unitary matrices.

## References

* Brian C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition,
  Springer GTM 222, 2015, Chapter 1 (the classical matrix groups).
-/

public section

noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every unitary matrix `A ∈ Matrix.unitaryGroup n ℂ` is `NormedSpace.exp L` for a
skew-Hermitian matrix `L` (`Lᴴ = -L`) that commutes with every matrix `B` commuting
with `A`. -/
theorem exists_skewHermitian_exp_eq_of_mem_unitaryGroup
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    ∃ L : Matrix n n ℂ, Lᴴ = -L ∧ NormedSpace.exp L = A ∧
      ∀ B : Matrix n n ℂ, Commute A B → Commute L B := by
  let L : Matrix n n ℂ := cfc (fun z : ℂ ↦ (z.arg : ℂ) * Complex.I) A
  have h_skew : Lᴴ = -L := by
    simp [L, ← Matrix.star_eq_conjTranspose, ← cfc_star, cfc_neg]
  have h_exp : ∀ z ∈ spectrum ℂ A, Complex.exp ((z.arg : ℂ) * Complex.I) = z := fun z hz ↦ by
    have h_norm : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary hA hz
    simpa [h_norm] using Complex.norm_mul_exp_arg_mul_I z
  have h_exp_log : NormedSpace.exp L = A := by
    rw [← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' (hf := (Matrix.finite_spectrum A).continuousOn _) Complex.exp,
      cfc_congr h_exp, cfc_id' ℂ A]
  refine ⟨L, h_skew, h_exp_log, fun B hAB ↦ hAB.cfc ?_ _⟩
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits (⟨A, hA⟩ : unitaryGroup n ℂ)
  have hu : (u : Matrix n n ℂ) = A := Unitary.val_toUnits_apply _
  have hu_inv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star A := by
    rw [← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  rw [← hu_inv]
  exact (hu.symm ▸ hAB).units_inv_left

end Matrix

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex unitary matrix is the exponential of `I` times a Hermitian matrix,
using Mathlib's exponential map from selfadjoint elements to unitary elements. -/
theorem exists_expUnitary_eq (g : unitaryGroup n ℂ) :
    ∃ H : selfAdjoint (Matrix n n ℂ), selfAdjoint.expUnitary H = g := by
  obtain ⟨L, hL, hexp, -⟩ := exists_skewHermitian_exp_eq_of_mem_unitaryGroup g.property
  refine ⟨⟨-Complex.I • L, ?_⟩, Subtype.ext ?_⟩
  · rw [selfAdjoint.mem_iff, star_smul, Matrix.star_eq_conjTranspose, hL]
    simp
  · rw [selfAdjoint.expUnitary_coe, smul_smul]
    simpa using hexp

/-- The complex unitary matrix group is path connected, including in dimension zero. -/
instance instPathConnectedSpace : PathConnectedSpace (unitaryGroup n ℂ) :=
  Function.Surjective.pathConnectedSpace (fun g => exists_expUnitary_eq g)
    selfAdjoint.continuous_expUnitary

end Matrix.UnitaryGroup

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex special unitary matrix group is path connected, including in dimension zero. -/
instance instPathConnectedSpace : PathConnectedSpace (specialUnitaryGroup n ℂ) := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · -- Over an empty index type there is only one matrix.
    have : Subsingleton (specialUnitaryGroup n ℂ) :=
      ⟨fun A B ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Function.Surjective.pathConnectedSpace (f := fun _ : unitaryGroup n ℂ ↦ 1)
      (fun A ↦ ⟨1, Subsingleton.elim _ _⟩) continuous_const
  -- Multiply `U` by `diag(conj (det U), 1, …, 1)`, which corrects its determinant to `1` and
  -- fixes the special unitary matrices.
  exact Function.Surjective.pathConnectedSpace (f := UnitaryGroup.toSpecialUnitaryAt i₀)
    (fun A ↦ ⟨⟨A, (mem_specialUnitaryGroup_iff.1 A.property).1⟩,
      Subtype.ext (UnitaryGroup.toSpecialUnitaryAt_of_det_eq_one i₀
        (mem_specialUnitaryGroup_iff.1 A.property).2)⟩)
    (UnitaryGroup.continuous_toSpecialUnitaryAt i₀)

end Matrix.specialUnitaryGroup
