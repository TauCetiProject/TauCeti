/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
public import TauCeti.Analysis.Matrix.UnitaryGroup.ColumnProjector
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# The eigenprojectors of a self-adjoint matrix, in the order of the eigenvalues

Let `A` be a self-adjoint `n × n` matrix over `ℝ` or `ℂ` with the eigenvalues
`λ₁ ≥ ⋯ ≥ λₙ` (`selfAdjoint.orderedEigenvalues`). This file studies the family
`selfAdjoint.orderedEigenprojector A` of the orthogonal projections `Pᵢ` onto the eigenspaces of
the `λᵢ`, as elements of the real space of self-adjoint matrices. Unlike a unitary matrix of
eigenvectors, which is determined at best up to phases, the eigenprojectors are functions of `A`.
They are measurable (`selfAdjoint.measurable_orderedEigenprojector`), and conjugating `A` by a
unitary matrix conjugates them (`selfAdjoint.orderedEigenprojector_selfAdjointConj`).

If the eigenvalues are distinct, then `Pᵢ` is the rank-one projection onto the `i`-th column of any
unitary matrix `U` with `A = U diag(λ) U⋆`
(`selfAdjoint.orderedEigenprojector_eq_columnProjector`,
`selfAdjoint.rank_orderedEigenprojector`), and `A = ∑ᵢ λᵢ Pᵢ`
(`selfAdjoint.sum_smul_orderedEigenprojector`). If `λᵢ` is a multiple eigenvalue, then `Pᵢ` is the
projection onto its whole eigenspace, so equal eigenvalues have equal eigenprojectors.

## Main definitions

* `selfAdjoint.orderedEigenprojector`: the projection onto the eigenspace of the `i`-th largest
  eigenvalue.

## Main results

* `selfAdjoint.orderedEigenprojector_selfAdjointConj`: equivariance under unitary conjugation.
* `selfAdjoint.orderedEigenprojector_eq_columnProjector`: for distinct eigenvalues, the
  eigenprojectors are the projections onto the eigenvectors.
* `selfAdjoint.rank_orderedEigenprojector`: for distinct eigenvalues, they have rank one.
* `selfAdjoint.sum_smul_orderedEigenprojector`, `selfAdjoint.sum_coe_orderedEigenprojector`: the
  spectral decomposition and the resolution of the identity.
* `selfAdjoint.measurable_orderedEigenprojector`: the eigenprojectors are measurable functions of
  the matrix, without any assumption on the multiplicities.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup Module.End
open scoped TauCeti.SelfAdjointMatrix

namespace selfAdjoint

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)

/-- The orthogonal projection onto the eigenspace of the `i`-th largest eigenvalue of a self-adjoint
matrix, as a self-adjoint matrix. -/
def orderedEigenprojector (A : Herm) (i : Fin n) : Herm :=
  ⟨(isHermitian_coe A).eigenspaceProjection (orderedEigenvalues A i),
    ((isHermitian_coe A).isStarProjection_eigenspaceProjection _).isSelfAdjoint⟩

/-- The matrix of the `i`-th eigenprojector is the projection onto the eigenspace of the `i`-th
largest eigenvalue. -/
@[simp]
theorem coe_orderedEigenprojector (A : Herm) (i : Fin n) :
    (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) =
      (isHermitian_coe A).eigenspaceProjection (orderedEigenvalues A i) := (rfl)

/-- The `i`-th eigenprojector is the spectral projector for the singleton of the `i`-th largest
eigenvalue. -/
theorem coe_orderedEigenprojector_eq_cfc (A : Herm) (i : Fin n) :
    (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) =
      cfc (Set.indicator {orderedEigenvalues A i} (1 : ℝ → ℝ)) (A : Matrix (Fin n) (Fin n) 𝕜) :=
  (isHermitian_coe A).eigenspaceProjection_eq_cfc_indicator _

/-- The eigenprojectors are self-adjoint and idempotent. -/
theorem isStarProjection_orderedEigenprojector (A : Herm) (i : Fin n) :
    IsStarProjection (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) :=
  (isHermitian_coe A).isStarProjection_eigenspaceProjection _

/-- The `i`-th eigenprojector acts on Euclidean space as the orthogonal projection onto the
eigenspace of the `i`-th largest eigenvalue. -/
theorem toEuclideanLin_orderedEigenprojector (A : Herm) (i : Fin n) :
    toEuclideanLin (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) =
      ((eigenspace (toEuclideanLin (A : Matrix (Fin n) (Fin n) 𝕜))
        (orderedEigenvalues A i : 𝕜)).starProjection :
          EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :=
  (isHermitian_coe A).toEuclideanLin_eigenspaceProjection _

/-- Conjugating a self-adjoint matrix by a unitary matrix conjugates its eigenprojectors. -/
@[simp] theorem orderedEigenprojector_selfAdjointConj (U : unitaryGroup (Fin n) 𝕜) (A : Herm)
    (i : Fin n) :
    orderedEigenprojector (selfAdjointConj U A) i =
      selfAdjointConj U (orderedEigenprojector A i) := by
  ext1
  have hc : ContinuousOn (Set.indicator {orderedEigenvalues A i} (1 : ℝ → ℝ))
      (spectrum ℝ (A : Matrix (Fin n) (Fin n) 𝕜)) :=
    (A : Matrix (Fin n) (Fin n) 𝕜).finite_real_spectrum.continuousOn _
  have hφ : Continuous (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) 𝕜) U) :=
    (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) 𝕜 ↦
      (U : Matrix (Fin n) (Fin n) 𝕜) * M * star (U : Matrix (Fin n) (Fin n) 𝕜)).congr
        fun M ↦ (Unitary.conjStarAlgAut_apply U M).symm
  have hφA : IsSelfAdjoint (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) 𝕜) U A) :=
    (show IsSelfAdjoint (A : Matrix (Fin n) (Fin n) 𝕜) from A.property).map _
  have h := StarAlgHomClass.map_cfc (S := ℝ)
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) 𝕜) U) _
    (A : Matrix (Fin n) (Fin n) 𝕜) hc hφ A.property hφA
  rw [coe_selfAdjointConj_apply, coe_orderedEigenprojector_eq_cfc,
    coe_orderedEigenprojector_eq_cfc, orderedEigenvalues_selfAdjointConj,
    coe_selfAdjointConj_apply]
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
  exact h.symm

/-- The eigenprojectors of a strictly decreasing diagonal matrix are the diagonal matrix units. -/
@[simp]
theorem orderedEigenprojector_selfAdjointDiagonal {d : Fin n → ℝ} (hd : StrictAnti d)
    (i : Fin n) :
    orderedEigenprojector (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) d) i =
      TauCeti.selfAdjointDiagonal (Pi.single i 1) := by
  ext1
  rw [coe_orderedEigenprojector_eq_cfc, orderedEigenvalues_selfAdjointDiagonal hd.antitone,
    TauCeti.coe_selfAdjointDiagonal, TauCeti.coe_selfAdjointDiagonal, cfc_diagonal_ofReal]
  refine congrArg diagonal (funext fun j ↦ congrArg _ ?_)
  simp [Set.indicator_apply, Pi.single_apply, hd.injective.eq_iff]

/-- The eigenprojectors of `U diag(d) U⋆`, for strictly decreasing `d`, are the projections onto
the columns of `U`. -/
theorem orderedEigenprojector_selfAdjointConj_selfAdjointDiagonal {d : Fin n → ℝ}
    (hd : StrictAnti d) (U : unitaryGroup (Fin n) 𝕜) :
    orderedEigenprojector (selfAdjointConj U (TauCeti.selfAdjointDiagonal d)) =
      columnProjector U := by
  ext1 i
  rw [orderedEigenprojector_selfAdjointConj, orderedEigenprojector_selfAdjointDiagonal hd,
    columnProjector_eq_selfAdjointConj]

/-- If the eigenvalues of `A = U diag(λ) U⋆` are distinct, the eigenprojectors of `A` are the
projections onto the columns of `U`, for every choice of the unitary matrix `U` of
eigenvectors. -/
theorem orderedEigenprojector_eq_columnProjector {A : Herm}
    (hA : StrictAnti (orderedEigenvalues A)) {U : unitaryGroup (Fin n) 𝕜}
    (hU : A = selfAdjointConj U (TauCeti.selfAdjointDiagonal (orderedEigenvalues A))) :
    orderedEigenprojector A = columnProjector U := by
  conv_lhs => rw [hU]
  exact orderedEigenprojector_selfAdjointConj_selfAdjointDiagonal hA U

/-- The eigenprojectors of a self-adjoint matrix with distinct eigenvalues have rank one. -/
theorem rank_orderedEigenprojector {A : Herm} (hA : StrictAnti (orderedEigenvalues A))
    (i : Fin n) : (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜).rank = 1 := by
  obtain ⟨U, hU⟩ := exists_selfAdjointConj_diagonal A
  rw [orderedEigenprojector_eq_columnProjector hA hU, rank_columnProjector]

/-- **Spectral decomposition of a self-adjoint matrix with distinct eigenvalues**:
`A = ∑ᵢ λᵢ Pᵢ`. -/
theorem sum_smul_orderedEigenprojector {A : Herm} (hA : StrictAnti (orderedEigenvalues A)) :
    ∑ i, orderedEigenvalues A i • orderedEigenprojector A i = A := by
  obtain ⟨U, hU⟩ := exists_selfAdjointConj_diagonal A
  rw [orderedEigenprojector_eq_columnProjector hA hU, sum_smul_columnProjector]
  exact hU.symm

/-- The eigenprojectors of a self-adjoint matrix with distinct eigenvalues sum to the identity. -/
theorem sum_coe_orderedEigenprojector {A : Herm} (hA : StrictAnti (orderedEigenvalues A)) :
    ∑ i, (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  obtain ⟨U, hU⟩ := exists_selfAdjointConj_diagonal A
  rw [orderedEigenprojector_eq_columnProjector hA hU, sum_coe_columnProjector]

section Measurable

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The `i`-th eigenprojector of `A` is the spectral projector at `0` of `A - λᵢ`. -/
private theorem coe_orderedEigenprojector_eq_cfc_sub (A : Herm) (i : Fin n) :
    (orderedEigenprojector A i : Matrix (Fin n) (Fin n) 𝕜) = cfc (Set.indicator {0} (1 : ℝ → ℝ))
      ((A : Matrix (Fin n) (Fin n) 𝕜) - (orderedEigenvalues A i : 𝕜) • 1) := by
  have hs := (A : Matrix (Fin n) (Fin n) 𝕜).finite_real_spectrum
  rw [(isHermitian_coe A).sub_smul_one_eq_cfc, coe_orderedEigenprojector_eq_cfc]
  refine Eq.trans (congrArg (cfc · _) (funext fun x ↦ ?_))
    (cfc_comp' (Set.indicator {0} (1 : ℝ → ℝ)) (fun x ↦ x - orderedEigenvalues A i) _
      ((hs.image _).continuousOn _) (hs.continuousOn _) A.property)
  simp [Set.indicator_apply, sub_eq_zero]

/-- **Measurability of the eigenprojectors.** The eigenprojectors are Borel measurable functions of
the self-adjoint matrix. They are not continuous where eigenvalues collide. -/
theorem measurable_orderedEigenprojector :
    Measurable (orderedEigenprojector : Herm → Fin n → Herm) := by
  -- The functional calculus is measurable for the Borel σ-algebra of `𝕜`.
  obtain rfl : ‹MeasurableSpace 𝕜› = borel 𝕜 := BorelSpace.measurable_eq
  refine .of_eval fun i ↦ Measurable.subtype_mk ?_
  simp_rw [← coe_orderedEigenprojector, coe_orderedEigenprojector_eq_cfc_sub]
  have hl : Continuous fun A : Herm ↦ (orderedEigenvalues A i : 𝕜) :=
    RCLike.continuous_ofReal.comp ((continuous_apply i).comp continuous_orderedEigenvalues)
  exact (TauCeti.measurable_matrix_cfc_indicator isClosed_singleton).comp
    (continuous_subtypeVal.sub (hl.smul continuous_const)).measurable

end Measurable

end selfAdjoint
