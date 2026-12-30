/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.Subgroup.Torus.Stabilizer
import TauCeti.Algebra.Lie.Abelian
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic

/-!
# Checks: the Lie algebra `𝔬(2)` is a line

The Lie algebra of the orthogonal group `O(2)`, the unitary subgroup of `GL₂(ℝ)` with its structure
of a compact Lie group, consists of the skew-symmetric real `2 × 2` matrices. Such a matrix is
determined by its upper right entry, which is arbitrary, so `𝔬(2)` has dimension one
(`TauCeti.Examples.OrthogonalTwo.finrank_model`) and is abelian
(`TauCeti.Examples.OrthogonalTwo.isLieAbelian_groupLieAlgebra`), although `O(2)` is not commutative.
-/

public section

noncomputable section

open Matrix Module
open scoped Manifold Matrix.Norms.Operator

namespace TauCeti.Examples.OrthogonalTwo

open TauCeti.Lie

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A skew-symmetric real `2 × 2` matrix is determined by its upper right entry, which is
arbitrary. -/
private theorem nonempty_linearEquiv_model : Nonempty (ℝ ≃ₗ[ℝ] Model) := by
  have hmem (A : Matrix (Fin 2) (Fin 2) ℝ) :
      (unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (unitarySubgroup (GL (Fin 2) ℝ)) ↔ Aᴴ = -A :=
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg A
  have hskew (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᴴ = -A) (h : A 0 1 = 0) : A = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial] at hA
    refine ext_of_lt_of_transpose_eq_neg hA (by simp)
      (diag_eq_zero_of_transpose_eq_neg hA fun x hx ↦ by linarith) (fun _ ↦ rfl) fun i j hij ↦ ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact h
  let φ : Model →ₗ[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ 0 1) ∘ₗ
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).toLinearEquiv.toLinearMap ∘ₗ
      Submodule.subtype _
  have hφ (X : Model) : φ X = unitsLieAlgebraLieEquiv X.val 0 1 := rfl
  refine ⟨(LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).2 fun X hX ↦ ?_,
    fun c ↦ ?_⟩).symm⟩
  · have hA := (hmem (unitsLieAlgebraLieEquiv X.val)).1
      (by rw [LieEquiv.symm_apply_apply]; exact X.property)
    exact Subtype.ext (unitsLieAlgebraLieEquiv.injective ((hskew _ hA hX).trans (map_zero _).symm))
  · refine ⟨⟨unitsLieAlgebraLieEquiv.symm !![0, c; -c, 0], (hmem _).2 ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [hφ, LieEquiv.apply_symm_apply]
      simp

end LieAlgebra

/-- **`𝔬(2)` is a line.** -/
theorem finrank_model : finrank ℝ Model = 1 :=
  let ⟨e⟩ := nonempty_linearEquiv_model
  e.finrank_eq.symm.trans (finrank_self ℝ)

/-- **`𝔬(2)` is abelian**, being a line. -/
theorem isLieAbelian_groupLieAlgebra :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :=
  let ⟨e⟩ := nonempty_linearEquiv_model
  isLieAbelian_of_linearEquiv_self (R := ℝ)
    (L := GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) e

end TauCeti.Examples.OrthogonalTwo
