/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Algebra.Star.Grading.Clifford
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex
public import TauCeti.Analysis.CStarAlgebra.Module.FredholmPair

/-!
# The degenerate graded Fredholm pair on `ℂ^(1|1)`

For `A = ℂ`, the Hilbert space `ℂ²` graded by `diag(1, -1)` is the graded module `ℂ^(1|1)`. The
swap `F = [[0, 1], [1, 0]]` is odd, self-adjoint and squares to `1`, so `(ℂ^(1|1), F)` is a
degenerate graded Fredholm pair; `F` is injective, so both its kernels, on the even and on the
odd summand, vanish. The matrices are `TauCeti.Clifford₂.gradingOp` and `TauCeti.Clifford₂.e₁`,
acting on `EuclideanSpace ℂ (Fin 2)` through `Matrix.toEuclideanCLM`.
-/

public section

open CStarModule TauCeti.Clifford₂
open scoped ComplexOrder

namespace TauCeti.FredholmPairExample

/-- `2 × 2` complex matrices as adjointable operators on the Hilbert `ℂ`-module `ℂ²`. -/
noncomputable def toAdjointable :
    Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ]
      AdjointableMap ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  Matrix.toEuclideanCLM.trans AdjointableMap.starAlgEquivContinuousLinearMapComplex.symm

/-- The grading operator `diag(1, -1)` of `ℂ^(1|1)`, a self-adjoint unitary. -/
noncomputable def gradingUnitary :
    unitary (AdjointableMap ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) :=
  ⟨toAdjointable gradingOp, by
    rw [Unitary.mem_iff, ← map_star, isSelfAdjoint_gradingOp.star_eq, ← map_mul,
      gradingOp_mul_self, map_one, and_self]⟩

theorem isSelfAdjoint_gradingUnitary :
    IsSelfAdjoint (gradingUnitary : AdjointableMap ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))) :=
  isSelfAdjoint_gradingOp.map toAdjointable

/-- The grading of `ℂ^(1|1)`. -/
noncomputable def grading :
    CStarModuleGrading (StarGrading.trivial ℂ) (EuclideanSpace ℂ (Fin 2)) :=
  CStarModuleGrading.ofSelfAdjointUnitary gradingUnitary isSelfAdjoint_gradingUnitary

/-- `ℂ²` is countably generated over `ℂ`: a countable dense subset generates it. -/
theorem isCountablyGenerated : IsCountablyGenerated ℂ (EuclideanSpace ℂ (Fin 2)) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℂ (Fin 2))
  exact isCountablyGenerated_iff.mpr
    ⟨s, hs, hd.mono fun x hx ↦ Submodule.subset_span ⟨1, x, hx, one_smul ℂ x⟩⟩

theorem toAdjointable_e₁_mem_odd : toAdjointable e₁ ∈ grading.operatorGrading.odd := by
  rw [grading, CStarModuleGrading.operatorGrading_ofSelfAdjointUnitary,
    StarGrading.mem_odd_ofSelfAdjointUnitary_iff]
  have h : gradingOp * e₁ = -(e₁ * gradingOp) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e₁_def, gradingOp_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [gradingUnitary]
  rw [← map_mul, ← map_mul, ← map_neg, h]

/-- The degenerate graded Fredholm pair `(ℂ^(1|1), F)` with `F = [[0, 1], [1, 0]]`. -/
noncomputable def swapPair :
    GradedFredholmPair (StarGrading.trivial ℂ) (EuclideanSpace ℂ (Fin 2)) :=
  .ofDegenerate grading (toAdjointable e₁) isCountablyGenerated toAdjointable_e₁_mem_odd
    (isSelfAdjoint_e₁.map toAdjointable) (by rw [← map_mul, e₁_mul_self, map_one])

/-- The swap pair on `ℂ^(1|1)` is degenerate. -/
example : swapPair.IsDegenerate :=
  GradedFredholmPair.isDegenerate_ofDegenerate _ _ _ _

/-- Both kernels of the swap vanish: its operator is injective. -/
example : Function.Injective swapPair.op := by
  have h : swapPair.op * swapPair.op = 1 :=
    (GradedFredholmPair.isDegenerate_ofDegenerate _ _ _ _).op_mul_self
  exact Function.LeftInverse.injective (g := swapPair.op) fun x ↦ by
    simpa using DFunLike.congr_fun h x

end TauCeti.FredholmPairExample
