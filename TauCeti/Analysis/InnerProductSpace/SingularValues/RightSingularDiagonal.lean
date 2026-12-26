/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Diagonal modifications in the right singular basis

Let `(vᵢ)` be the right singular basis of a linear map `A` between finite-dimensional inner product
spaces, and let `D` be the diagonal operator with entries `cᵢ` in it. Then `A D` has the singular
values of `|A| D`, which is diagonal in `(vᵢ)` with entries `cᵢ σᵢ(A)`, so the singular values of
`A D` are the numbers `‖cᵢ‖ σᵢ(A)`, listed in nonincreasing order
(`LinearMap.exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis`). Since
`A† A vᵢ = σᵢ(A)² vᵢ`, the trace of `D A† A` is `∑ᵢ cᵢ σᵢ(A)²`
(`LinearMap.trace_toLin_diagonal_rightSingularBasis_comp_adjoint_comp`).
-/

public section

open Module

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Singular values of a diagonal modification.** Let `(vᵢ)` be the right singular basis of `A`
and `D` the diagonal operator with entries `cᵢ` in it. Then the singular values of `A D` are the
numbers `‖cᵢ‖ σᵢ(A)`, listed in nonincreasing order by a permutation `π`. -/
theorem exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis
    (A : E →ₗ[𝕜] F) (c : Fin (finrank 𝕜 E) → 𝕜) :
    ∃ π : Fin (finrank 𝕜 E) ≃ Fin (finrank 𝕜 E), ∀ k : Fin (finrank 𝕜 E),
      (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
        (Matrix.diagonal c)).singularValues k = ‖c (π k)‖ * A.singularValues (π k) := by
  set v := A.rightSingularBasis
  -- `A D` has the singular values of `|A| D`, which is diagonal in `(vᵢ)` with entries `cᵢ σᵢ`
  set d : Fin (finrank 𝕜 E) → 𝕜 := fun i ↦ c i * ((A.singularValues i : ℝ) : 𝕜)
  have hd (i : Fin (finrank 𝕜 E)) : ‖d i‖ = ‖c i‖ * A.singularValues i := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (A.singularValues_nonneg i)]
  have habs : A.operatorAbs ∘ₗ Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal c) =
      Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal d) := by
    refine v.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, comp_apply, Matrix.toLin_diagonal_apply_self,
      map_smul, v, A.operatorAbs_rightSingularBasis, smul_smul, d]
  refine ⟨Tuple.sortDesc fun i ↦ ‖d i‖, fun k ↦ ?_⟩
  rw [singularValues_eq_of_norm_apply_eq (A := A.operatorAbs ∘ₗ _)
      fun x ↦ (A.norm_operatorAbs_apply _).symm, habs,
    Matrix.singularValues_toLin_diagonal v d _ (Tuple.antitone_sortDesc fun i ↦ ‖d i‖), hd]

/-- The trace of `D A† A`, for the diagonal operator `D` with entries `cᵢ` in the right singular
basis of `A`, is `∑ᵢ cᵢ σᵢ(A)²`. -/
theorem trace_toLin_diagonal_rightSingularBasis_comp_adjoint_comp (A : E →ₗ[𝕜] F)
    (c : Fin (finrank 𝕜 E) → 𝕜) :
    trace 𝕜 E (Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
      (Matrix.diagonal c) ∘ₗ adjoint A ∘ₗ A) =
      ∑ i, c i * ((A.singularValues i ^ 2 : ℝ) : 𝕜) := by
  set v := A.rightSingularBasis
  rw [trace_eq_sum_inner _ v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, A.adjoint_comp_self_rightSingularBasis i, map_smul,
    Matrix.toLin_diagonal_apply_self, smul_smul, inner_smul_right, v.inner_eq_one, mul_one,
    mul_comm]

end LinearMap
