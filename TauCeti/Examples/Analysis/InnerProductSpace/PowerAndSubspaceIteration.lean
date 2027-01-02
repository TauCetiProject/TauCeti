/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceIteration.Basic
public import TauCeti.Analysis.Normed.Operator.PowerIteration
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Checks for power iteration and subspace iteration on `diag(3, 2, 1)`

Let `T` act on a three-dimensional complex inner product space `E` as `diag(3, 2, 1)` in a basis
`b`, that is `T (b i) = dᵢ • b i` with `d = (3, 2, 1)`. The basis need not be orthonormal: power
iteration and subspace iteration for a general operator use no orthogonality between
eigenvectors.

* The eigenvalues of `T` are `3`, `2` and `1`.
* At the level `α = 2` the dominant subspace is the plane spanned by `b 0` and `b 1`, and the
  subdominant subspace is the line of `b 2`.
* Subspace iteration (`Module.End.exists_projectionGap_map_pow_dominantSubspace_le`) applies with
  every `r > 1/2` to every plane `W` not containing `b 2`: the gap between `Tᵏ W` and the plane of
  `b 0` and `b 1` is `O(rᵏ)`.
* Power iteration (`Module.End.exists_norm_inv_pow_smul_pow_apply_sub_le`) applies with `λ = 3`
  and every `r > 2/3`: for every `v`, the vectors `3⁻ᵏ Tᵏ v` lie within `O(rᵏ)` of a vector `u`
  of the eigenspace of `3`, and `u ≠ 0` exactly when the first coordinate of `v` is nonzero.
-/

public section

open Matrix Module End

namespace TauCeti.Examples.PowerAndSubspaceIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : Module.End ℂ E} (b : Basis (Fin 3) ℂ E) (hT : ∀ i, T (b i) = ![(3 : ℂ), 2, 1] i • b i)

include hT

/-- `T` is the operator of the diagonal matrix `diag(3, 2, 1)` in the basis `b`. -/
private theorem eq_toLin_diagonal : T = toLin b b (diagonal ![(3 : ℂ), 2, 1]) := by
  rw [← (b.toMatrix_eq_diagonal_iff b T _).2 hT, toLin_toMatrix]

/-- The eigenvalues of `diag(3, 2, 1)` are `3`, `2` and `1`. -/
theorem hasEigenvalue_iff {μ : ℂ} : T.HasEigenvalue μ ↔ μ = 3 ∨ μ = 2 ∨ μ = 1 := by
  rw [eq_toLin_diagonal b hT, hasEigenvalue_toLin_diagonal_iff, Fin.exists_fin_succ,
    Fin.exists_fin_succ, Fin.exists_fin_one]
  simp [eq_comm]

/-- Every basis vector `b i` is a generalized eigenvector of `T` for `dᵢ`. -/
private theorem mem_maxGenEigenspace (i : Fin 3) : b i ∈ T.maxGenEigenspace (![3, 2, 1] i) :=
  eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (hT i))

/-- At the level `2`, the dominant subspace of `diag(3, 2, 1)` is the plane of `b 0` and `b 1`. -/
theorem dominantSubspace_two : T.dominantSubspace 2 = Submodule.span ℂ {b 0, b 1} := by
  rw [T.dominantSubspace_eq_span_image b.span_eq (mem_maxGenEigenspace b hT)]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i <;> first | exact .inl rfl | exact .inr rfl | norm_num at hi
  · rintro (rfl | rfl)
    exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩]

/-- At the level `2`, the subdominant subspace of `diag(3, 2, 1)` is the line of `b 2`. -/
theorem subdominantSubspace_two : T.subdominantSubspace 2 = Submodule.span ℂ {b 2} := by
  rw [T.subdominantSubspace_eq_span_image b.span_eq (mem_maxGenEigenspace b hT)]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i <;> first | rfl | norm_num at hi
  · rintro rfl
    exact ⟨2, by norm_num, rfl⟩

/-- **Subspace iteration on `diag(3, 2, 1)`.** For every `r > 1/2` and every plane `W` not
containing `b 2`, the gap between `Tᵏ W` and the plane of `b 0` and `b 1` is at most `C rᵏ`. -/
theorem exists_projectionGap_map_pow_le [FiniteDimensional ℂ E] {r : ℝ} (hr : 1 / 2 < r)
    (W : Submodule ℂ E) (hW : Module.finrank ℂ W = 2) (hb : b 2 ∉ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (W.map (T ^ k)).projectionGap (Submodule.span ℂ {b 0, b 1}) ≤ C * r ^ k := by
  rw [← dominantSubspace_two b hT]
  refine T.exists_projectionGap_map_pow_dominantSubspace_le two_pos (fun μ hμ hμ2 ↦ ?_) W ?_ ?_
  · rcases (hasEigenvalue_iff b hT).1 hμ with rfl | rfl | rfl
    · norm_num at hμ2
    · norm_num at hμ2
    · norm_num
      linarith
  · have h := Submodule.finrank_add_eq_of_isCompl (T.isCompl_dominantSubspace_subdominantSubspace 2)
    rw [subdominantSubspace_two b hT, finrank_span_singleton (b.ne_zero 2),
      finrank_eq_card_basis b, Fintype.card_fin] at h
    omega
  · rw [subdominantSubspace_two b hT, Submodule.disjoint_span_singleton' (b.ne_zero 2)]
    exact hb

/-- Every generalized eigenspace of `diag(3, 2, 1)` is an eigenspace. -/
private theorem maxGenEigenspace_eq_eigenspace (μ : ℂ) :
    T.maxGenEigenspace μ = T.eigenspace μ := by
  rw [eq_toLin_diagonal b hT, maxGenEigenspace_toLin_diagonal_eq_eigenspace]

/-- The sum of the generalized eigenspaces of `diag(3, 2, 1)` for the eigenvalues other than `3`
consists of the vectors with first coordinate `0`. -/
private theorem mem_iSup_maxGenEigenspace_ne_three_iff (v : E) :
    v ∈ ⨆ (μ : ℂ) (_ : μ ≠ 3), T.maxGenEigenspace μ ↔ b.repr v 0 = 0 := by
  constructor
  · -- Every generalized eigenspace for `μ ≠ 3` is an eigenspace, whose vectors have first
    -- coordinate `0`.
    intro hv
    have hle : ⨆ (μ : ℂ) (_ : μ ≠ 3), T.maxGenEigenspace μ ≤ LinearMap.ker (b.coord 0) :=
      iSup₂_le fun μ hμ x hx ↦ by
        rw [maxGenEigenspace_eq_eigenspace b hT] at hx
        rw [LinearMap.mem_ker, Basis.coord_apply]
        exact (b.mem_eigenspace_iff_of_apply_eq_smul hT).1 hx 0 (by simpa using hμ.symm)
    simpa only [LinearMap.mem_ker, Basis.coord_apply] using hle hv
  · intro hv
    rw [← b.sum_repr v, Fin.sum_univ_three, hv, zero_smul, zero_add]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.mem_iSup_of_mem (2 : ℂ) <| Submodule.mem_iSup_of_mem (by norm_num) <|
        mem_maxGenEigenspace b hT 1
    · exact Submodule.mem_iSup_of_mem (1 : ℂ) <| Submodule.mem_iSup_of_mem (by norm_num) <|
        mem_maxGenEigenspace b hT 2

/-- **Power iteration on `diag(3, 2, 1)`.** For every `r > 2/3` and every `v` there is a vector
`u` of the eigenspace of `3` with `‖3⁻ᵏ Tᵏ v - u‖ ≤ C rᵏ` for every `k`, and `u ≠ 0` exactly when
the first coordinate of `v` is nonzero. -/
theorem exists_norm_inv_pow_smul_pow_apply_sub_le {r : ℝ} (hr : 2 / 3 < r) (v : E) :
    ∃ u ∈ T.eigenspace 3, (u ≠ 0 ↔ b.repr v 0 ≠ 0) ∧
      ∃ C : ℝ, ∀ k : ℕ, ‖(3 : ℂ)⁻¹ ^ k • (T ^ k) v - u‖ ≤ C * r ^ k := by
  have := b.finiteDimensional_of_finite
  obtain ⟨u, hu, hiff, C, hC⟩ := T.exists_norm_inv_pow_smul_pow_apply_sub_le three_ne_zero
    (maxGenEigenspace_eq_eigenspace b hT 3)
    (fun μ hμ hμ3 ↦ by
      rcases (hasEigenvalue_iff b hT).1 hμ with rfl | rfl | rfl
      · exact absurd rfl hμ3
      all_goals norm_num; linarith) v
  exact ⟨u, hu, by rw [hiff, mem_iSup_maxGenEigenspace_ne_three_iff b hT], C, hC⟩

end TauCeti.Examples.PowerAndSubspaceIteration
