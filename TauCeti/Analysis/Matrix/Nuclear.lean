/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix nuclear-norm trace duality, orthogonal additivity, and low-rank decomposition

Matrix specializations of the operator-level nuclear-norm theory from
`TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear`. The nuclear norm of a
rectangular matrix `A : Matrix m n 𝕜` is represented directly as
`TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)` applied to
`A.toEuclideanLin`, matching the convention of `TauCeti.Analysis.Matrix.SingularValues` without
introducing a second definition.

Because `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius` provide competing scoped `Norm`
instances on `Matrix m n 𝕜`, trace-duality theorem statements open `Matrix.Norms.L2Operator`
(so `‖A‖` is the `ℓ²` operator norm and the Frobenius pairing is written explicitly as
`(Aᴴ * B).trace` or `∑ i, ∑ j, conj (A i j) * B i j`), whereas low-rank decomposition
theorem statements open `Matrix.Norms.Frobenius` (so `‖Δ‖` is the Frobenius norm and Frobenius
orthogonality is `⟪Δ₁, Δ₂⟫_𝕜 = 0`).

## Main declarations

* `Matrix.nuclear_toEuclideanLin_conjTranspose`, `Matrix.nuclear_toEuclideanLin_vecMulVec`,
  `Matrix.PosSemidef.nuclear_toEuclideanLin`:
  conjugate-transpose invariance, the nuclear norm of a rank-one outer product, and the nuclear
  norm of a positive semidefinite matrix.
* `Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear`,
  `Matrix.norm_trace_conjTranspose_mul_le_nuclear_mul_l2_opNorm`,
  `Matrix.norm_sum_conj_mul_le_l2_opNorm_mul_nuclear`,
  `Matrix.abs_sum_mul_le_l2_opNorm_mul_nuclear`:
  matrix trace duality `‖tr (Aᴴ B)‖ ≤ ‖A‖ ‖B‖₁` and its entrywise and real forms.
* `Matrix.exists_l2_opNorm_le_one_trace_conjTranspose_mul_eq_nuclear`,
  `Matrix.exists_nuclear_le_one_trace_conjTranspose_mul_eq_l2_opNorm`:
  attainment of matrix trace duality for both the nuclear norm and the `ℓ²` operator norm.
* `Matrix.isGreatest_re_trace_conjTranspose_mul`: the nuclear norm is the greatest real trace
  pairing over the operator-norm unit ball.
* `Matrix.norm_eq_nuclear_of_forall_apply_eq_trace_conjTranspose_mul`: the nuclear norm is the
  dual norm of the `ℓ²` operator norm, for functionals represented in the trace pairing.
* `Matrix.nuclear_toEuclideanLin_add_of_twoSidedOrthogonal`:
  `‖A + B‖₁ = ‖A‖₁ + ‖B‖₁` whenever `Aᴴ * B = 0` and `A * Bᴴ = 0`.
* `Matrix.exists_lowRank_decomposition`:
  Wainwright's low-rank tangent–normal decomposition for matrices of rank at most `r`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 7.4.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Section 10.2.1.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix
open TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {m : Type*} [Fintype m]

/-- Taking the conjugate transpose preserves the nuclear norm of a matrix. -/
theorem nuclear_toEuclideanLin_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    nuclear 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n) Aᴴ.toEuclideanLin =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, nuclear_apply, LinearMap.singularValues_adjoint,
    ← nuclear_apply]

/-- The nuclear norm of a rank-one outer product `u vᴴ` is `‖u‖ * ‖v‖`. -/
@[simp]
theorem nuclear_toEuclideanLin_vecMulVec (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin = ‖u‖ * ‖v‖ := by
  have h : (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
    have hsymm := InnerProductSpace.symm_toEuclideanLin_rankOne u v
    exact ((LinearEquiv.symm_apply_eq toEuclideanLin).mp hsymm).symm
  rw [h, nuclear_rankOne]

open scoped ComplexOrder in
/-- The nuclear norm of a positive semidefinite matrix is the real part of its trace. -/
theorem PosSemidef.nuclear_toEuclideanLin {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n) ρ.toEuclideanLin = RCLike.re ρ.trace := by
  have hpos : ρ.toEuclideanLin.IsPositive := isPositive_toEuclideanLin_iff.mpr hρ
  rw [← ρ.toEuclideanLin.re_trace_operatorAbs, hpos.operatorAbs_eq,
    toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]

/-! ### Trace duality -/

section TraceDuality

open scoped Matrix.Norms.L2Operator

/-- **Matrix trace duality**: `‖(Aᴴ * B).trace‖ ≤ ‖A‖ * ‖B‖₁`. -/
theorem norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤
      ‖A‖ * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  rw [← trace_adjoint_comp_toEuclideanLin, ← opNorm_toEuclideanLin]
  exact norm_trace_adjoint_comp_le_opNorm_mul_nuclear A.toEuclideanLin B.toEuclideanLin

/-- **Matrix trace duality (symmetric form)**: `‖(Aᴴ * B).trace‖ ≤ ‖A‖₁ * ‖B‖`. -/
theorem norm_trace_conjTranspose_mul_le_nuclear_mul_l2_opNorm (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin * ‖B‖ := by
  rw [← trace_adjoint_comp_toEuclideanLin, ← opNorm_toEuclideanLin]
  exact norm_trace_adjoint_comp_le_nuclear_mul_opNorm A.toEuclideanLin B.toEuclideanLin

/-- **Entrywise matrix trace duality**: `‖∑ i, ∑ j, conj (A i j) * B i j‖ ≤ ‖A‖ * ‖B‖₁`. -/
theorem norm_sum_conj_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n 𝕜) :
    ‖∑ i, ∑ j, conj (A i j) * B i j‖ ≤
      ‖A‖ * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  have htr : ∑ i, ∑ j, conj (A i j) * B i j = (Aᴴ * B).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rw [htr]
  exact norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear A B

/-- **Real entrywise matrix trace duality**: `|∑ i, ∑ j, A i j * B i j| ≤ ‖A‖ * ‖B‖₁`. -/
theorem abs_sum_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n ℝ) :
    |∑ i, ∑ j, A i j * B i j| ≤
      ‖A‖ * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) B.toEuclideanLin := by
  simpa only [Real.norm_eq_abs, conj_trivial] using
    norm_sum_conj_mul_le_l2_opNorm_mul_nuclear A B

/-- **Attainment of matrix trace duality for the nuclear norm**: every matrix `B` admits a matrix
`U` with `‖U‖ ≤ 1` and `(Uᴴ * B).trace = ‖B‖₁`. -/
theorem exists_l2_opNorm_le_one_trace_conjTranspose_mul_eq_nuclear (B : Matrix m n 𝕜) :
    ∃ U : Matrix m n 𝕜, ‖U‖ ≤ 1 ∧
      (Uᴴ * B).trace =
        (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin : 𝕜) := by
  obtain ⟨Uop, hU_norm, _, _, hU_tr⟩ :=
    exists_opNorm_le_one_trace_adjoint_comp_eq_nuclear B.toEuclideanLin
  refine ⟨toEuclideanLin.symm Uop, ?_, ?_⟩
  · rw [← opNorm_toEuclideanLin, toEuclideanLin.apply_symm_apply]
    exact hU_norm
  · rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin.apply_symm_apply]
    exact hU_tr

/-- **Attainment of matrix trace duality for the `ℓ²` operator norm**: every matrix `A` admits a
matrix `B` with `‖B‖₁ ≤ 1` and `(Aᴴ * B).trace = ‖A‖`. -/
theorem exists_nuclear_le_one_trace_conjTranspose_mul_eq_l2_opNorm (A : Matrix m n 𝕜) :
    ∃ B : Matrix m n 𝕜,
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin ≤ 1 ∧
      (Aᴴ * B).trace = (‖A‖ : 𝕜) := by
  obtain ⟨Bop, hB_norm, hB_tr⟩ :=
    exists_nuclear_le_one_trace_adjoint_comp_eq_opNorm A.toEuclideanLin
  refine ⟨toEuclideanLin.symm Bop, ?_, ?_⟩
  · rw [toEuclideanLin.apply_symm_apply]
    exact hB_norm
  · rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin.apply_symm_apply, hB_tr,
      opNorm_toEuclideanLin]

/-- **Operator–nuclear trace duality for matrices**: the nuclear norm of `A` is the greatest real
trace pairing `re (tr (Dᴴ A))` over matrices `D` of `ℓ²` operator norm at most one. -/
theorem isGreatest_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    IsGreatest {r : ℝ | ∃ D : Matrix m n 𝕜, ‖D‖ ≤ 1 ∧ RCLike.re (Dᴴ * A).trace = r}
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin) := by
  simpa only [(toEuclideanLin (m := m) (n := n) (𝕜 := 𝕜)).surjective.exists,
    opNorm_toEuclideanLin, trace_adjoint_comp_toEuclideanLin] using
    A.toEuclideanLin.isGreatest_re_trace_adjoint_comp

/-- **The nuclear norm is the dual norm of the `ℓ²` operator norm**: a continuous linear
functional `φ` on matrices represented in the trace pairing by `G`, that is
`φ Z = (Gᴴ * Z).trace` for every `Z`, has norm `‖G‖₁`. In particular this computes the dual norm
`‖fderiv 𝕜 f W‖` of the derivative of a function `f` on matrices with the `ℓ²` operator norm,
from its trace-pairing gradient. -/
theorem norm_eq_nuclear_of_forall_apply_eq_trace_conjTranspose_mul (G : Matrix m n 𝕜)
    {φ : Matrix m n 𝕜 →L[𝕜] 𝕜} (hφ : ∀ Z, φ Z = (Gᴴ * Z).trace) :
    ‖φ‖ = nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) G.toEuclideanLin := by
  refine le_antisymm (φ.opNorm_le_bound (apply_nonneg _ _) fun Z ↦ ?_) ?_
  · rw [hφ]
    exact norm_trace_conjTranspose_mul_le_nuclear_mul_l2_opNorm G Z
  · obtain ⟨U, hU, hUG⟩ := exists_l2_opNorm_le_one_trace_conjTranspose_mul_eq_nuclear G
    have hsymm : (Gᴴ * U).trace = star (Uᴴ * G).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have hφU : ‖φ U‖ = nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) G.toEuclideanLin := by
      rw [hφ, hsymm, norm_star, hUG]
      exact RCLike.norm_of_nonneg (apply_nonneg _ _)
    exact hφU.symm.le.trans (φ.unit_le_opNorm U hU)

end TraceDuality

/-! ### Orthogonal additivity and low-rank decomposition -/

/-- **Orthogonal additivity of the matrix nuclear norm**: if `Aᴴ * B = 0` and `A * Bᴴ = 0`, then
`‖A + B‖₁ = ‖A‖₁ + ‖B‖₁`. -/
theorem nuclear_toEuclideanLin_add_of_twoSidedOrthogonal {A B : Matrix m n 𝕜}
    (h₁ : Aᴴ * B = 0) (h₂ : A * Bᴴ = 0) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (A + B).toEuclideanLin =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin +
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  classical
  have h₁' : LinearMap.adjoint A.toEuclideanLin ∘ₗ B.toEuclideanLin = 0 := by
    rw [← toEuclideanLin_conjTranspose_mul, h₁, map_zero]
  have h₂' : A.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin = 0 := by
    rw [← toEuclideanLin_mul_conjTranspose, h₂, map_zero]
  rw [map_add]
  exact nuclear_add_of_twoSidedOrthogonal h₁' h₂'

section LowRankDecomposition

open scoped Matrix.Norms.Frobenius

/-- **Wainwright's low-rank matrix decomposition**: if `Θ.rank ≤ r`, then every perturbation
`Δ : Matrix m n 𝕜` decomposes as `Δ = Δ₁ + Δ₂` where `Δ₁.rank ≤ 2 * r`, `Θᴴ * Δ₂ = 0`,
`Θ * Δ₂ᴴ = 0`, `⟪Δ₁, Δ₂⟫_𝕜 = 0`,
`‖Θ‖₁ + ‖Δ₂‖₁ - ‖Δ₁‖₁ ≤ ‖Θ + Δ‖₁`, and `‖Δ₁‖₁ ≤ √(2 * r) * ‖Δ‖` (Frobenius norm). -/
theorem exists_lowRank_decomposition {r : ℕ} {Θ : Matrix m n 𝕜}
    (hΘ : Θ.rank ≤ r) (Δ : Matrix m n 𝕜) :
    ∃ Δ₁ Δ₂ : Matrix m n 𝕜,
      Δ₁ + Δ₂ = Δ ∧
      Δ₁.rank ≤ 2 * r ∧
      Θᴴ * Δ₂ = 0 ∧
      Θ * Δ₂ᴴ = 0 ∧
      ⟪Δ₁, Δ₂⟫_𝕜 = 0 ∧
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Θ.toEuclideanLin +
          nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₂.toEuclideanLin -
          nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₁.toEuclideanLin ≤
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (Θ + Δ).toEuclideanLin ∧
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₁.toEuclideanLin ≤
        √(2 * (r : ℝ)) * ‖Δ‖ := by
  classical
  obtain ⟨L₁, L₂, hsum, hrank, h1, h2, htr, hdec, hnuc⟩ :=
    TauCeti.UnitarilyInvariantSeminorm.exists_lowRank_decomposition
      (rank_eq_finrank_range_toEuclideanLin Θ ▸ hΘ) Δ.toEuclideanLin
  refine ⟨toEuclideanLin.symm L₁, toEuclideanLin.symm L₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_add, hsum, toEuclideanLin.symm_apply_apply]
  · rw [rank_eq_finrank_range_toEuclideanLin, LinearEquiv.apply_symm_apply]
    exact hrank
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_conjTranspose_mul, map_zero, LinearEquiv.apply_symm_apply]
    exact h1
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_mul_conjTranspose, map_zero, LinearEquiv.apply_symm_apply]
    exact h2
  · rw [frobenius_inner_eq_trace_conjTranspose_mul, ← trace_adjoint_comp_toEuclideanLin,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact htr
  · rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_add]
    exact hdec
  · rw [LinearEquiv.apply_symm_apply, ← frobenius_toEuclideanLin Δ]
    exact hnuc

end LowRankDecomposition

end Matrix
