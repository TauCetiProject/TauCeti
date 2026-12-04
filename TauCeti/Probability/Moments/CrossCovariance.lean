/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cross-covariance matrices of random vectors

Two random vectors `U` and `V` with values in Euclidean spaces have the cross-covariance matrix
`S` when `cov[⟪a, U⟫, ⟪b, V⟫] = ⟪a, S b⟫` for all fixed vectors `a` and `b`. This file develops
the algebra of this predicate for square-integrable random vectors: it is symmetric up to
transposition, additive in each argument, and transforms by `L S` and `S Lᵀ` when a matrix `L` is
applied to the first or the second vector. A matrix that is the cross-covariance of a random
vector with itself is the covariance matrix of its law, hence positive semidefinite.

## Main definitions

* `TauCeti.HasCrossCov P U V S`: the random vectors `U` and `V` have the cross-covariance matrix
  `S` under `P`.

## Main results

* `TauCeti.HasCrossCov.symm`, `TauCeti.HasCrossCov.add_left`, `TauCeti.HasCrossCov.sub_left`,
  `TauCeti.HasCrossCov.add_right`, `TauCeti.HasCrossCov.sub_const_left`: the bilinearity of the
  cross-covariance.
* `TauCeti.HasCrossCov.map_left` and `TauCeti.HasCrossCov.map_right`: applying a matrix to either
  random vector.
* `TauCeti.HasCrossCov.eq_covMatrix_map` and `TauCeti.HasCrossCov.posSemidef`: the
  cross-covariance of a square-integrable random vector with itself is the covariance matrix of its
  law, hence positive semidefinite.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {U U' : Ω → EuclideanSpace ℝ m} {V V' : Ω → EuclideanSpace ℝ n} {S S' : Matrix m n ℝ}

omit [DecidableEq m] in
/-- The random vectors `U` and `V` have the cross-covariance matrix `S`:
`cov[⟪a, U⟫, ⟪b, V⟫] = ⟪a, S b⟫` for all fixed vectors `a` and `b`. -/
@[expose] def HasCrossCov (P : Measure Ω) (U : Ω → EuclideanSpace ℝ m)
    (V : Ω → EuclideanSpace ℝ n) (S : Matrix m n ℝ) : Prop :=
  ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = ⟪a, S.toEuclideanLin b⟫

omit [Fintype m] [DecidableEq m] in
/-- Applying a matrix to a square-integrable random vector gives a square-integrable random
vector. -/
theorem memLp_toEuclideanLin [Fintype p] (L : Matrix p n ℝ) (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ L.toEuclideanLin (V ω)) 2 P :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).comp_memLp' hV

omit [Fintype m] [DecidableEq m] in
/-- The mean of a matrix applied to an integrable random vector is the matrix applied to its
mean. -/
theorem integral_toEuclideanLin [Fintype p] (L : Matrix p n ℝ) (hV : Integrable V P) :
    ∫ ω, L.toEuclideanLin (V ω) ∂P = L.toEuclideanLin (∫ ω, V ω ∂P) :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).integral_comp_comm hV

omit [DecidableEq m] in
/-- Two random vectors have cross-covariance `0` exactly when all their scalar projections are
uncorrelated. -/
theorem hasCrossCov_zero_iff :
    HasCrossCov P U V 0 ↔ ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = 0 := by
  simp [HasCrossCov]

namespace HasCrossCov

/-- The cross-covariance of `V` with `U` is the transpose of that of `U` with `V`. -/
theorem symm (h : HasCrossCov P U V S) : HasCrossCov P V U Sᵀ := fun a b ↦ by
  rw [covariance_comm, h b a, real_inner_comm, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]

omit [DecidableEq m] in
/-- The cross-covariance is additive in the first random vector. -/
theorem add_left [IsFiniteMeasure P] (hU : MemLp U 2 P) (hU' : MemLp U' 2 P)
    (hV : MemLp V 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ U ω + U' ω) V (S + S') := fun a b ↦ by
  have hadd := covariance_add_left (hU.const_inner a) (hU'.const_inner a) (hV.const_inner b)
  simp only [Pi.add_def] at hadd
  simp_rw [inner_add_right]
  rw [hadd, h, h', map_add, LinearMap.add_apply, inner_add_right]

omit [DecidableEq m] in
/-- The cross-covariance of a difference of first random vectors is the difference of their
cross-covariances. -/
theorem sub_left [IsFiniteMeasure P] (hU : MemLp U 2 P) (hU' : MemLp U' 2 P)
    (hV : MemLp V 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ U ω - U' ω) V (S - S') := fun a b ↦ by
  simp_rw [inner_sub_right]
  rw [covariance_fun_sub_left (hU.const_inner a) (hU'.const_inner a) (hV.const_inner b), h, h',
    map_sub, LinearMap.sub_apply, inner_sub_right]

/-- Applying a matrix `L` to the first random vector multiplies the cross-covariance by `L` on
the left. -/
theorem map_left [Fintype p] (L : Matrix p m ℝ) (h : HasCrossCov P U V S) :
    HasCrossCov P (fun ω ↦ L.toEuclideanLin (U ω)) V (L * S) := fun a b ↦ by
  classical
  -- Move `L` across the inner product as its adjoint, the matrix `Lᵀ`.
  have hL : ∀ u, ⟪a, L.toEuclideanLin u⟫ = ⟪Lᵀ.toEuclideanLin a, u⟫ := fun u ↦ by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  simp_rw [hL]
  rw [h, toLpLin_mul_same, LinearMap.comp_apply, hL]

omit [DecidableEq m] in
/-- The cross-covariance is additive in the second random vector. -/
theorem add_right [IsFiniteMeasure P] (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hV' : MemLp V' 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U V' S') :
    HasCrossCov P U (fun ω ↦ V ω + V' ω) (S + S') := by
  classical
  simpa using (add_left hV hV' hU h.symm h'.symm).symm

omit [DecidableEq m] in
/-- Applying a matrix `L` to the second random vector multiplies the cross-covariance by `Lᵀ` on
the right. -/
theorem map_right [Fintype p] [DecidableEq p] (L : Matrix p n ℝ)
    (h : HasCrossCov P U V S) : HasCrossCov P U (fun ω ↦ L.toEuclideanLin (V ω)) (S * Lᵀ) := by
  classical
  simpa using (h.symm.map_left L).symm

/-- The cross-covariance of `G U - K U'` with `V`. -/
theorem map_sub_map_left {m' : Type*} [Fintype m'] [DecidableEq m'] {p : Type*}
    [Fintype p] [IsFiniteMeasure P] {U' : Ω → EuclideanSpace ℝ m'}
    {S' : Matrix m' n ℝ} (G : Matrix p m ℝ) (K : Matrix p m' ℝ) (hU : MemLp U 2 P)
    (hU' : MemLp U' 2 P) (hV : MemLp V 2 P) (h : HasCrossCov P U V S)
    (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ G.toEuclideanLin (U ω) - K.toEuclideanLin (U' ω)) V
      (G * S - K * S') :=
  sub_left (memLp_toEuclideanLin G hU) (memLp_toEuclideanLin K hU') hV (h.map_left G)
    (h'.map_left K)

/-- The cross-covariance of `A U + U'` with `V`. -/
theorem map_add_left [Fintype p] [IsFiniteMeasure P]
    {W : Ω → EuclideanSpace ℝ p} {S' : Matrix p n ℝ} (A : Matrix p m ℝ) (hU : MemLp U 2 P)
    (hW : MemLp W 2 P) (hV : MemLp V 2 P) (h : HasCrossCov P U V S)
    (h' : HasCrossCov P W V S') :
    HasCrossCov P (fun ω ↦ A.toEuclideanLin (U ω) + W ω) V (A * S + S') :=
  add_left (memLp_toEuclideanLin A hU) hW hV (h.map_left A) h'

omit [DecidableEq m] in
/-- Subtracting a constant from the first random vector does not change the cross-covariance. -/
theorem sub_const_left [IsProbabilityMeasure P] (hU : MemLp U 2 P)
    (c : EuclideanSpace ℝ m) (h : HasCrossCov P U V S) : HasCrossCov P (fun ω ↦ U ω - c) V S :=
  fun a b ↦ by
    simp_rw [inner_sub_right]
    rw [covariance_sub_const_left ((hU.const_inner a).integrable one_le_two), h]

/-- A matrix that is the cross-covariance of a square-integrable random vector `U` with itself is
the covariance matrix of the law of `U`. -/
theorem eq_covMatrix_map [IsFiniteMeasure P] {U : Ω → EuclideanSpace ℝ n} {S : Matrix n n ℝ}
    (h : HasCrossCov P U U S) (hU : MemLp U 2 P) : S = covMatrix (P.map U) :=
  toEuclideanLin.injective <| LinearMap.ext fun b ↦
    ext_inner_left ℝ fun a ↦ by rw [← h a b, covariance_inner_eq_inner_covMatrix_map hU]

/-- A matrix that is the cross-covariance of a square-integrable random vector with itself is
positive semidefinite. -/
theorem posSemidef [IsFiniteMeasure P] {U : Ω → EuclideanSpace ℝ n} {S : Matrix n n ℝ}
    (h : HasCrossCov P U U S) (hU : MemLp U 2 P) : S.PosSemidef :=
  h.eq_covMatrix_map hU ▸ posSemidef_covMatrix_map hU

end HasCrossCov

end TauCeti
