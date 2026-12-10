/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose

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

* `TauCeti.hasCrossCov_iff`: the defining property; `TauCeti.exists_hasCrossCov` and
  `TauCeti.HasCrossCov.unique`: two square-integrable random vectors have a unique
  cross-covariance matrix.
* `ProbabilityTheory.IndepFun.hasCrossCov_zero`: independent square-integrable random vectors are
  uncorrelated.
* `TauCeti.HasCrossCov.symm`, `TauCeti.HasCrossCov.add_left`, `TauCeti.HasCrossCov.sub_left`,
  `TauCeti.HasCrossCov.add_right`, `TauCeti.HasCrossCov.sub_right`,
  `TauCeti.HasCrossCov.sub_const_left`, `TauCeti.HasCrossCov.sub_const_right`: the bilinearity of
  the cross-covariance.
* `TauCeti.HasCrossCov.map_left` and `TauCeti.HasCrossCov.map_right`: applying a matrix to either
  random vector.
* `TauCeti.HasCrossCov.eq_covMatrix_map` and `TauCeti.HasCrossCov.posSemidef`: the
  cross-covariance of a square-integrable random vector with itself is the covariance matrix of its
  law, hence positive semidefinite.
* `TauCeti.HasCrossCov.integral_inner`: the mean of `⟪U, V⟫` is the trace of the cross-covariance
  plus the inner product of the means; `TauCeti.HasCrossCov.integral_norm_add_sq`: if `U` is
  centred and uncorrelated with `V`, then `E ‖U + V‖² = E ‖U‖² + E ‖V‖²`.
* `TauCeti.hasCrossCov_affineMap_pi_zero`: a random vector uncorrelated with each member of a finite
  family is uncorrelated with every affine function of the family.
* `Matrix.memLp_toEuclideanLin` and `Matrix.integral_toEuclideanLin`: applying a matrix to a
  random vector preserves `L^q` membership and commutes with the mean.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {U U' : Ω → EuclideanSpace ℝ m} {V V' : Ω → EuclideanSpace ℝ n} {S S' : Matrix m n ℝ}

namespace Matrix

omit [Fintype m] [DecidableEq m] in
/-- Applying a matrix to a random vector in `L^q` gives a random vector in `L^q`. -/
theorem memLp_toEuclideanLin [Fintype p] {q : ℝ≥0∞} (L : Matrix p n ℝ) (hV : MemLp V q P) :
    MemLp (fun ω ↦ L.toEuclideanLin (V ω)) q P :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).comp_memLp' hV

omit [Fintype m] [DecidableEq m] in
/-- The mean of a matrix applied to an integrable random vector is the matrix applied to its
mean. -/
theorem integral_toEuclideanLin [Fintype p] (L : Matrix p n ℝ) (hV : Integrable V P) :
    ∫ ω, L.toEuclideanLin (V ω) ∂P = L.toEuclideanLin (∫ ω, V ω ∂P) :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).integral_comp_comm hV

end Matrix

namespace TauCeti

omit [DecidableEq m] in
/-- The random vectors `U` and `V` have the cross-covariance matrix `S`:
`cov[⟪a, U⟫, ⟪b, V⟫] = ⟪a, S b⟫` for all fixed vectors `a` and `b`. -/
def HasCrossCov (P : Measure Ω) (U : Ω → EuclideanSpace ℝ m)
    (V : Ω → EuclideanSpace ℝ n) (S : Matrix m n ℝ) : Prop :=
  ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = ⟪a, S.toEuclideanLin b⟫

omit [DecidableEq m] in
/-- The defining property of the cross-covariance matrix. -/
theorem hasCrossCov_iff : HasCrossCov P U V S ↔
    ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = ⟪a, S.toEuclideanLin b⟫ :=
  Iff.rfl

omit [DecidableEq m] in
/-- Two random vectors have cross-covariance `0` exactly when all their scalar projections are
uncorrelated. -/
theorem hasCrossCov_zero_iff :
    HasCrossCov P U V 0 ↔ ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = 0 := by
  simp [hasCrossCov_iff]

omit [DecidableEq m] in
/-- Two square-integrable random vectors have a cross-covariance matrix: its entry `(i, j)` is
the covariance of the coordinates `U i` and `V j`. -/
theorem exists_hasCrossCov [IsFiniteMeasure P] (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∃ S, HasCrossCov P U V S := by
  classical
  refine ⟨.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P], fun a b ↦ ?_⟩
  have hUi i : MemLp (fun ω ↦ U ω i * a i) 2 P := by
    simpa [EuclideanSpace.inner_single_left, mul_comm] using
      hU.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (a i))
  have hVj j : MemLp (fun ω ↦ V ω j * b j) 2 P := by
    simpa [EuclideanSpace.inner_single_left, mul_comm] using
      hV.const_inner (𝕜 := ℝ) (EuclideanSpace.single j (b j))
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [covariance_fun_sum_fun_sum hUi hVj]
  simp [covariance_mul_const_left, covariance_mul_const_right, ofLp_toLpLin, mulVec, dotProduct,
    Finset.sum_mul, mul_right_comm _ (a _)]

omit [DecidableEq m] in
/-- Independent square-integrable random vectors have cross-covariance `0`. -/
theorem _root_.ProbabilityTheory.IndepFun.hasCrossCov_zero (h : IndepFun U V P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) : HasCrossCov P U V 0 :=
  hasCrossCov_zero_iff.mpr fun a b ↦
    (h.comp (by fun_prop) (by fun_prop)).covariance_eq_zero (hU.const_inner a) (hV.const_inner b)

namespace HasCrossCov

omit [DecidableEq m] in
/-- The cross-covariance matrix of two random vectors is unique. -/
theorem unique (h : HasCrossCov P U V S) (h' : HasCrossCov P U V S') : S = S' :=
  toEuclideanLin.injective <| LinearMap.ext fun b ↦
    ext_inner_left ℝ fun a ↦ by rw [← h a b, ← h' a b]

/-- The cross-covariance of `V` with `U` is the transpose of that of `U` with `V`. -/
theorem symm (h : HasCrossCov P U V S) : HasCrossCov P V U Sᵀ := fun a b ↦ by
  rw [covariance_comm, h b a, real_inner_comm, inner_toEuclideanLin_eq_inner_transpose,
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
  simp_rw [inner_toEuclideanLin_eq_inner_transpose L a]
  rw [h, inner_toEuclideanLin_eq_inner_transpose S, inner_toEuclideanLin_eq_inner_transpose (L * S),
    transpose_mul, toLpLin_mul_same, LinearMap.comp_apply]

omit [DecidableEq m] in
/-- The cross-covariance is additive in the second random vector. -/
theorem add_right [IsFiniteMeasure P] (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hV' : MemLp V' 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U V' S') :
    HasCrossCov P U (fun ω ↦ V ω + V' ω) (S + S') := by
  classical
  simpa using (add_left hV hV' hU h.symm h'.symm).symm

omit [DecidableEq m] in
/-- The cross-covariance of `U` with a difference of second random vectors is the difference of
their cross-covariances. -/
theorem sub_right [IsFiniteMeasure P] (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hV' : MemLp V' 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U V' S') :
    HasCrossCov P U (fun ω ↦ V ω - V' ω) (S - S') := by
  classical
  simpa using (sub_left hV hV' hU h.symm h'.symm).symm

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
theorem sub_const_left [IsProbabilityMeasure P] (hU : Integrable U P)
    (c : EuclideanSpace ℝ m) (h : HasCrossCov P U V S) : HasCrossCov P (fun ω ↦ U ω - c) V S :=
  fun a b ↦ by
    simp_rw [inner_sub_right]
    rw [covariance_sub_const_left (hU.const_inner a), h]

omit [DecidableEq m] in
/-- Subtracting a constant from the second random vector does not change the cross-covariance. -/
theorem sub_const_right [IsProbabilityMeasure P] (hV : Integrable V P)
    (c : EuclideanSpace ℝ n) (h : HasCrossCov P U V S) : HasCrossCov P U (fun ω ↦ V ω - c) S := by
  classical
  simpa using (h.symm.sub_const_left hV c).symm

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

/-- The mean of the inner product of two square-integrable random vectors is the trace of their
cross-covariance matrix plus the inner product of their means. -/
theorem integral_inner [IsProbabilityMeasure P] {U V : Ω → EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (h : HasCrossCov P U V S) (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, ⟪U ω, V ω⟫ ∂P = S.trace + ⟪∫ ω, U ω ∂P, ∫ ω, V ω ∂P⟫ := by
  -- Expand both inner products in the standard basis `b i` and use, coordinate by coordinate,
  -- that the mean of a product is the covariance plus the product of the means.
  let b : n → EuclideanSpace ℝ n := fun i ↦ EuclideanSpace.single i 1
  have hinner (x y : EuclideanSpace ℝ n) : ⟪x, y⟫ = ∑ i, ⟪b i, x⟫ * ⟪b i, y⟫ := by
    simp [b, PiLp.inner_apply, mul_comm]
  have hcoord (i : n) : ∫ ω, ⟪b i, U ω⟫ * ⟪b i, V ω⟫ ∂P =
      S i i + ⟪b i, ∫ ω, U ω ∂P⟫ * ⟪b i, ∫ ω, V ω ∂P⟫ := by
    have hcov := covariance_eq_sub (hU.const_inner (b i)) (hV.const_inner (b i))
    rw [h (b i) (b i)] at hcov
    rw [← _root_.integral_inner (hU.integrable one_le_two),
      ← _root_.integral_inner (hV.integrable one_le_two)]
    have hS : ⟪b i, S.toEuclideanLin (b i)⟫ = S i i := by
      simp only [b]
      rw [EuclideanSpace.inner_single_left]
      simp [toLpLin_apply, mulVec_single]
    simp only [Pi.mul_def] at hcov
    linarith
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ hinner (U ω) (V ω)), hinner (∫ ω, U ω ∂P),
    integral_finsetSum _ fun i _ ↦ (hU.const_inner (b i)).integrable_mul (hV.const_inner (b i))]
  simp_rw [hcoord, Finset.sum_add_distrib, trace, diag_apply]

/-- **Pythagoras for uncorrelated random vectors.** If `U` has mean zero and is uncorrelated with
`V`, the mean squared norm of `U + V` is the sum of the mean squared norms of `U` and `V`. -/
theorem integral_norm_add_sq [IsProbabilityMeasure P] {U V : Ω → EuclideanSpace ℝ n}
    (h : HasCrossCov P U V 0) (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hU0 : ∫ ω, U ω ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  obtain ⟨SU, hSU⟩ := exists_hasCrossCov hU hU
  obtain ⟨SV, hSV⟩ := exists_hasCrossCov hV hV
  have hW : MemLp (fun ω ↦ U ω + V ω) 2 P := hU.add hV
  have hUV := hSU.add_right hU hU hV h
  have hVV := h.symm.add_right hV hU hV hSV
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [(hUV.add_left hU hV hW hVV).integral_inner hW hW,
    hSU.integral_inner hU hU, hSV.integral_inner hV hV,
    integral_add (hU.integrable one_le_two) (hV.integrable one_le_two), hU0]
  simp only [add_zero, zero_add, transpose_zero, trace_add, inner_zero_left]
  ring

end HasCrossCov

omit [DecidableEq m] in
/-- A square-integrable random vector `U` that is uncorrelated with each member `Y j` of a finite
family of square-integrable random vectors is uncorrelated with every affine function of the
family. -/
theorem hasCrossCov_affineMap_pi_zero [IsProbabilityMeasure P] [Fintype p] [DecidableEq p]
    {σ : Type*} [Finite σ] {Y : Ω → σ → EuclideanSpace ℝ n} (hU : MemLp U 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (h : ∀ j, HasCrossCov P U (fun ω ↦ Y ω j) 0)
    (F : (σ → EuclideanSpace ℝ n) →ᵃ[ℝ] EuclideanSpace ℝ p) :
    HasCrossCov P U (fun ω ↦ F (Y ω)) 0 := by
  classical
  have := Fintype.ofFinite σ
  refine hasCrossCov_zero_iff.mpr fun a b ↦ ?_
  -- `⟪b, F t⟫` is a sum of the inner products `⟪c j, t j⟫` plus a constant.
  obtain ⟨c, hF⟩ : ∃ c : σ → EuclideanSpace ℝ n,
      ∀ t, ⟪b, F t⟫ = ∑ j, ⟪c j, t j⟫ + ⟪b, F 0⟫ := by
    refine ⟨fun j ↦ LinearMap.adjoint
      (F.linear ∘ₗ LinearMap.single ℝ (fun _ ↦ EuclideanSpace ℝ n) j) b, fun t ↦ ?_⟩
    conv_lhs => rw [F.decomp, ← Finset.univ_sum_single t]
    simp only [Pi.add_apply, map_sum, inner_add_right, inner_sum, LinearMap.adjoint_inner_left,
      LinearMap.comp_apply, LinearMap.coe_single]
  have hc (j : σ) : MemLp (fun ω ↦ ⟪c j, Y ω j⟫) 2 P := (hY j).const_inner (c j)
  rw [show (fun ω ↦ ⟪b, F (Y ω)⟫) = fun ω ↦ ∑ j, ⟪c j, Y ω j⟫ + ⟪b, F 0⟫ from
      funext fun ω ↦ hF (Y ω),
    covariance_add_const_right ((memLp_finsetSum _ fun j _ ↦ hc j).integrable one_le_two),
    covariance_fun_sum_right hc (hU.const_inner a)]
  simp [hasCrossCov_zero_iff.mp (h _)]

end TauCeti
