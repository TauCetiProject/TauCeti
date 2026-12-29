/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Covariance.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Cross-covariance matrices of random vectors

Two random vectors `U` and `V` with values in Euclidean spaces have the cross-covariance matrix
`S` when `cov[⟪a, U⟫, ⟪b, V⟫] = ⟪a, S b⟫` for all fixed vectors `a` and `b`. This file develops
the algebra of this predicate. Transposition, matrix transformations and positive
semidefiniteness of self-covariances hold for arbitrary measures and functions. For
square-integrable random vectors on a finite measure space, the matrix always exists and is
additive in each argument.

## Main definitions

* `TauCeti.HasCrossCov P U V S`: the random vectors `U` and `V` have the cross-covariance matrix
  `S` under `P`.

## Main results

* `TauCeti.HasCrossCov.covariance_eval` identifies each entry with a coordinate covariance.
* `TauCeti.HasCrossCov.unique` gives uniqueness for arbitrary measures and functions.
* `TauCeti.exists_hasCrossCov` gives existence for square-integrable random vectors under a
  finite measure.
* `ProbabilityTheory.IndepFun.hasCrossCov_zero` gives zero cross-covariance for independent,
  almost everywhere measurable random vectors.
* `TauCeti.HasCrossCov.symm` transposes the matrix when the two functions are exchanged.
* `TauCeti.HasCrossCov.add_left`, `TauCeti.HasCrossCov.sub_left`, `TauCeti.HasCrossCov.add_right`
  and `TauCeti.HasCrossCov.sub_right` describe sums and differences of square-integrable
  vectors under a finite measure.
* `TauCeti.HasCrossCov.map_left` and `TauCeti.HasCrossCov.map_right` describe the effect of
  applying a matrix to either random vector. `TauCeti.HasCrossCov.clm_apply_left` is the first of
  these for a continuous linear map.
* `TauCeti.HasCrossCov.posSemidef` shows that self-covariances are positive semidefinite.
  `TauCeti.HasCrossCov.eq_covMatrix_map` identifies them with covariance matrices of laws
  for almost everywhere measurable random vectors.
* `TauCeti.HasCrossCov.toEuclideanLin_symm_mul_eq_of_indepFun`: if `A U - V` is independent of `V`
  for a linear map `A` and square-integrable `U` and `V`, then the matrix of `A` times the
  cross-covariance of `U` with `V` is the self-covariance of `V`.
* `TauCeti.HasCrossCov.eq_one_of_indepFun_apply_sub`: if `V` has a nonsingular self-covariance and
  `A V - V` is independent of `V` for a linear operator `A`, then `A = 1`.
* `TauCeti.HasCrossCov.integral_inner` computes the mean of `⟪U, V⟫` for square-integrable
  vectors on a probability space. `TauCeti.HasCrossCov.integral_inner_of_isFiniteMeasure`
  includes a mass correction for general finite measures.
* `TauCeti.HasCrossCov.integral_norm_add_sq` gives the Pythagorean identity for square-integrable
  vectors under a finite measure when `U` is centred and uncorrelated with `V`.
* `TauCeti.hasCrossCov_affineMap_pi_zero` concerns square-integrable vectors on a probability
  space. A vector uncorrelated with each member of a finite family is uncorrelated with every
  affine function of the family.
* `Matrix.memLp_toEuclideanLin` and `Matrix.integral_toEuclideanLin` show that applying a matrix
  preserves `L^q` membership and commutes with integration of integrable vectors.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace Matrix

variable {𝕜 n p : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype p]
  {V : Ω → EuclideanSpace 𝕜 n}

/-- Applying a matrix to a random vector in `L^q` gives a random vector in `L^q`. -/
theorem memLp_toEuclideanLin {q : ℝ≥0∞} (L : Matrix p n 𝕜) (hV : MemLp V q P) :
    MemLp (fun ω ↦ L.toEuclideanLin (V ω)) q P :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).comp_memLp' hV

/-- Applying a matrix to an integrable vector-valued function commutes with integration. -/
theorem integral_toEuclideanLin (L : Matrix p n 𝕜) (hV : Integrable V P) :
    ∫ ω, L.toEuclideanLin (V ω) ∂P = L.toEuclideanLin (∫ ω, V ω ∂P) :=
  (LinearMap.toContinuousLinearMap L.toEuclideanLin).integral_comp_comm hV

end Matrix

namespace TauCeti

section Rectangular

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {U : Ω → EuclideanSpace ℝ m} {V : Ω → EuclideanSpace ℝ n} {S : Matrix m n ℝ}

/-- The random vectors `U` and `V` have the cross-covariance matrix `S`:
`cov[⟪a, U⟫, ⟪b, V⟫] = ⟪a, S b⟫` for all fixed vectors `a` and `b`. -/
def HasCrossCov (P : Measure Ω) (U : Ω → EuclideanSpace ℝ m)
    (V : Ω → EuclideanSpace ℝ n) (S : Matrix m n ℝ) : Prop :=
  ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = ⟪a, S.toEuclideanLin b⟫

/-- The defining property of the cross-covariance matrix. -/
theorem hasCrossCov_iff : HasCrossCov P U V S ↔
    ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = ⟪a, S.toEuclideanLin b⟫ :=
  Iff.rfl

/-- Two random vectors have cross-covariance `0` exactly when all their scalar projections are
uncorrelated. -/
theorem hasCrossCov_zero_iff :
    HasCrossCov P U V 0 ↔ ∀ a b, cov[fun ω ↦ ⟪a, U ω⟫, fun ω ↦ ⟪b, V ω⟫; P] = 0 := by
  simp [hasCrossCov_iff]

namespace HasCrossCov

/-- Each entry of a cross-covariance matrix is the covariance of the corresponding coordinates. -/
theorem covariance_eval (h : HasCrossCov P U V S) (i : m) (j : n) :
    cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P] = S i j := by
  classical
  simpa [EuclideanSpace.inner_single_left, toLpLin_apply, mulVec_single] using
    h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The cross-covariance matrix of two random vectors is unique. -/
theorem unique {S' : Matrix m n ℝ} (h : HasCrossCov P U V S) (h' : HasCrossCov P U V S') :
    S = S' :=
  Matrix.ext fun i j ↦ (h.covariance_eval i j).symm.trans (h'.covariance_eval i j)

/-- The cross-covariance of `V` with `U` is the transpose of that of `U` with `V`. -/
theorem symm [DecidableEq m] (h : HasCrossCov P U V S) : HasCrossCov P V U Sᵀ := fun a b ↦ by
  rw [covariance_comm, h b a, real_inner_comm, inner_toEuclideanLin_eq_inner_transpose,
    transpose_transpose]

/-- Applying a matrix `L` to the first random vector multiplies the cross-covariance by `L` on
the left. -/
theorem map_left [DecidableEq m] [Fintype p] (L : Matrix p m ℝ) (h : HasCrossCov P U V S) :
    HasCrossCov P (fun ω ↦ L.toEuclideanLin (U ω)) V (L * S) := fun a b ↦ by
  classical
  simp_rw [inner_toEuclideanLin_eq_inner_transpose L a]
  rw [h, ← inner_toEuclideanLin_eq_inner_transpose, toLpLin_mul_same, LinearMap.comp_apply]

/-- Applying a continuous linear map `L` to the first random vector multiplies the cross-covariance
by the matrix of `L` on the left. -/
theorem clm_apply_left [DecidableEq m] [Fintype p]
    (L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ p) (h : HasCrossCov P U V S) :
    HasCrossCov P (fun ω ↦ L (U ω)) V (toEuclideanLin.symm L.toLinearMap * S) := by
  simpa using h.map_left (toEuclideanLin.symm L.toLinearMap)

/-- Applying a matrix `L` to the second random vector multiplies the cross-covariance by `Lᵀ` on
the right. -/
theorem map_right [Fintype p] [DecidableEq p] (L : Matrix p n ℝ)
    (h : HasCrossCov P U V S) : HasCrossCov P U (fun ω ↦ L.toEuclideanLin (V ω)) (S * Lᵀ) := by
  classical
  simpa using (h.symm.map_left L).symm

end HasCrossCov

/-- Independent, almost everywhere measurable random vectors have cross-covariance zero. -/
theorem _root_.ProbabilityTheory.IndepFun.hasCrossCov_zero (h : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) : HasCrossCov P U V 0 := by
  refine hasCrossCov_zero_iff.mpr fun a b ↦ ?_
  set X := fun ω ↦ ⟪a, U ω⟫ with hXdef
  set Y := fun ω ↦ ⟪b, V ω⟫ with hYdef
  have hXY : IndepFun X Y P := by
    rw [hXdef, hYdef]
    exact h.comp (by fun_prop) (by fun_prop)
  -- A nonzero integral forces integrability, and then independence forces unit mass.
  have hX : ∫ ω, X ω - P[X] ∂P = 0 := by
    by_cases hx : P[X] = 0
    · simp [hx]
    have hi : Integrable X P := by_contra fun hn ↦ hx (integral_undef hn)
    have := hi.isProbabilityMeasure_of_indepFun X Y
      (fun hz ↦ hx (integral_eq_zero_of_ae hz)) hXY
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  -- Factor the integral of the centred product without requiring either second moment.
  have hmX : AEMeasurable X P := by rw [hXdef]; fun_prop
  have hmY : AEMeasurable Y P := by rw [hYdef]; fun_prop
  rw [covariance, hXY.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x - P[X])
    (g := fun y : ℝ ↦ y - P[Y]) hmX hmY (by fun_prop) (by fun_prop), hX, zero_mul]

section FiniteMeasure

variable [IsFiniteMeasure P]

/-- Two square-integrable random vectors under a finite measure have a cross-covariance matrix.
Its entry `(i, j)` is the covariance of `ω ↦ U ω i` and `ω ↦ V ω j`. -/
theorem exists_hasCrossCov (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∃ S, HasCrossCov P U V S := by
  refine ⟨.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P], fun a b ↦ ?_⟩
  have hUi i := (hU.eval_piLp i).mul_const (a i)
  have hVj j := (hV.eval_piLp j).mul_const (b j)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [covariance_fun_sum_fun_sum hUi hVj]
  simp [covariance_mul_const_left, covariance_mul_const_right, ofLp_toLpLin, mulVec, dotProduct,
    Finset.sum_mul, mul_right_comm _ (a _)]

namespace HasCrossCov

section AddSub

variable {U' : Ω → EuclideanSpace ℝ m} {V' : Ω → EuclideanSpace ℝ n} {S' : Matrix m n ℝ}

/-- For square-integrable vectors under a finite measure, cross-covariance is additive in
the first argument. -/
theorem add_left (hU : MemLp U 2 P) (hU' : MemLp U' 2 P)
    (hV : MemLp V 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ U ω + U' ω) V (S + S') := fun a b ↦ by
  have hadd := covariance_add_left (hU.const_inner a) (hU'.const_inner a) (hV.const_inner b)
  simp only [Pi.add_def] at hadd
  simp_rw [inner_add_right]
  rw [hadd, h, h', map_add, LinearMap.add_apply, inner_add_right]

/-- For square-integrable vectors under a finite measure, the cross-covariance of `U - U'`
with `V` is the cross-covariance of `U` with `V` minus that of `U'` with `V`. -/
theorem sub_left (hU : MemLp U 2 P) (hU' : MemLp U' 2 P)
    (hV : MemLp V 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ U ω - U' ω) V (S - S') := fun a b ↦ by
  simp_rw [inner_sub_right]
  rw [covariance_fun_sub_left (hU.const_inner a) (hU'.const_inner a) (hV.const_inner b), h, h',
    map_sub, LinearMap.sub_apply, inner_sub_right]

/-- For square-integrable vectors under a finite measure, cross-covariance is additive in
the second argument. -/
theorem add_right (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hV' : MemLp V' 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U V' S') :
    HasCrossCov P U (fun ω ↦ V ω + V' ω) (S + S') := by
  classical
  simpa using (add_left hV hV' hU h.symm h'.symm).symm

/-- For square-integrable vectors under a finite measure, the cross-covariance of `U` with
`V - V'` is the difference of its cross-covariances with `V` and `V'`. -/
theorem sub_right (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hV' : MemLp V' 2 P) (h : HasCrossCov P U V S) (h' : HasCrossCov P U V' S') :
    HasCrossCov P U (fun ω ↦ V ω - V' ω) (S - S') := by
  classical
  simpa using (sub_left hV hV' hU h.symm h'.symm).symm

end AddSub

variable [DecidableEq m] [Fintype p]

/-- For square-integrable vectors under a finite measure, the cross-covariance of `A U + W`
with `V` is `A * S + S'`, where `S` and `S'` give the cross-covariances
of `U` and `W` with `V`. -/
theorem map_add_left {W : Ω → EuclideanSpace ℝ p} {S' : Matrix p n ℝ}
    (A : Matrix p m ℝ) (hU : MemLp U 2 P) (hW : MemLp W 2 P) (hV : MemLp V 2 P)
    (h : HasCrossCov P U V S) (h' : HasCrossCov P W V S') :
    HasCrossCov P (fun ω ↦ A.toEuclideanLin (U ω) + W ω) V (A * S + S') :=
  add_left (memLp_toEuclideanLin A hU) hW hV (h.map_left A) h'

/-- For square-integrable vectors under a finite measure, the cross-covariance of `G U - K U'`
with `V` is `G * S - K * S'`, where `S` and `S'` give the cross-covariances
of `U` and `U'` with `V`. -/
theorem map_sub_map_left {m' : Type*} [Fintype m'] [DecidableEq m']
    {U' : Ω → EuclideanSpace ℝ m'}
    {S' : Matrix m' n ℝ} (G : Matrix p m ℝ) (K : Matrix p m' ℝ) (hU : MemLp U 2 P)
    (hU' : MemLp U' 2 P) (hV : MemLp V 2 P) (h : HasCrossCov P U V S)
    (h' : HasCrossCov P U' V S') :
    HasCrossCov P (fun ω ↦ G.toEuclideanLin (U ω) - K.toEuclideanLin (U' ω)) V
      (G * S - K * S') :=
  sub_left (memLp_toEuclideanLin G hU) (memLp_toEuclideanLin K hU') hV (h.map_left G)
    (h'.map_left K)

omit [Fintype p] in
/-- Let `U` and `V` be square integrable under a finite measure, with cross-covariance matrix `C`,
and let `S` be the self-covariance matrix of `V`. If `A U - V` is independent of `V` for a
continuous linear map `A`, then the matrix of `A` times `C` is `S`. -/
theorem toEuclideanLin_symm_mul_eq_of_indepFun {C : Matrix m n ℝ} {S : Matrix n n ℝ}
    (hC : HasCrossCov P U V C) (hS : HasCrossCov P V V S) (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    {A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n}
    (hA : IndepFun (fun ω ↦ A (U ω) - V ω) V P) :
    toEuclideanLin.symm A.toLinearMap * C = S := by
  have hAU : MemLp (fun ω ↦ A (U ω)) 2 P := A.comp_memLp' hU
  have h0 := hA.hasCrossCov_zero (hAU.sub hV).aemeasurable hV.aemeasurable
  exact sub_eq_zero.1 (((hC.clm_apply_left A).sub_left hAU hV hV hS).unique h0)

end HasCrossCov

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure P]

/-- On a probability space, subtracting a constant from an integrable `U` preserves its
cross-covariance with `V`. -/
theorem HasCrossCov.sub_const_left (hU : Integrable U P)
    (c : EuclideanSpace ℝ m) (h : HasCrossCov P U V S) : HasCrossCov P (fun ω ↦ U ω - c) V S :=
  fun a b ↦ by
    simp_rw [inner_sub_right]
    rw [covariance_sub_const_left (hU.const_inner a), h]

/-- On a probability space, subtracting a constant from an integrable `V` preserves the
cross-covariance of `U` with `V`. -/
theorem HasCrossCov.sub_const_right (hV : Integrable V P)
    (c : EuclideanSpace ℝ n) (h : HasCrossCov P U V S) : HasCrossCov P U (fun ω ↦ V ω - c) S := by
  classical
  simpa using (h.symm.sub_const_left hV c).symm

/-- On a probability space, let `U` and the finitely many vectors `ω ↦ Y ω j` be square
integrable. If `U` is uncorrelated with every `ω ↦ Y ω j`, it is uncorrelated with
`ω ↦ F (Y ω)` for every affine map `F`. -/
theorem hasCrossCov_affineMap_pi_zero [Fintype p] [DecidableEq p]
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
  rw [funext fun ω ↦ hF (Y ω),
    covariance_add_const_right ((memLp_finsetSum _ fun j _ ↦ hc j).integrable one_le_two),
    covariance_fun_sum_right hc (hU.const_inner a)]
  simp [hasCrossCov_zero_iff.mp (h _)]

end ProbabilityMeasure

end Rectangular

namespace HasCrossCov

variable {n : Type*} [Fintype n] [DecidableEq n] {U V : Ω → EuclideanSpace ℝ n}
  {S : Matrix n n ℝ}

/-- A cross-covariance matrix of a function with itself is positive semidefinite, even when
the function has no finite second moment. -/
theorem posSemidef (h : HasCrossCov P U U S) : S.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (h.symm.unique h)), fun a ↦ ?_⟩
  -- The scalar self-covariance integrates a square, also for nonintegrable projections.
  rw [RCLike.re_to_real, real_inner_comm, ← h a a, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- The self-covariance of an almost everywhere measurable random vector is the covariance
matrix of its law. -/
theorem eq_covMatrix_map (h : HasCrossCov P U U S) (hU : AEMeasurable U P) :
    S = covMatrix (P.map U) := by
  ext i j
  rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hU, h.covariance_eval]

/-- **Independence of the residual forces the identity.** Let the almost everywhere measurable
random vector `V` have a nonsingular self-covariance matrix `S`. If `A V - V` is independent of `V`
for a continuous linear operator `A`, then `A = 1`. -/
theorem eq_one_of_indepFun_apply_sub (hS : HasCrossCov P V V S) (hSu : IsUnit S)
    (hV : AEMeasurable V P) {A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n}
    (hA : IndepFun (fun ω ↦ A (V ω) - V ω) V P) : A = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun a ↦ ?_
  -- Since `S` is invertible, `x = S y`; then `⟪a, A x - x⟫` is the covariance of
  -- `⟪a, A V - V⟫` with `⟪y, V⟫`, which vanishes by independence.
  obtain ⟨y, rfl⟩ : ∃ y, S.toEuclideanLin y = x := ⟨S⁻¹.toEuclideanLin x, by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).1 hSu), toLpLin_one,
      LinearMap.id_apply]⟩
  have h0 := hasCrossCov_zero_iff.1 (hA.hasCrossCov_zero (by fun_prop) hV) a y
  have hadj (v : EuclideanSpace ℝ n) : ⟪a, A v - v⟫ = ⟪A.adjoint a - a, v⟫ := by
    rw [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hadj] at h0
  rw [hS, ← hadj, inner_sub_right, sub_eq_zero] at h0
  exact h0

/-- For square-integrable vectors under a finite measure of mass `r`, the integral of the
inner product is the trace of the cross-covariance plus `2 - r` times the inner product of
the integrals. -/
theorem integral_inner_of_isFiniteMeasure [IsFiniteMeasure P] (h : HasCrossCov P U V S)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, ⟪U ω, V ω⟫ ∂P =
      S.trace + (2 - P.real Set.univ) * ⟪∫ ω, U ω ∂P, ∫ ω, V ω ∂P⟫ := by
  have hUi := (hU.integrable one_le_two).eval_piLp
  have hVi := (hV.integrable one_le_two).eval_piLp
  have hprod (i : n) : Integrable (fun ω ↦ U ω i * V ω i) P :=
    (hU.eval_piLp i).integrable_mul (hV.eval_piLp i)
  -- Expand the trace and inner products to compare diagonal terms coordinate by coordinate.
  simp only [PiLp.inner_apply, Real.inner_apply, trace, diag_apply]
  rw [integral_finsetSum _ fun i _ ↦ hprod i, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_integral_piLp hVi i, eval_integral_piLp hUi i, ← h.covariance_eval,
    covariance_eq_integral_mul_add (hUi i) (hVi i) (hprod i)]
  simp only [Pi.mul_apply]
  ring

/-- On a probability space, the mean inner product of square-integrable random vectors is the
trace of their cross-covariance plus the inner product of their means. -/
theorem integral_inner [IsProbabilityMeasure P] (h : HasCrossCov P U V S)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, ⟪U ω, V ω⟫ ∂P = S.trace + ⟪∫ ω, U ω ∂P, ∫ ω, V ω ∂P⟫ := by
  rw [h.integral_inner_of_isFiniteMeasure hU hV, probReal_univ]
  norm_num

/-- **Pythagoras for uncorrelated random vectors.** Let `U` and `V` be square integrable under
a finite measure. If the integral of `U` vanishes and `U` is uncorrelated with `V`, the integral
of the squared norm of `U + V` is the sum of the integrals of their squared norms. -/
theorem integral_norm_add_sq [IsFiniteMeasure P] (h : HasCrossCov P U V 0)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hU0 : ∫ ω, U ω ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hUU := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hVV := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hUV := (hU.integrable_inner (𝕜 := ℝ) hV).const_mul 2
  simp_rw [norm_add_sq_real]
  rw [integral_add (hUU.fun_add hUV) hVV, integral_add hUU hUV, integral_const_mul,
    h.integral_inner_of_isFiniteMeasure hU hV, hU0]
  simp

end HasCrossCov

end TauCeti
