/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix exponential intertwiners, stationarity, and detailed balance

A rectangular map that intertwines two matrices also intertwines their exponentials.
Conversely, an intertwining identity for their exponential lines near zero gives the
generator identity by differentiation. For continuous-time Markov chains this identifies
stationarity and detailed balance for a generator with the corresponding transition laws.

The forward argument adapts the exponential-series argument for pullback intertwiners in
[CycleCutoff][lumping] to a general rectangular matrix. The [symmetry of the semigroup][symmetry]
in the same work is the uniform-weight case of the detailed-balance identity.

[lumping]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/Lumping.lean#L33-L70
[symmetry]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/SemigroupSymmetric.lean#L33-L41
-/

public section

open Filter Finset NormedSpace
open scoped Matrix Topology

namespace Matrix

section Exponential

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem pow_mul_eq_mul_pow_of_mul_eq_mul [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (k : ℕ) :
    A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

variable [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- A rectangular intertwiner between two matrices also intertwines their exponentials. -/
theorem exp_mul_eq_mul_exp_of_mul_eq_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) :
    exp A * X = X * exp B := by
  ext i j
  have ha := hasSum_sum fun k (_ : k ∈ univ) ↦
    (exp_series_hasSum_exp_apply A i k).mul_right (X k j)
  have hb := hasSum_sum fun k (_ : k ∈ univ) ↦
    (exp_series_hasSum_exp_apply B k j).mul_left (X i k)
  simp only [smul_mul_assoc, ← Finset.smul_sum] at ha
  simp only [mul_smul_comm, ← Finset.smul_sum] at hb
  change (∑ k, exp A i k * X k j) = ∑ k, X i k * exp B k j
  refine ha.unique (hb.congr_fun fun k ↦ ?_)
  exact congrArg (fun M : Matrix m n R ↦ (k.factorial⁻¹ : ℚ) • M i j)
    (pow_mul_eq_mul_pow_of_mul_eq_mul h k)

end Exponential

@[instance_reducible]
private def nontriviallyNormedFieldOfRat (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] :
    NontriviallyNormedField 𝕜 where
  __ := ‹NormedField 𝕜›
  non_trivial := ⟨algebraMap ℚ 𝕜 2, by rw [norm_algebraMap', ← Rat.norm_cast_real]; norm_num⟩

section Derivatives

variable {m n 𝕜 R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℚ 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [CompleteSpace R]

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_exp_smul_apply_zero (A : Matrix m m R) (i j : m) :
    HasDerivAt (fun t : 𝕜 ↦ exp (t • A) i j) (A i j) 0 := by
  let : CharZero 𝕜 := charZero_of_injective_algebraMap (algebraMap ℚ 𝕜).injective
  let rat : ℚ →+* 𝕜 := (NormedAlgebra.toAlgebra : Algebra ℚ 𝕜).algebraMap
  have hnorm (q : ℚ) : ‖rat q‖ = ‖q‖ := norm_algebraMap' 𝕜 q
  have hc : Continuous (algebraMap ℚ 𝕜) := by
    rw [Subsingleton.elim (algebraMap ℚ 𝕜) rat]
    exact (AddMonoidHomClass.isometry_of_norm rat hnorm).continuous
  let : ContinuousSMul ℚ 𝕜 := ⟨by
    simp only [Algebra.smul_def]
    exact (hc.comp continuous_fst).mul continuous_snd⟩
  let e : Matrix m m R →L[𝕜] R := ⟨entryLinearMap 𝕜 R i j, continuous_id.matrix_elem i j⟩
  have he (M : Matrix m m R) : e M = M i j :=
    (congrFun (ContinuousLinearMap.coe_mk' _ _) M).trans (entryLinearMap_apply 𝕜 R i j M)
  have ha := hasDerivAt_exp_smul_const_of_mem_ball A (0 : 𝕜) (by
    simp [expSeries_radius_pos 𝕜 (Matrix m m R)])
  simp only [zero_smul, exp_zero, Matrix.one_mul] at ha
  have h := e.hasFDerivAt.comp_hasDerivAt 0 ha
  exact (h.congr_deriv (he _)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (he (exp (t • A))).symm)

omit [Fintype n] [DecidableEq n] in
private theorem hasDerivAt_exp_smul_mul_apply_zero
    (A : Matrix m m R) (X : Matrix m n R) (i : m) (j : n) :
    HasDerivAt (fun t : 𝕜 ↦ (exp (t • A) * X) i j) ((A * X) i j) 0 := by
  change HasDerivAt (fun t : 𝕜 ↦ ∑ k, exp (t • A) i k * X k j) (∑ k, A i k * X k j) 0
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  exact (hasDerivAt_exp_smul_apply_zero A i k).mul_const (X k j)

omit [Fintype m] [DecidableEq m] in
private theorem hasDerivAt_mul_exp_smul_apply_zero
    (X : Matrix m n R) (B : Matrix n n R) (i : m) (j : n) :
    HasDerivAt (fun t : 𝕜 ↦ (X * exp (t • B)) i j) ((X * B) i j) 0 := by
  change HasDerivAt (fun t : 𝕜 ↦ ∑ k, X i k * exp (t • B) k j) (∑ k, X i k * B k j) 0
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  exact (hasDerivAt_exp_smul_apply_zero B k j).const_mul (X i k)

end Derivatives

section ExponentialLine

variable {m n 𝕜 R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

/-- Intertwining the generators intertwines their exponential lines at every time. -/
theorem exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (t : 𝕜) :
    exp (t • A) * X = X * exp (t • B) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ 𝕜 R
  apply exp_mul_eq_mul_exp_of_mul_eq_mul
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

/-- An intertwining identity on a germ of the two exponential lines determines the
intertwiner of the generators. The germ can be taken along any set with unique derivative
at zero, including the strictly positive real times. -/
theorem mul_eq_mul_of_eventuallyEq_exp_smul_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} {s : Set 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s 0)
    (h : (fun t : 𝕜 ↦ exp (t • A) * X) =ᶠ[𝓝[s] 0] fun t ↦ X * exp (t • B)) :
    A * X = X * B := by
  let : NontriviallyNormedField 𝕜 := nontriviallyNormedFieldOfRat 𝕜
  ext i j
  have hL := (hasDerivAt_exp_smul_mul_apply_zero A X i j).hasDerivWithinAt (s := s)
  have hR := (hasDerivAt_mul_exp_smul_apply_zero X B i j).hasDerivWithinAt (s := s)
  have he : (fun t : 𝕜 ↦ (exp (t • A) * X) i j) =ᶠ[𝓝[s] 0]
      fun t ↦ (X * exp (t • B)) i j :=
    h.mono fun _ ht ↦ congrArg (fun M : Matrix m n R ↦ M i j) ht
  have hR' := hR.congr_of_eventuallyEq he (by
    simp only [zero_smul, exp_zero, Matrix.one_mul, Matrix.mul_one])
  exact (hL.derivWithin hs).symm.trans (hR'.derivWithin hs)

/-- Generator intertwining is equivalent to intertwining the exponential lines
on any germ along which differentiation at zero is unique. -/
theorem mul_eq_mul_iff_eventuallyEq_exp_smul_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} {s : Set 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s 0) :
    A * X = X * B ↔
      (fun t : 𝕜 ↦ exp (t • A) * X) =ᶠ[𝓝[s] 0] fun t ↦ X * exp (t • B) :=
  ⟨fun h ↦ Eventually.of_forall (exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul h),
    mul_eq_mul_of_eventuallyEq_exp_smul_mul hs⟩

/-- A rectangular map intertwines two generators if and only if it intertwines
their exponential lines at every time. -/
theorem mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} :
    A * X = X * B ↔ ∀ t : 𝕜, exp (t • A) * X = X * exp (t • B) := by
  let : NontriviallyNormedField 𝕜 := nontriviallyNormedFieldOfRat 𝕜
  exact ⟨exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul, fun h ↦
    mul_eq_mul_of_eventuallyEq_exp_smul_mul
      (uniqueDiffWithinAt_univ (𝕜 := 𝕜)) (Eventually.of_forall h)⟩

end ExponentialLine

section Stationarity

variable {n 𝕜 R : Type*} [Fintype n] [DecidableEq n]

/-- A row vector annihilated by a matrix on its right is fixed by the exponential of
that matrix acting on the right. -/
theorem vecMul_exp_eq_self_of_vecMul_eq_zero [NormedRing R] [NormedAlgebra ℚ R]
    [CompleteSpace R] {Q : Matrix n n R} {π : n → R} (h : π ᵥ* Q = 0) :
    π ᵥ* exp Q = π := by
  let X := replicateRow (Fin 1) π
  have he : (0 : Matrix (Fin 1) (Fin 1) R) * X = X * Q := by
    change (0 : Matrix (Fin 1) (Fin 1) R) * replicateRow (Fin 1) π =
      replicateRow (Fin 1) π * Q
    rw [Matrix.zero_mul, ← replicateRow_vecMul, h, replicateRow_zero]
  have hX := (exp_mul_eq_mul_exp_of_mul_eq_mul he).symm
  simpa only [X, exp_zero, Matrix.one_mul, ← replicateRow_vecMul, replicateRow_inj] using hX

section

variable [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

/-- A row vector annihilated by the generator is fixed by its transition operators
at every time. -/
theorem vecMul_exp_smul_eq_self_of_vecMul_eq_zero {Q : Matrix n n R} {π : n → R}
    (h : π ᵥ* Q = 0) (t : 𝕜) : π ᵥ* exp (t • Q) = π := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ 𝕜 R
  apply vecMul_exp_eq_self_of_vecMul_eq_zero
  rw [vecMul_smul, h, smul_zero]

/-- Stationarity for the generator is equivalent to being fixed by the transition
operators along any germ with unique derivative at zero. -/
theorem vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul
    {Q : Matrix n n R} {π : n → R} {s : Set 𝕜} (hs : UniqueDiffWithinAt 𝕜 s 0) :
    π ᵥ* Q = 0 ↔ (fun t : 𝕜 ↦ π ᵥ* exp (t • Q)) =ᶠ[𝓝[s] 0] fun _ ↦ π := by
  refine ⟨fun h ↦ Eventually.of_forall (vecMul_exp_smul_eq_self_of_vecMul_eq_zero h),
    fun h ↦ ?_⟩
  let X := replicateRow (Fin 1) π
  have hX : (fun t : 𝕜 ↦ exp (t • (0 : Matrix (Fin 1) (Fin 1) R)) * X) =ᶠ[𝓝[s] 0]
      fun t ↦ X * exp (t • Q) := by
    filter_upwards [h] with t ht
    rw [smul_zero, exp_zero, Matrix.one_mul]
    change replicateRow (Fin 1) π = replicateRow (Fin 1) π * exp (t • Q)
    rw [← replicateRow_vecMul, ht]
  have hg := (mul_eq_mul_of_eventuallyEq_exp_smul_mul hs hX).symm
  simpa only [X, Matrix.zero_mul, ← replicateRow_vecMul, replicateRow_eq_zero] using hg

end

/-- A real row vector is stationary for the generator exactly when it is fixed by all
nonnegative-time transition operators. -/
theorem vecMul_eq_zero_iff_forall_vecMul_exp_smul (Q : Matrix n n ℝ) (π : n → ℝ) :
    π ᵥ* Q = 0 ↔ ∀ t : ℝ, 0 ≤ t → π ᵥ* exp (t • Q) = π := by
  refine ⟨fun h t _ ↦ vecMul_exp_smul_eq_self_of_vecMul_eq_zero h t, fun h ↦ ?_⟩
  exact (vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul (uniqueDiffWithinAt_Ioi 0)).mpr
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h t ht.le)

end Stationarity

section DetailedBalance

variable {n R : Type*}

section Exponential

variable [Fintype n] [DecidableEq n]

/-- Exponentiating a matrix preserves its detailed-balance weights. -/
theorem HasDetailedBalance.exp [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) :
    (exp Q).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul]
  obtain _ | ⟨⟨ratAlgebra⟩⟩ := isEmpty_or_nonempty (Algebra ℚ (Matrix n n R))
  · simp
  let +nondep : Algebra ℚ (Matrix n n R) := ratAlgebra
  let D := diagonal π
  let f : Matrix n n R →+ Matrix n n R := {
    toFun M := D * M
    map_zero' := Matrix.mul_zero _
    map_add' := Matrix.mul_add _ }
  let g : Matrix n n R →+ Matrix n n R := {
    toFun M := Mᵀ * D
    map_zero' := by simp
    map_add' M N := by simp only [transpose_add, Matrix.add_mul] }
  have hf : Continuous f := continuous_const.mul continuous_id
  have hg : Continuous g := continuous_id.matrix_transpose.mul continuous_const
  let a (k : ℕ) : Matrix n n R := (k.factorial⁻¹ : ℚ) • Q ^ k
  have he (k : ℕ) : f (a k) = g (a k) := by
    let c := algebraMap ℚ (Matrix n n R) (k.factorial⁻¹ : ℚ)
    have hc : cᵀ = c := by
      apply MulOpposite.op_injective
      exact (transposeRingEquiv n R).toRingHom.map_rat_algebraMap _
    have hComm (M : Matrix n n R) : c * M = M * c :=
      Algebra.commutes (k.factorial⁻¹ : ℚ) M
    have hp : Qᵀ ^ k * D = D * Q ^ k := pow_mul_eq_mul_pow_of_mul_eq_mul
      (hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp h).symm k
    change D * ((k.factorial⁻¹ : ℚ) • Q ^ k) = ((k.factorial⁻¹ : ℚ) • Q ^ k)ᵀ * D
    simp only [Algebra.smul_def]
    change D * (c * Q ^ k) = (c * Q ^ k)ᵀ * D
    rw [transpose_mul, hc, transpose_pow]
    calc
      D * (c * Q ^ k) = c * (D * Q ^ k) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hComm D]
      _ = c * (Qᵀ ^ k * D) := by rw [hp]
      _ = (Qᵀ ^ k * c) * D := by
        rw [← Matrix.mul_assoc, hComm (Qᵀ ^ k)]
  rw [exp_eq_tsum_rat]
  change f (∑' k, a k) = g (∑' k, a k)
  by_cases hs : Summable a
  · exact (hs.hasSum.map f hf).unique ((hs.hasSum.map g hg).congr_fun he)
  · simp only [tsum_eq_zero_of_not_summable hs, map_zero]

/-- The exponential line of a matrix preserves its detailed-balance weights at every
time. -/
theorem HasDetailedBalance.exp_smul {S : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [SMul S R] [SMulCommClass S R R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (t : S) :
    (NormedSpace.exp (t • Q)).HasDetailedBalance π :=
  (h.smul t).exp

variable {𝕜 : Type*} [NormedCommRing R] [CompleteSpace R]
  [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [NormedAlgebra 𝕜 R]

/-- Detailed balance is determined by the weights of the exponential line on
any germ with unique derivative at zero. -/
theorem detailedBalance_iff_eventually_hasDetailedBalance_exp_smul
    {Q : Matrix n n R} {π : n → R} {s : Set 𝕜} (hs : UniqueDiffWithinAt 𝕜 s 0) :
    Q.HasDetailedBalance π ↔
      ∀ᶠ t : 𝕜 in 𝓝[s] 0, (NormedSpace.exp (t • Q)).HasDetailedBalance π := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ 𝕜 R
  refine ⟨fun h ↦ Eventually.of_forall h.exp_smul, fun h ↦ ?_⟩
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul]
  symm
  apply mul_eq_mul_of_eventuallyEq_exp_smul_mul hs
  filter_upwards [h] with t ht
  symm
  rw [← transpose_smul, exp_transpose]
  exact hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp ht

end Exponential

/-- On a real matrix, generator detailed balance is equivalent to detailed balance
of every nonnegative-time exponential, without sign restrictions on the weights. -/
theorem detailedBalance_iff_forall_exp_smul [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (π : n → ℝ) :
    Q.HasDetailedBalance π ↔ ∀ t : ℝ, 0 ≤ t → (NormedSpace.exp (t • Q)).HasDetailedBalance π := by
  refine ⟨fun h t _ ↦ h.exp_smul t, fun h ↦ ?_⟩
  exact (detailedBalance_iff_eventually_hasDetailedBalance_exp_smul
    (uniqueDiffWithinAt_Ioi 0)).mpr
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h t ht.le)

end DetailedBalance

end Matrix
