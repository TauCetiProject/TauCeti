/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Guujincheng
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.ModularForms.Terry.RamifiedEulerPullback.Solutions

/-!
# Monodromy under a ramified pullback

One loop in the ramified coordinate lifts to `e` loops in the original
coordinate.  This file begins the exact fixed-space comparison for that fact.
-/

@[expose] public section

namespace TauCeti
namespace RamifiedEulerPullback

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Vectors fixed by a linear continuation operator. -/
def fixedSpace (M : V →ₗ[ℂ] V) : Submodule ℂ V :=
  LinearMap.ker (M - LinearMap.id)

theorem mem_fixedSpace_iff (M : V →ₗ[ℂ] V) (v : V) :
    v ∈ fixedSpace M ↔ M v = v := by
  simp [fixedSpace, sub_eq_zero]

private theorem pow_apply_eq_of_apply_eq (M : V →ₗ[ℂ] V) {v : V} (hv : M v = v) :
    ∀ n : ℕ, (M ^ n) v = v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, hv]

/-- Every descending single-valued solution remains single-valued after an
`e`-fold pullback. The inclusion can be strict. -/
theorem fixedSpace_le_fixedSpace_pow (M : V →ₗ[ℂ] V) (e : ℕ) :
    fixedSpace M ≤ fixedSpace (M ^ e) := by
  intro v hv
  rw [mem_fixedSpace_iff] at hv ⊢
  exact pow_apply_eq_of_apply_eq M hv e

/-- The fixed-space inclusion can be strict: the `-1` eigenspace becomes
single-valued after a double ramified pullback. -/
theorem fixedSpace_negation_lt_square :
    fixedSpace (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) <
      fixedSpace ((-LinearMap.id : ℂ →ₗ[ℂ] ℂ) ^ 2) := by
  refine lt_of_le_of_ne (fixedSpace_le_fixedSpace_pow
    (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) 2) ?_
  intro h
  have hsq : (1 : ℂ) ∈ fixedSpace ((-LinearMap.id : ℂ →ₗ[ℂ] ℂ) ^ 2) := by
    rw [mem_fixedSpace_iff]
    simp [pow_two]
  have hneg : (1 : ℂ) ∉ fixedSpace (-LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    rw [mem_fixedSpace_iff]
    norm_num
  exact hneg (by rw [h]; exact hsq)

/-- Coefficient vectors fixed by a continuation matrix. -/
def matrixFixedSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  fixedSpace (Matrix.toLin' M)

theorem mem_matrixFixedSpace_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    v ∈ matrixFixedSpace M ↔ M.mulVec v = v := by
  rw [matrixFixedSpace, mem_fixedSpace_iff]
  rfl

/-- Coefficients of descending single-valued solutions remain globally
single-valued after an `e`-fold ramified pullback. -/
theorem matrixFixedSpace_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (e : ℕ) :
    matrixFixedSpace M ≤ matrixFixedSpace (M ^ e) := by
  intro v hv
  rw [mem_matrixFixedSpace_iff] at hv ⊢
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv]

/-- Every coefficient vector is single-valued for identity monodromy. -/
@[simp]
theorem matrixFixedSpace_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixFixedSpace (1 : Matrix ι ι ℂ) = ⊤ := by
  ext v
  simp [mem_matrixFixedSpace_iff]

/-- Continuation data for an actual fundamental family. -/
structure FundamentalContinuation (ι : Type*) [Fintype ι] where
  /-- Values of the fundamental family. -/
  value : ℂ → ι → ℂ
  /-- Its continuation matrix around the original puncture. -/
  monodromy : Matrix ι ι ℂ
  /-- The supplied actual continuation of the family. -/
  continued : ℂ → ι → ℂ
  continuation_eq : ∀ z, continued z = monodromy.mulVec (value z)

namespace FundamentalContinuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual continuations through every nonnegative number of turns.  The
successor law records that these are iterates of the supplied one-turn
continuation, rather than merely a newly declared matrix action. -/
structure Iterates (F : FundamentalContinuation ι) where
  /-- The actual family after `n` turns. -/
  continued : ℕ → ℂ → ι → ℂ
  zero_eq : ∀ z, continued 0 z = F.value z
  succ_eq : ∀ n z, continued (n + 1) z =
    F.monodromy.mulVec (continued n z)

/-- Actual iterated continuation is multiplication by the corresponding
matrix power. -/
theorem Iterates.continued_eq_pow_mulVec (F : FundamentalContinuation ι)
    (C : F.Iterates) (n : ℕ) (z : ℂ) :
    C.continued n z = (F.monodromy ^ n).mulVec (F.value z) := by
  classical
  induction n with
  | zero => simpa using C.zero_eq z
  | succ n ih =>
      rw [C.succ_eq, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Pull an actual fundamental family back through `q = z ^ e`.  One turn in
the `z` coordinate is represented by the supplied actual `e`-fold
continuation in the `q` coordinate, so its monodromy is exactly `M ^ e`. -/
def ramifiedPullback (F : FundamentalContinuation ι) (C : F.Iterates)
    (e : ℕ) : FundamentalContinuation ι where
  value z := F.value (powerMap e z)
  monodromy := F.monodromy ^ e
  continued z := C.continued e (powerMap e z)
  continuation_eq z := C.continued_eq_pow_mulVec F e (powerMap e z)

@[simp]
theorem ramifiedPullback_value (F : FundamentalContinuation ι) (C : F.Iterates)
    (e : ℕ) (z : ℂ) :
    (F.ramifiedPullback C e).value z = F.value (powerMap e z) := rfl

@[simp]
theorem ramifiedPullback_monodromy (F : FundamentalContinuation ι)
    (C : F.Iterates) (e : ℕ) :
    (F.ramifiedPullback C e).monodromy = F.monodromy ^ e := rfl

/-- Trivial actual monodromy stays trivial after every ramification degree. -/
theorem ramifiedPullback_monodromy_eq_one (F : FundamentalContinuation ι)
    (C : F.Iterates) (e : ℕ) (hF : F.monodromy = 1) :
    (F.ramifiedPullback C e).monodromy = 1 := by
  rw [ramifiedPullback_monodromy, hF, one_pow]

@[simp]
theorem ramifiedPullback_continued (F : FundamentalContinuation ι)
    (C : F.Iterates) (e : ℕ) (z : ℂ) :
    (F.ramifiedPullback C e).continued z =
      (F.monodromy ^ e).mulVec (F.value (powerMap e z)) :=
  (F.ramifiedPullback C e).continuation_eq z

/-- The monodromy acting on coefficients.  `FundamentalContinuation.monodromy`
acts on the column of basis functions, hence the induced action on a column of
coefficients is its transpose. -/
def coefficientMonodromy (F : FundamentalContinuation ι) : Matrix ι ι ℂ :=
  F.monodromy.transpose

/-- The actual linear combination represented by a coefficient vector. -/
def linearCombination (F : FundamentalContinuation ι) (c : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * F.value z i

/-- The supplied one-loop continuation of an actual linear combination. -/
def continuedLinearCombination (F : FundamentalContinuation ι)
    (c : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * F.continued z i

omit [DecidableEq ι] in
/-- Continuing an actual linear combination is exactly the coefficient action
of `coefficientMonodromy`. -/
theorem continuedLinearCombination_eq (F : FundamentalContinuation ι)
    (c : ι → ℂ) (z : ℂ) :
    F.continuedLinearCombination c z =
      F.linearCombination (F.coefficientMonodromy.mulVec c) z := by
  classical
  rw [continuedLinearCombination, F.continuation_eq]
  simp only [linearCombination, coefficientMonodromy, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem transpose_pow (M : Matrix ι ι ℂ) :
    ∀ n : ℕ, (M ^ n).transpose = M.transpose ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.transpose_mul, ih, pow_succ']

/-- On coefficients, an `e`-fold ramified loop acts by the `e`-th power of
the original coefficient monodromy. -/
@[simp]
theorem coefficientMonodromy_ramifiedPullback (F : FundamentalContinuation ι)
    (C : F.Iterates) (e : ℕ) :
    (F.ramifiedPullback C e).coefficientMonodromy =
      F.coefficientMonodromy ^ e := by
  exact transpose_pow F.monodromy e

end FundamentalContinuation

/-- An actual fundamental family together with all Euler jets that form its
Wronskian frame. -/
structure EulerFundamentalFrame (s : ℕ) (U : Set ℂ) where
  /-- The actual solution functions. -/
  solution : Fin s → ℂ → ℂ
  /-- Their actual recursively related Euler jets. -/
  jet : ∀ i, EulerJet U (solution i)
  /-- The Euler Wronskian is nonzero away from the puncture. -/
  wronskian_ne_zero : ∀ z ∈ U, z ≠ 0 →
    Matrix.det (fun n i : Fin s ↦ (jet i).value n z) ≠ 0

namespace EulerFundamentalFrame

/-- The Euler-jet matrix of a fundamental family. -/
def matrix {s : ℕ} {U : Set ℂ} (F : EulerFundamentalFrame s U) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := fun n i ↦ (F.jet i).value n z

/-- The exact pulled Euler-jet matrix: row `n` is multiplied by `e ^ n`. -/
def pulledMatrix {s : ℕ} {U : Set ℂ} (F : EulerFundamentalFrame s U)
    (e : ℕ) (z : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun n i ↦ (e : ℂ) ^ (n : ℕ) * F.matrix (powerMap e z) n i

/-- The ramified Euler Wronskian is the original Wronskian times the exact
product of the row-scaling factors. -/
theorem det_pulledMatrix {s : ℕ} {U : Set ℂ} (F : EulerFundamentalFrame s U)
    (e : ℕ) (z : ℂ) :
    Matrix.det (F.pulledMatrix e z) =
      (∏ n : Fin s, (e : ℂ) ^ (n : ℕ)) *
        Matrix.det (F.matrix (powerMap e z)) := by
  classical
  have hmatrix : F.pulledMatrix e z =
      Matrix.diagonal (fun n : Fin s ↦ (e : ℂ) ^ (n : ℕ)) *
        F.matrix (powerMap e z) := by
    ext n i
    simp [pulledMatrix, matrix, Matrix.diagonal_mul]
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]

/-- A nonzero ramification preserves nonvanishing of an actual fundamental
Euler Wronskian at every nonzero point mapping into the original domain. -/
theorem det_pulledMatrix_ne_zero {s : ℕ} {U : Set ℂ}
    (F : EulerFundamentalFrame s U) {e : ℕ} (he : e ≠ 0) {z : ℂ}
    (hzU : powerMap e z ∈ U) (hz : z ≠ 0) :
    Matrix.det (F.pulledMatrix e z) ≠ 0 := by
  rw [F.det_pulledMatrix]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro n _
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr he)
  · exact F.wronskian_ne_zero _ hzU (pow_ne_zero e hz)

end EulerFundamentalFrame

/-- A supplied complete basis of actual solutions, its Euler frame, and its
actual continuation data, all tied to the same equation.  The linear
equivalence is the supplied full solution basis; no global existence theorem
is asserted here. -/
structure ActualSolutionBasis (s : ℕ) (E : Equation s) (U : Set ℂ) where
  /-- The actual Euler frame of the basis functions. -/
  frame : EulerFundamentalFrame s U
  /-- The actual one-loop continuation of those same basis functions. -/
  continuation : FundamentalContinuation (Fin s)
  /-- Coefficients give every native solution on the supplied domain exactly
  once. -/
  coefficientEquiv : (Fin s → ℂ) ≃ₗ[ℂ] E.localSolutionSpace U
  /-- The native solution represented by coefficients is the corresponding
  linear combination of the Euler frame. -/
  coefficientEquiv_apply : ∀ (c : Fin s → ℂ) (z : U),
    (coefficientEquiv c).1 z = ∑ i, c i * frame.solution i z
  /-- The continuation family is the very same Euler frame. -/
  continuation_value : ∀ (z : ℂ) (i : Fin s),
    continuation.value z i = frame.solution i z

namespace ActualSolutionBasis

variable {s : ℕ} {E : Equation s} {U : Set ℂ}

/-- The native actual solution represented by a coefficient vector. -/
def solution (A : ActualSolutionBasis s E U) (c : Fin s → ℂ) :
    E.localSolutionSpace U :=
  A.coefficientEquiv c

/-- Coefficient representation by the supplied complete actual basis is
injective. -/
theorem solution_injective (A : ActualSolutionBasis s E U) :
    Function.Injective A.solution :=
  A.coefficientEquiv.injective

/-- Every represented vector is an actual native solution of the same
equation on the supplied domain. -/
theorem solution_isLocalSolution (A : ActualSolutionBasis s E U)
    (c : Fin s → ℂ) : E.LocalIsSolution U (A.solution c) :=
  (A.solution c).property

/-- Pointwise evaluation agrees with the continuation family's actual linear
combination. -/
theorem solution_apply (A : ActualSolutionBasis s E U) (c : Fin s → ℂ)
    (z : U) :
    (A.solution c).1 z = A.continuation.linearCombination c z := by
  rw [solution, A.coefficientEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.continuation_value]

/-- An actual represented solution is single-valued when its supplied
one-loop continuation agrees with it throughout the domain. -/
def IsSingleValued (A : ActualSolutionBasis s E U) (c : Fin s → ℂ) : Prop :=
  ∀ z : U, A.continuation.continuedLinearCombination c z =
    A.continuation.linearCombination c z

/-- Actual single-valued represented solutions are exactly the coefficient
fixed space of the supplied continuation. -/
theorem isSingleValued_iff (A : ActualSolutionBasis s E U) (c : Fin s → ℂ) :
    A.IsSingleValued c ↔
      c ∈ matrixFixedSpace A.continuation.coefficientMonodromy := by
  rw [mem_matrixFixedSpace_iff]
  constructor
  · intro h
    apply A.solution_injective
    ext z
    rw [A.solution_apply, A.solution_apply,
      ← A.continuation.continuedLinearCombination_eq]
    exact h z
  · intro h z
    rw [A.continuation.continuedLinearCombination_eq, h]

/-- The native actual solutions which are single-valued under the supplied
continuation.  This is the image of the exact coefficient fixed space under
the complete solution-basis equivalence. -/
def singleValuedSolutionSpace (A : ActualSolutionBasis s E U) :
    Submodule ℂ (E.localSolutionSpace U) :=
  (matrixFixedSpace A.continuation.coefficientMonodromy).map
    A.coefficientEquiv.toLinearMap

/-- Membership of an actual represented solution in the native
single-valued solution space is exactly the actual continuation predicate. -/
theorem solution_mem_singleValuedSolutionSpace_iff
    (A : ActualSolutionBasis s E U) (c : Fin s → ℂ) :
    A.solution c ∈ A.singleValuedSolutionSpace ↔ A.IsSingleValued c := by
  constructor
  · rintro ⟨d, hd, hdc⟩
    change A.solution d = A.solution c at hdc
    have hdc' : d = c := A.solution_injective hdc
    subst d
    exact (A.isSingleValued_iff c).mpr hd
  · intro hc
    refine ⟨c, (A.isSingleValued_iff c).mp hc, ?_⟩
    rfl

/-- The actual frame of a supplied pulled basis is pointwise the original
frame after `q = z ^ e`; this follows from equality with the constructed
ramified continuation, rather than being a separate formal identity. -/
theorem ramified_frame_solution {e : ℕ} {V : Set ℂ}
    (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    (i : Fin s) (z : ℂ) :
    P.frame.solution i z = A.frame.solution i (powerMap e z) := by
  rw [← P.continuation_value, hP,
    FundamentalContinuation.ramifiedPullback_value,
    A.continuation_value]

/-- Consequently every represented pulled actual solution is pointwise the
same coefficient combination of the original basis evaluated at `z ^ e`. -/
theorem ramified_solution_apply {e : ℕ} {V : Set ℂ}
    (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    (c : Fin s → ℂ) (z : V) :
    (P.solution c).1 z =
      A.continuation.linearCombination c (powerMap e z) := by
  rw [P.solution_apply, hP]
  rfl

/-- If `P` is the actual complete pulled basis obtained from `A` and the
supplied `e`-fold continuation, then its global single-valued solutions are
exactly `fixedSpace (M ^ e)`. -/
theorem ramified_isSingleValued_iff {e : ℕ} {V : Set ℂ}
    (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    (c : Fin s → ℂ) :
    P.IsSingleValued c ↔
      c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e) := by
  rw [P.isSingleValued_iff, hP,
    FundamentalContinuation.coefficientMonodromy_ramifiedPullback]

/-- Thus the native actual pulled solution itself belongs to the exact
`M ^ e` single-valued solution subspace precisely when its coefficient vector
is fixed by `M ^ e`. -/
theorem ramified_solution_mem_singleValuedSolutionSpace_iff
    {e : ℕ} {V : Set ℂ} (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    (c : Fin s → ℂ) :
    P.solution c ∈ P.singleValuedSolutionSpace ↔
      c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e) := by
  rw [P.solution_mem_singleValuedSolutionSpace_iff,
    ramified_isSingleValued_iff A P C hP]

/-- Every actual descending single-valued solution remains single-valued
after ramified pullback. -/
theorem IsSingleValued.ramified {e : ℕ} {V : Set ℂ}
    (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    {c : Fin s → ℂ} (hc : A.IsSingleValued c) : P.IsSingleValued c := by
  rw [ramified_isSingleValued_iff A P C hP]
  exact matrixFixedSpace_le_pow A.continuation.coefficientMonodromy e
    ((A.isSingleValued_iff c).mp hc)

/-- A coefficient vector fixed only after the `e`-fold loop gives an actual
pulled single-valued solution which does not descend.  Together with the
root-of-unity fixed-space example, this records that the actual inclusion can
be strict. -/
theorem ramified_singleValued_not_descending {e : ℕ} {V : Set ℂ}
    (A : ActualSolutionBasis s E U)
    (P : ActualSolutionBasis s (E.pullback e) V)
    (C : A.continuation.Iterates)
    (hP : P.continuation = A.continuation.ramifiedPullback C e)
    {c : Fin s → ℂ}
    (hcPow : c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e))
    (hc : c ∉ matrixFixedSpace A.continuation.coefficientMonodromy) :
    P.IsSingleValued c ∧ ¬ A.IsSingleValued c := by
  constructor
  · exact (ramified_isSingleValued_iff A P C hP c).mpr hcPow
  · exact fun h ↦ hc ((A.isSingleValued_iff c).mp h)

end ActualSolutionBasis

namespace AnalyticPowerBranch

/-- Transport any native basis of ordinary-point local solutions through the
actual ramified solution equivalence.  Since the result is again a `Basis`, it
spans every pulled holomorphic solution and leaves no additional logarithmic
mode outside the displayed family. -/
noncomputable def pulledLocalSolutionBasis {ι : Type*} {s e : ℕ}
    (he : e ≠ 0) (E : Equation s) (B : AnalyticPowerBranch e)
    (b : Module.Basis ι ℂ (E.localSolutionSpace B.target)) :
    Module.Basis ι ℂ ((E.pullback e).localSolutionSpace B.source) :=
  b.map (B.localSolutionLinearEquiv he E)

@[simp]
theorem pulledLocalSolutionBasis_apply {ι : Type*} {s e : ℕ}
    (he : e ≠ 0) (E : Equation s) (B : AnalyticPowerBranch e)
    (b : Module.Basis ι ℂ (E.localSolutionSpace B.target)) (i : ι) :
    B.pulledLocalSolutionBasis he E b i =
      B.localSolutionLinearEquiv he E (b i) := rfl

end AnalyticPowerBranch

end RamifiedEulerPullback
end TauCeti
