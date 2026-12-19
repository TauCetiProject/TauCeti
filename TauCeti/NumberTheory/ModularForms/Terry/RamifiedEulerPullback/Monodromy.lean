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

/-- A genuinely single-valued family has the constant system of iterated
continuations. -/
noncomputable def identityIterates (F : FundamentalContinuation ι)
    (hF : F.monodromy = 1) : F.Iterates where
  continued _ := F.value
  zero_eq _ := rfl
  succ_eq _ z := by simp [hF]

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

namespace Equation.OrdinaryBall

/-- The ordinary-derivative jet matrix of the canonical native basis at an
arbitrary point of the ordinary disc. -/
noncomputable def nativeJetMatrix {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun n i ↦ iteratedDeriv n
    (HolomorphicFunctions.extend (B.solutionBasis hs i).val) z

/-- The native jet matrix is the coordinate matrix of the actual
arbitrary-point initial-jet equivalence. -/
theorem nativeJetMatrix_eq_toMatrix {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) B.radius) :
    B.nativeJetMatrix hs z = LinearMap.toMatrix (B.solutionBasis hs)
      (Pi.basisFun ℂ (Fin s)) (B.initialJetEquivAt hs hz).toLinearMap := by
  classical
  ext n i
  simp [nativeJetMatrix, LinearMap.toMatrix_apply,
    initialJetEquivAt_apply, TauCeti.LinearEquation.initialJet_apply]

/-- The canonical native solution basis has nonzero ordinary Wronskian at
every point of the ordinary disc. -/
theorem det_nativeJetMatrix_ne_zero {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) B.radius) :
    Matrix.det (B.nativeJetMatrix hs z) ≠ 0 := by
  rw [B.nativeJetMatrix_eq_toMatrix hs hz]
  exact ((B.initialJetEquivAt hs hz).isUnit_det
    (B.solutionBasis hs) (Pi.basisFun ℂ (Fin s))).ne_zero

/-- The lower-triangular Stirling change of rows from ordinary derivatives
to Euler derivatives at `z`. -/
def eulerStirlingMatrix (s : ℕ) (z : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun n j ↦ if (j : ℕ) ≤ (n : ℕ) then
    (n.val.stirlingSecond j.val : ℂ) * z ^ j.val else 0

/-- The Stirling change of rows is lower triangular. -/
theorem eulerStirlingMatrix_isLowerTriangular (s : ℕ) (z : ℂ) :
    (eulerStirlingMatrix s z).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  simp [eulerStirlingMatrix, Nat.not_le_of_lt hij']

/-- Away from the Euler puncture, the Stirling row change is invertible. -/
theorem det_eulerStirlingMatrix_ne_zero (s : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Matrix.det (eulerStirlingMatrix s z) ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _
    (eulerStirlingMatrix_isLowerTriangular s z)]
  apply Finset.prod_ne_zero_iff.mpr
  intro n _
  simp [eulerStirlingMatrix, Nat.stirlingSecond_self, hz]

/-- The Euler-jet matrix of the canonical native basis. -/
noncomputable def eulerJetMatrix {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun n i ↦ ordinaryExpansion n
    (HolomorphicFunctions.extend (B.solutionBasis hs i).val) z

/-- Euler jets are obtained from ordinary jets by the exact triangular
Stirling row transformation. -/
theorem eulerJetMatrix_eq_mul_nativeJetMatrix {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (z : ℂ) :
    B.eulerJetMatrix hs z = eulerStirlingMatrix s z * B.nativeJetMatrix hs z := by
  classical
  ext n i
  rw [Matrix.mul_apply]
  unfold eulerJetMatrix eulerStirlingMatrix nativeJetMatrix ordinaryExpansion
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    (if j ≤ (n : ℕ) then ((n : ℕ).stirlingSecond j : ℂ) * z ^ j else 0) *
      iteratedDeriv j (HolomorphicFunctions.extend (B.solutionBasis hs i).val) z)]
  calc
    _ = ∑ j ∈ Finset.range ((n : ℕ) + 1),
        (if j ≤ (n : ℕ) then ((n : ℕ).stirlingSecond j : ℂ) * z ^ j else 0) *
          iteratedDeriv j (HolomorphicFunctions.extend (B.solutionBasis hs i).val) z := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      ring
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.mpr n.isLt))
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_succ_le hj))]
      simp

/-- The canonical ordinary-point basis has nonzero Euler Wronskian at every
nonzero point of the ordinary disc. -/
theorem det_eulerJetMatrix_ne_zero {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) B.radius) (hz0 : z ≠ 0) :
    Matrix.det (B.eulerJetMatrix hs z) ≠ 0 := by
  rw [B.eulerJetMatrix_eq_mul_nativeJetMatrix hs z, Matrix.det_mul]
  exact mul_ne_zero (det_eulerStirlingMatrix_ne_zero s hz0)
    (B.det_nativeJetMatrix_ne_zero hs hz)

/-- The native ordinary-disc basis has its genuine single-valued
continuation: every basis function is holomorphic on the whole disc and is
unchanged after a loop.  Thus the actual continuation matrix is the identity,
not an additional monodromy hypothesis. -/
noncomputable def fundamentalContinuation {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) : FundamentalContinuation (Fin s) where
  value z i := HolomorphicFunctions.extend (B.solutionBasis hs i).val z
  monodromy := 1
  continued z i := HolomorphicFunctions.extend (B.solutionBasis hs i).val z
  continuation_eq z := by
    ext i
    simp

/-- The ordinary analytic basis has trivial actual monodromy. -/
@[simp]
theorem fundamentalContinuation_monodromy {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) :
    (B.fundamentalContinuation hs).monodromy = 1 := rfl

/-- Restriction of native analytic solutions on the ordinary disc to actual
Euler solutions on a smaller domain. -/
noncomputable def nativeRestrictionLinearMap {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩) :
    (B.linearEquation hs).solutionSpace →ₗ[ℂ] E.localSolutionSpace V where
  toFun f := ⟨fun z ↦ HolomorphicFunctions.extend f.val z,
    ⟨HolomorphicFunctions.extend f.val,
      (by
        apply Equation.IsSolution.mono
        · apply B.nativeIsSolution_eulerIsSolution hs
          exact ((B.linearEquation hs).mem_solutionSpace f.val).mp f.property
        · exact hVB),
      fun _ ↦ rfl⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    simp [HolomorphicFunctions.extend_apply _ ⟨z, hVB z.property⟩]
  map_smul' c f := by
    apply Subtype.ext
    funext z
    simp [HolomorphicFunctions.extend_apply _ ⟨z, hVB z.property⟩]

/-- On a connected punctured or slit subdomain of an ordinary disc, native
analytic disc solutions are exactly all actual Euler solutions.  Thus no
additional logarithmic solution is hidden by the native analytic model. -/
noncomputable def nativeRestrictionLinearEquiv {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩)
    (hV : IsPreconnected (V : Set ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hzero : ∀ z ∈ V, z ≠ 0) :
    (B.linearEquation hs).solutionSpace ≃ₗ[ℂ] E.localSolutionSpace V := by
  let L := B.nativeRestrictionLinearMap hs hVB
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro f g hfg
    apply (B.initialJetEquivAt hs (hVB hz₀)).injective
    funext j
    have heq : Set.EqOn (HolomorphicFunctions.extend f.val)
        (HolomorphicFunctions.extend g.val) V := by
      intro z hz
      have hz' := congrFun (congrArg Subtype.val hfg) ⟨z, hz⟩
      exact hz'
    have hj := (heq.iteratedDeriv_of_isOpen V.isOpen (j : ℕ)) hz₀
    simpa [initialJetEquivAt_apply,
      TauCeti.LinearEquation.initialJet_apply] using hj
  · intro f
    rcases f.property with ⟨y, hy, hyf⟩
    obtain ⟨g, hgy⟩ :=
      B.exists_nativeSolution_eqOn_of_isPreconnected hs hVB hV hz₀ hy hzero
    refine ⟨g, ?_⟩
    apply Subtype.ext
    funext z
    exact (hgy z.property).symm.trans (hyf z)

end Equation.OrdinaryBall

/-- An actual fundamental family together with all Euler jets that form its
Wronskian frame. -/
structure EulerFundamentalFrame (s : ℕ) (U : Set ℂ) where
  /-- The actual solution functions. -/
  solution : Fin s → ℂ → ℂ
  /-- Their actual recursively related Euler jets. -/
  jet : ∀ i, EulerJet U (solution i)
  /-- Every displayed Euler jet is the actual differentiable jet of the
  displayed solution on the domain. -/
  jet_differentiable : ∀ i n z, z ∈ U → DifferentiableAt ℂ ((jet i).value n) z
  /-- The Euler Wronskian is nonzero away from the puncture. -/
  wronskian_ne_zero : ∀ z ∈ U, z ≠ 0 →
    Matrix.det (fun n i : Fin s ↦ (jet i).value n z) ≠ 0

namespace Equation.OrdinaryBall

/-- Each member of the canonical ordinary-disc basis is an actual native
analytic solution after applying the native extension map. -/
theorem solutionBasis_isSolution {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (i : Fin s) :
    (B.linearEquation hs).IsSolution
      (HolomorphicFunctions.extend (B.solutionBasis hs i).val) :=
  (TauCeti.LinearEquation.mem_solutionSpace _).mp (B.solutionBasis hs i).property

/-- The native ordinary-disc basis, equipped with its genuine Euler jets,
is an actual Euler fundamental frame. -/
noncomputable def eulerFundamentalFrame {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) :
    EulerFundamentalFrame s (Metric.ball (0 : ℂ) B.radius) where
  solution i := HolomorphicFunctions.extend (B.solutionBasis hs i).val
  jet i := _root_.TauCeti.RamifiedEulerPullback.Equation.OrdinaryBall.IsSolution.eulerJet
    B hs (B.solutionBasis_isSolution hs i)
  jet_differentiable i n z hz := differentiableAt_ordinaryExpansion n _ z
    (((B.solutionBasis_isSolution hs i).analyticOnNhd z hz).contDiffAt)
  wronskian_ne_zero _z hz hz0 := B.det_eulerJetMatrix_ne_zero hs hz hz0

end Equation.OrdinaryBall

namespace EulerFundamentalFrame

/-- Restrict an actual Euler fundamental frame to a smaller domain. -/
noncomputable def mono {s : ℕ} {U V : Set ℂ} (F : EulerFundamentalFrame s U)
    (hVU : V ⊆ U) : EulerFundamentalFrame s V where
  solution := F.solution
  jet i :=
    { value := (F.jet i).value
      value_zero := fun z hz ↦ (F.jet i).value_zero z (hVU hz)
      value_succ := fun n z hz ↦ (F.jet i).value_succ n z (hVU hz) }
  jet_differentiable i n z hz := F.jet_differentiable i n z (hVU hz)
  wronskian_ne_zero z hz hz0 := F.wronskian_ne_zero z (hVU hz) hz0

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

/-- Construct the actual ramified fundamental frame.  Its functions are the
original fundamental functions evaluated at `z ^ e`, and its jets are the
all-order chain-rule pullbacks, so the Wronskian assertion is inherited
rather than postulated. -/
noncomputable def ramifiedPullback {s e : ℕ} (B : AnalyticPowerBranch e)
    (F : EulerFundamentalFrame s B.target) (he : e ≠ 0) :
    EulerFundamentalFrame s B.source where
  solution i := F.solution i ∘ powerMap e
  jet i := (F.jet i).pullbackJet e (fun z hz ↦ B.map_source ⟨z, hz⟩)
    (F.jet_differentiable i)
  jet_differentiable i n z hz := by
    change DifferentiableAt ℂ
      (fun w ↦ (e : ℂ) ^ n * (F.jet i).value n (powerMap e w)) z
    exact ((F.jet_differentiable i n _ (B.map_source ⟨z, hz⟩)).comp z
      (differentiableAt_powerMap e z)).const_mul _
  wronskian_ne_zero z hz hz0 := by
    change Matrix.det (F.pulledMatrix e z) ≠ 0
    exact F.det_pulledMatrix_ne_zero he (B.map_source ⟨z, hz⟩) hz0

@[simp]
theorem ramifiedPullback_solution {s e : ℕ}
    (B : AnalyticPowerBranch e) (F : EulerFundamentalFrame s B.target)
    (he : e ≠ 0) (i : Fin s) (z : ℂ) :
    (F.ramifiedPullback B he).solution i z = F.solution i (powerMap e z) := by
  rfl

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

namespace Equation.OrdinaryBall

/-- The canonical native ordinary-disc basis is a complete basis of every
connected punctured or slit Euler solution space inside the ordinary disc.
Its continuation is the genuine whole-disc continuation of the same
functions, so its monodromy is definitionally the identity. -/
noncomputable def actualSolutionBasis {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩)
    (hV : IsPreconnected (V : Set ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hzero : ∀ z ∈ V, z ≠ 0) : ActualSolutionBasis s E V where
  frame := (B.eulerFundamentalFrame hs).mono hVB
  continuation := B.fundamentalContinuation hs
  coefficientEquiv := (B.solutionBasis hs).equivFun.symm.trans
    (B.nativeRestrictionLinearEquiv hs hVB hV hz₀ hzero)
  coefficientEquiv_apply c z := by
    change HolomorphicFunctions.extend
      (((B.solutionBasis hs).equivFun.symm c).val) z = _
    rw [(B.solutionBasis hs).equivFun_symm_apply c]
    simp [EulerFundamentalFrame.mono, eulerFundamentalFrame,
      HolomorphicFunctions.extend_apply _ ⟨z, hVB z.property⟩]
  continuation_value _ _ := rfl

@[simp]
theorem actualSolutionBasis_monodromy {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩)
    (hV : IsPreconnected (V : Set ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hzero : ∀ z ∈ V, z ≠ 0) :
    (B.actualSolutionBasis hs hVB hV hz₀ hzero).continuation.monodromy = 1 := rfl

end Equation.OrdinaryBall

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

/-- Construct the complete pulled fundamental solution from the supplied
original basis, the analytic inverse branch, and the supplied iterated
continuations.  In particular, no pulled basis or compatibility equality is
an additional hypothesis. -/
noncomputable def ramifiedPullback {e : ℕ}
    (B : AnalyticPowerBranch e) (A : ActualSolutionBasis s E B.target)
    (he : e ≠ 0) (C : A.continuation.Iterates) :
    ActualSolutionBasis s (E.pullback e) B.source where
  frame := A.frame.ramifiedPullback B he
  continuation := A.continuation.ramifiedPullback C e
  coefficientEquiv := A.coefficientEquiv.trans (B.localSolutionLinearEquiv he E)
  coefficientEquiv_apply c z := by
    change (A.coefficientEquiv c).1 ⟨powerMap e z, B.map_source z⟩ = _
    rw [A.coefficientEquiv_apply]
    rfl
  continuation_value z i := by
    rw [FundamentalContinuation.ramifiedPullback_value,
      A.continuation_value]
    rfl

@[simp]
theorem ramifiedPullback_continuation {e : ℕ}
    (B : AnalyticPowerBranch e) (A : ActualSolutionBasis s E B.target)
    (he : e ≠ 0) (C : A.continuation.Iterates) :
    (A.ramifiedPullback B he C).continuation =
      A.continuation.ramifiedPullback C e := by
  rfl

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
theorem ramified_frame_solution {e : ℕ} (B : AnalyticPowerBranch e)
    (A : ActualSolutionBasis s E B.target) (he : e ≠ 0)
    (C : A.continuation.Iterates)
    (i : Fin s) (z : ℂ) :
    (A.ramifiedPullback B he C).frame.solution i z =
      A.frame.solution i (powerMap e z) := by
  rfl

/-- Consequently every represented pulled actual solution is pointwise the
same coefficient combination of the original basis evaluated at `z ^ e`. -/
theorem ramified_solution_apply {e : ℕ} (B : AnalyticPowerBranch e)
    (A : ActualSolutionBasis s E B.target) (he : e ≠ 0)
    (C : A.continuation.Iterates)
    (c : Fin s → ℂ) (z : B.source) :
    ((A.ramifiedPullback B he C).solution c).1 z =
      A.continuation.linearCombination c (powerMap e z) := by
  rw [(A.ramifiedPullback B he C).solution_apply]
  simp [ramifiedPullback, FundamentalContinuation.linearCombination]

/-- If `P` is the actual complete pulled basis obtained from `A` and the
supplied `e`-fold continuation, then its global single-valued solutions are
exactly `fixedSpace (M ^ e)`. -/
theorem ramified_isSingleValued_iff {e : ℕ} (B : AnalyticPowerBranch e)
    (A : ActualSolutionBasis s E B.target) (he : e ≠ 0)
    (C : A.continuation.Iterates)
    (c : Fin s → ℂ) :
    (A.ramifiedPullback B he C).IsSingleValued c ↔
      c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e) := by
  rw [(A.ramifiedPullback B he C).isSingleValued_iff]
  change c ∈ matrixFixedSpace
      (A.continuation.ramifiedPullback C e).coefficientMonodromy ↔ _
  rw [
    FundamentalContinuation.coefficientMonodromy_ramifiedPullback]

/-- Thus the native actual pulled solution itself belongs to the exact
`M ^ e` single-valued solution subspace precisely when its coefficient vector
is fixed by `M ^ e`. -/
theorem ramified_solution_mem_singleValuedSolutionSpace_iff
    {e : ℕ} (B : AnalyticPowerBranch e)
    (A : ActualSolutionBasis s E B.target) (he : e ≠ 0)
    (C : A.continuation.Iterates)
    (c : Fin s → ℂ) :
    (A.ramifiedPullback B he C).solution c ∈
        (A.ramifiedPullback B he C).singleValuedSolutionSpace ↔
      c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e) := by
  rw [(A.ramifiedPullback B he C).solution_mem_singleValuedSolutionSpace_iff,
    ramified_isSingleValued_iff B A he C]

/-- Every actual descending single-valued solution remains single-valued
after ramified pullback. -/
theorem IsSingleValued.ramified {e : ℕ} (B : AnalyticPowerBranch e)
    (A : ActualSolutionBasis s E B.target) (he : e ≠ 0)
    (C : A.continuation.Iterates)
    {c : Fin s → ℂ} (hc : A.IsSingleValued c) :
    (A.ramifiedPullback B he C).IsSingleValued c := by
  rw [ramified_isSingleValued_iff B A he C]
  exact matrixFixedSpace_le_pow A.continuation.coefficientMonodromy e
    ((A.isSingleValued_iff c).mp hc)

/-- A coefficient vector fixed only after the `e`-fold loop gives an actual
pulled single-valued solution which does not descend.  Together with the
root-of-unity fixed-space example, this records that the actual inclusion can
be strict. -/
theorem ramified_singleValued_not_descending {e : ℕ}
    (B : AnalyticPowerBranch e) (A : ActualSolutionBasis s E B.target)
    (he : e ≠ 0) (C : A.continuation.Iterates)
    {c : Fin s → ℂ}
    (hcPow : c ∈ matrixFixedSpace (A.continuation.coefficientMonodromy ^ e))
    (hc : c ∉ matrixFixedSpace A.continuation.coefficientMonodromy) :
    (A.ramifiedPullback B he C).IsSingleValued c ∧ ¬ A.IsSingleValued c := by
  constructor
  · exact (ramified_isSingleValued_iff B A he C c).mpr hcPow
  · exact fun h ↦ hc ((A.isSingleValued_iff c).mp h)

end ActualSolutionBasis

namespace Equation.OrdinaryBall

/-- Ramification of an ordinary equation carries the canonically constructed
complete Euler basis.  No original or pulled basis is supplied as a
hypothesis: both are constructed from the native ordinary-disc equation. -/
noncomputable def ramifiedActualSolutionBasis {s e : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (R : AnalyticPowerBranch e)
    (hRopen : IsOpen R.target)
    (hRB : R.target ⊆ Metric.ball (0 : ℂ) B.radius)
    (hR : IsPreconnected R.target) {z₀ : ℂ} (hz₀ : z₀ ∈ R.target)
    (hzero : ∀ z ∈ R.target, z ≠ 0) (he : e ≠ 0) :
    ActualSolutionBasis s (E.pullback e) R.source := by
  let V : TopologicalSpace.Opens ℂ := ⟨R.target, hRopen⟩
  let A := B.actualSolutionBasis hs (V := V) hRB hR hz₀ hzero
  exact A.ramifiedPullback R he
    (A.continuation.identityIterates (B.actualSolutionBasis_monodromy
      hs (V := V) hRB hR hz₀ hzero))

/-- The complete ramified ordinary basis has actual identity monodromy; in
particular every one of its solutions is holomorphic and single-valued, with
no hidden logarithmic mode. -/
@[simp]
theorem ramifiedActualSolutionBasis_monodromy {s e : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (R : AnalyticPowerBranch e)
    (hRopen : IsOpen R.target)
    (hRB : R.target ⊆ Metric.ball (0 : ℂ) B.radius)
    (hR : IsPreconnected R.target) {z₀ : ℂ} (hz₀ : z₀ ∈ R.target)
    (hzero : ∀ z ∈ R.target, z ≠ 0) (he : e ≠ 0) :
    (B.ramifiedActualSolutionBasis hs R hRopen hRB hR hz₀ hzero he).continuation.monodromy =
      1 := by
  change (1 : Matrix (Fin s) (Fin s) ℂ) ^ e = 1
  exact one_pow e

end Equation.OrdinaryBall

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
