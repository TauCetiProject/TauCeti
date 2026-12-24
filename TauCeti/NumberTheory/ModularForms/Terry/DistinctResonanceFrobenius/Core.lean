/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.ODE.Complex.System
public import TauCeti.Analysis.ODE.Gronwall.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.GlobalBranch
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.NumberTheory.ModularForms.Terry.DistinctResonanceFrobenius.AnalyticContinuation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
/-!
# Core constructions for fundamental systems at a distinct integral resonance
The cusp-indicial background appears in TauCetiRoadmap,
`ModularCovariantDifferentialEquations/README.md`, §3.5, as accepted in roadmap PR 5007.  The full
formal scope is the complete distinct-integral-resonance logarithmic fundamental system.  The
accepted-files packet has SHA-256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
The first section isolates the exact two-dimensional obstruction which every generic construction
must retain.  It is deliberately stated in matrix form: the degree-one coefficient operator has a
nonzero kernel, while the same matrix is obtained as a commutator and therefore supplies the
logarithmic correction.  The resulting fundamental matrix has an exact unipotent right deck law.
This is the required forced-logarithm consumer, not an assumption about the generic system.
-/
public noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
namespace TauCeti
namespace DistinctResonanceFrobenius
/-! ## The rank-two obstruction and its logarithmic correction -/
/-- The semisimple residue with the distinct integer-separated eigenvalues `0` and `1`. -/
@[expose] def forcedResidue : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 0, 1]
/-- The degree-one coupling in the system `q Y' = (forcedResidue + q forcedCoupling) Y`. -/
@[expose]
def forcedCoupling : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 1, 0]
/-- The coefficient operator at Taylor degree `n` for the gauge equation
`q H' = A H - H B`, specialized to a constant residue on both sides. -/
def coefficientOperator (A₀ : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (n : ℂ) • X - A₀ * X + X * A₀
/-- The resonant coupling is nonzero. -/
theorem forcedCoupling_ne_zero : forcedCoupling ≠ 0 := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [forcedCoupling] at h10
/-- The degree-one coefficient operator is singular in the resonant direction. -/
@[simp]
theorem coefficientOperator_one_forcedCoupling :
    coefficientOperator forcedResidue 1 forcedCoupling = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficientOperator, forcedResidue, forcedCoupling]
/-- The actual degree-one forcing lies outside the range of the resonant coefficient operator.
Thus the ordinary power-series gauge equation is obstructed; the logarithm is not a choice of
normalization. -/
theorem coefficientOperator_one_ne_forcedCoupling
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    coefficientOperator forcedResidue 1 X ≠ forcedCoupling := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  have hz : coefficientOperator forcedResidue 1 X 1 0 = 0 := by
    simp [coefficientOperator, forcedResidue, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
  rw [hz] at h10
  simp [forcedCoupling] at h10
/-- The same resonant direction is the commutator which creates the logarithmic correction. -/
theorem forcedResidue_commutator :
    forcedResidue * forcedCoupling - forcedCoupling * forcedResidue = forcedCoupling := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedResidue, forcedCoupling]
/-- The resonant direction is square-zero. -/
@[simp]
theorem forcedCoupling_sq : forcedCoupling * forcedCoupling = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedCoupling, Matrix.mul_apply, Fin.sum_univ_two]
/-! ## The exact forced-logarithm fundamental matrix and deck law -/
/-- The coefficient matrix `A(q) = [[0,0],[q,1]]` required by the independent consumer. -/
def forcedSystemMatrix (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  forcedResidue + q • forcedCoupling
/-- Entrywise identification with the required independent-consumer matrix. -/
theorem forcedSystemMatrix_eq (q : ℂ) :
    forcedSystemMatrix q = !![(0 : ℂ), 0; q, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [forcedSystemMatrix, forcedResidue, forcedCoupling]
/-- The fundamental matrix on a logarithm cover, written with `q` and its chosen logarithm `z`
as separate arguments.  Later analytic results specialize `q` to `exp z`. -/
def forcedFundamentalAt (q z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; q * z, q]
/-- Its determinant is exactly `q`, so it is invertible throughout the punctured disc. -/
@[simp]
theorem det_forcedFundamentalAt (q z : ℂ) :
    (forcedFundamentalAt q z).det = q := by
  simp [forcedFundamentalAt, Matrix.det_fin_two]
/-- The formal `z`-derivative of `forcedFundamentalAt (exp z) z`; the analytic layer proves that
this is its actual derivative after substituting `q = exp z`. -/
def forcedFundamentalDerivAt (q z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; q * (z + 1), q]
/-- The forced model satisfies the logarithm-cover differential equation algebraically. -/
theorem forcedSystemMatrix_mul_forcedFundamentalAt (q z : ℂ) :
    forcedSystemMatrix q * forcedFundamentalAt q z = forcedFundamentalDerivAt q z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedSystemMatrix, forcedResidue, forcedCoupling, forcedFundamentalAt,
      forcedFundamentalDerivAt, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_comm]
/-- The forced fundamental matrix after the analytic specialization `q = exp z`. -/
def forcedFundamental (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  forcedFundamentalAt (exp z) z
/-- The specialized matrix has the expected derivative on the logarithm cover. -/
theorem hasDerivAt_forcedFundamental (z : ℂ) :
    HasDerivAt forcedFundamental (forcedFundamentalDerivAt (exp z) z) z := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  fin_cases i <;> fin_cases j
  · simpa [forcedFundamental, forcedFundamentalAt, forcedFundamentalDerivAt] using
      hasDerivAt_const z (1 : ℂ)
  · simpa [forcedFundamental, forcedFundamentalAt, forcedFundamentalDerivAt] using
      hasDerivAt_const z (0 : ℂ)
  · change HasDerivAt (fun x : ℂ => exp x * x) (exp z * (z + 1)) z
    convert (Complex.hasDerivAt_exp z).mul (hasDerivAt_id z) using 1
    · funext x
      rfl
    · simp
      ring
  · simpa [forcedFundamental, forcedFundamentalAt, forcedFundamentalDerivAt] using
      Complex.hasDerivAt_exp z
/-- Thus the explicit forced-logarithm matrix solves the actual logarithm-cover system. -/
theorem forcedFundamental_isSolution (z : ℂ) :
    HasDerivAt forcedFundamental
      (forcedSystemMatrix (exp z) * forcedFundamental z) z := by
  rw [forcedFundamental, forcedSystemMatrix_mul_forcedFundamentalAt]
  exact hasDerivAt_forcedFundamental z
/-- The actual forced-logarithm fundamental matrix is nonsingular at every cover point. -/
theorem det_forcedFundamental_ne_zero (z : ℂ) : (forcedFundamental z).det ≠ 0 := by
  simp [forcedFundamental]
/-- The solution with constant coordinate vector `c` in the explicit forced fundamental matrix. -/
def forcedCombination (c : Fin 2 → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  forcedFundamental z *ᵥ c

/-- Every constant linear combination of the two explicit columns solves the forced system. -/
theorem forcedCombination_isSolution (c : Fin 2 → ℂ) (z : ℂ) :
    HasDerivAt (forcedCombination c)
      (forcedSystemMatrix (exp z) *ᵥ forcedCombination c z) z := by
  change HasDerivAt (fun w => forcedFundamental w *ᵥ c)
    (forcedSystemMatrix (exp z) *ᵥ (forcedFundamental z *ᵥ c)) z
  convert HasDerivAt.mulVec_const (d := 2) (hasDerivAt_forcedFundamental z) c using 1
  rw [Matrix.mulVec_mulVec, forcedFundamental, forcedSystemMatrix_mul_forcedFundamentalAt]

/-- At the base point `z = 0`, the explicit fundamental matrix is the identity. -/
@[simp]
theorem forcedCombination_zero (c : Fin 2 → ℂ) : forcedCombination c 0 = c := by
  change forcedFundamental 0 *ᵥ c = c
  rw [show forcedFundamental 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [forcedFundamental, forcedFundamentalAt]]
  exact Matrix.one_mulVec c

/-- Every entire solution of the forced rank-two system has a unique constant coordinate vector.
This is the full solution-basis assertion for the required forced-logarithm consumer. -/
theorem forcedSolution_existsUnique (y : ℂ → Fin 2 → ℂ)
    (hy : ∀ z : ℂ, HasDerivAt y (forcedSystemMatrix (exp z) *ᵥ y z) z) :
    ∃! c : Fin 2 → ℂ, y = forcedCombination c := by
  have hA : ∀ i j : Fin 2,
      ContinuousOn (fun z : ℂ => forcedSystemMatrix (exp z) i j) Set.univ := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun z : ℂ => (0 : ℂ) + exp z * 0) Set.univ
      fun_prop
    · change ContinuousOn (fun z : ℂ => (0 : ℂ) + exp z * 0) Set.univ
      fun_prop
    · change ContinuousOn (fun z : ℂ => (0 : ℂ) + exp z * 1) Set.univ
      fun_prop
    · change ContinuousOn (fun z : ℂ => (1 : ℂ) + exp z * 0) Set.univ
      fun_prop
  have heq : Set.EqOn y (forcedCombination (y 0)) Set.univ :=
    isOpen_univ.eqOn_of_hasDerivAt_mulVec isPreconnected_univ hA
      (fun z _ => hy z) (fun z _ => forcedCombination_isSolution (y 0) z)
      (Set.mem_univ 0) (forcedCombination_zero (y 0)).symm
  refine ⟨y 0, funext fun z => heq (Set.mem_univ z), ?_⟩
  intro c hc
  have h0 := congrFun hc 0
  simpa using h0.symm

/-- The unipotent right monodromy associated with a deck translation by `τ`. -/
@[expose] def unipotentDeck (τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; τ, 1]

/-- Exact deck law before the analytic specialization `q = exp z`: changing the logarithm by `τ`
right-multiplies the fundamental matrix by the unipotent deck matrix. -/
theorem forcedFundamentalAt_add (q z τ : ℂ) :
    forcedFundamentalAt q (z + τ) = forcedFundamentalAt q z * unipotentDeck τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedFundamentalAt, unipotentDeck, Matrix.mul_apply, Fin.sum_univ_two,
      mul_add]

/-- Any period of the exponential gives the corresponding exact right deck law.  The canonical
deck translation is obtained by taking `τ = 2 * π * I`. -/
theorem forcedFundamental_add_of_exp_eq {z τ : ℂ} (hτ : exp (z + τ) = exp z) :
    forcedFundamental (z + τ) = forcedFundamental z * unipotentDeck τ := by
  change forcedFundamentalAt (exp (z + τ)) (z + τ) =
    forcedFundamentalAt (exp z) z * unipotentDeck τ
  rw [hτ]
  exact forcedFundamentalAt_add _ _ _

/-- Exact canonical deck law for the universal exponential cover. -/
theorem forcedFundamental_deck (z : ℂ) :
    forcedFundamental (z + 2 * (Real.pi : ℂ) * I) =
      forcedFundamental z * unipotentDeck (2 * (Real.pi : ℂ) * I) :=
  forcedFundamental_add_of_exp_eq (Complex.exp_periodic z)

/-- The nilpotent part of the forced deck transformation is exactly `τ forcedCoupling`. -/
theorem unipotentDeck_sub_one (τ : ℂ) :
    unipotentDeck τ - 1 = τ • forcedCoupling := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentDeck, forcedCoupling]

/-- The deck transformation has nilpotent part of index at most two. -/
theorem unipotentDeck_nilpotent_part_sq (τ : ℂ) :
    (unipotentDeck τ - 1) * (unipotentDeck τ - 1) = 0 := by
  rw [unipotentDeck_sub_one]
  simp [forcedCoupling_sq]

/-- A nonzero deck translation gives genuinely nontrivial monodromy, despite the semisimple
residue `diag(0,1)`. -/
theorem unipotentDeck_ne_one {τ : ℂ} (hτ : τ ≠ 0) : unipotentDeck τ ≠ 1 := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  apply hτ
  simpa [unipotentDeck] using h10

/-- Hence the canonical deck monodromy of the forced model is genuinely nontrivial. -/
theorem unipotentDeck_two_pi_mul_I_ne_one :
    unipotentDeck (2 * (Real.pi : ℂ) * I) ≠ 1 := by
  apply unipotentDeck_ne_one
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-! ## A nonreal common shift -/
/-- Elementary derivative used by the shifted and higher-rank explicit consumers. -/
theorem hasDerivAt_exp_const_mul (a z : ℂ) :
    HasDerivAt (fun w : ℂ => exp (a * w)) (a * exp (a * z)) z := by
  simpa [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)

/-- Adding a common exponent `σ` preserves the integer difference of the two residue eigenvalues. -/
def shiftedForcedSystemMatrix (σ q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![σ, (0 : ℂ); q, σ + 1]

/-- The shifted forced fundamental matrix on the logarithm cover. -/
def shiftedForcedFundamental (σ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (σ * z) • forcedFundamental z

/-- The shifted matrix solves the actual cover system. -/
theorem shiftedForcedFundamental_isSolution (σ z : ℂ) :
    HasDerivAt (shiftedForcedFundamental σ)
      (shiftedForcedSystemMatrix σ (exp z) * shiftedForcedFundamental σ z) z := by
  have hA : shiftedForcedSystemMatrix σ (exp z) = σ • 1 + forcedSystemMatrix (exp z) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftedForcedSystemMatrix, forcedSystemMatrix, forcedResidue, forcedCoupling]
  change HasDerivAt (fun w : ℂ => exp (σ * w) • forcedFundamental w)
    (shiftedForcedSystemMatrix σ (exp z) * (exp (σ * z) • forcedFundamental z)) z
  rw [hA, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  simp only [smul_smul, forcedFundamental, forcedSystemMatrix_mul_forcedFundamentalAt]
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  have hFij := hasDerivAt_pi.1
    (HasDerivAt.matrixColumn (d := 2) (hasDerivAt_forcedFundamental z) j) i
  convert (hasDerivAt_exp_const_mul σ z).mul hFij using 1
  all_goals rfl

/-- Its determinant never vanishes, including for a genuinely nonreal `σ`. -/
theorem det_shiftedForcedFundamental_ne_zero (σ z : ℂ) :
    (shiftedForcedFundamental σ z).det ≠ 0 := by
  simp [shiftedForcedFundamental, forcedFundamental, forcedFundamentalAt, Matrix.det_fin_two,
    Complex.exp_ne_zero]

/-- Scalar-times-unipotent deck matrix for a shifted exponent. -/
def shiftedDeck (σ τ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (σ * τ) • unipotentDeck τ

/-- Exact deck law for a shifted forced model, assuming `τ` is a period of `exp`. -/
theorem shiftedForcedFundamental_add_of_exp_eq {σ z τ : ℂ}
    (hτ : exp (z + τ) = exp z) :
    shiftedForcedFundamental σ (z + τ) =
      shiftedForcedFundamental σ z * shiftedDeck σ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftedForcedFundamental, shiftedDeck, forcedFundamental, forcedFundamentalAt,
      unipotentDeck, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_add, hτ]
  all_goals ring

/-- Canonical deck law for the shifted model. -/
theorem shiftedForcedFundamental_deck (σ z : ℂ) :
    shiftedForcedFundamental σ (z + 2 * (Real.pi : ℂ) * I) =
      shiftedForcedFundamental σ z * shiftedDeck σ (2 * (Real.pi : ℂ) * I) :=
  shiftedForcedFundamental_add_of_exp_eq (Complex.exp_periodic z)

/-! ## The log-free comparison -/

/-- The log-free fundamental matrix for the same residue with zero positive-degree coupling. -/
@[expose]
def logFreeFundamentalAt (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, q]

@[simp]
theorem det_logFreeFundamentalAt (q : ℂ) : (logFreeFundamentalAt q).det = q := by
  simp [logFreeFundamentalAt, Matrix.det_fin_two]

/-- The formal logarithm-cover derivative of the log-free comparison matrix. -/
def logFreeFundamentalDerivAt (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 0, q]

/-- Algebraic differential equation for the log-free comparison. -/
theorem forcedResidue_mul_logFreeFundamentalAt (q : ℂ) :
    forcedResidue * logFreeFundamentalAt q = logFreeFundamentalDerivAt q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedResidue, logFreeFundamentalAt, logFreeFundamentalDerivAt, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The actual log-free fundamental matrix on the logarithm cover. -/
def logFreeFundamental (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  logFreeFundamentalAt (exp z)

/-- The log-free comparison solves the uncoupled logarithm-cover system. -/
theorem logFreeFundamental_isSolution (z : ℂ) :
    HasDerivAt logFreeFundamental (forcedResidue * logFreeFundamental z) z := by
  rw [logFreeFundamental, forcedResidue_mul_logFreeFundamentalAt]
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  fin_cases i <;> fin_cases j
  · simpa [logFreeFundamental, logFreeFundamentalAt, logFreeFundamentalDerivAt] using
      hasDerivAt_const z (1 : ℂ)
  · simpa [logFreeFundamental, logFreeFundamentalAt, logFreeFundamentalDerivAt] using
      hasDerivAt_const z (0 : ℂ)
  · simpa [logFreeFundamental, logFreeFundamentalAt, logFreeFundamentalDerivAt] using
      hasDerivAt_const z (0 : ℂ)
  · simpa [logFreeFundamental, logFreeFundamentalAt, logFreeFundamentalDerivAt] using
      Complex.hasDerivAt_exp z

/-- The actual log-free comparison is nonsingular everywhere on the cover. -/
theorem det_logFreeFundamental_ne_zero (z : ℂ) : (logFreeFundamental z).det ≠ 0 := by
  simp [logFreeFundamental]

/-- Constant-coordinate solutions in the log-free comparison fundamental matrix. -/
def logFreeCombination (c : Fin 2 → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  logFreeFundamental z *ᵥ c

/-- Each constant linear combination solves the uncoupled resonant system. -/
theorem logFreeCombination_isSolution (c : Fin 2 → ℂ) (z : ℂ) :
    HasDerivAt (logFreeCombination c) (forcedResidue *ᵥ logFreeCombination c z) z := by
  change HasDerivAt (fun w => logFreeFundamental w *ᵥ c)
    (forcedResidue *ᵥ (logFreeFundamental z *ᵥ c)) z
  convert HasDerivAt.mulVec_const (d := 2) (logFreeFundamental_isSolution z) c using 1
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem logFreeCombination_zero (c : Fin 2 → ℂ) : logFreeCombination c 0 = c := by
  change logFreeFundamental 0 *ᵥ c = c
  rw [show logFreeFundamental 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [logFreeFundamental, logFreeFundamentalAt]]
  exact Matrix.one_mulVec c

/-- The zero-coupling resonant model also has a complete unique basis, but no logarithm. -/
theorem logFreeSolution_existsUnique (y : ℂ → Fin 2 → ℂ)
    (hy : ∀ z : ℂ, HasDerivAt y (forcedResidue *ᵥ y z) z) :
    ∃! c : Fin 2 → ℂ, y = logFreeCombination c := by
  have hA : ∀ i j : Fin 2,
      ContinuousOn (fun _ : ℂ => forcedResidue i j) Set.univ := by
    intros
    fun_prop
  have heq : Set.EqOn y (logFreeCombination (y 0)) Set.univ :=
    isOpen_univ.eqOn_of_hasDerivAt_mulVec isPreconnected_univ hA
      (fun z _ => hy z) (fun z _ => logFreeCombination_isSolution (y 0) z)
      (Set.mem_univ 0) (logFreeCombination_zero (y 0)).symm
  refine ⟨y 0, funext fun z => heq (Set.mem_univ z), ?_⟩
  intro c hc
  have h0 := congrFun hc 0
  simpa using h0.symm

/-- The logarithm occurs in the single-valued meromorphic factor times a unipotent polynomial in
the chosen logarithm. -/
theorem forcedFundamentalAt_factorization (q z : ℂ) :
    forcedFundamentalAt q z = logFreeFundamentalAt q * unipotentDeck z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forcedFundamentalAt, logFreeFundamentalAt, unipotentDeck, Matrix.mul_apply,
      Fin.sum_univ_two]
/-- The actual forced cover fundamental has the same single-valued/logarithmic factorization. -/
theorem forcedFundamental_factorization (z : ℂ) : forcedFundamental z =
    logFreeFundamentalAt (exp z) * unipotentDeck z := forcedFundamentalAt_factorization (exp z) z
/-- With `q` fixed by a deck translation, the log-free model has identity deck monodromy. -/
theorem logFreeFundamentalAt_deck (q : ℂ) :
    logFreeFundamentalAt q = logFreeFundamentalAt q * (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp

/-- A period of the exponential acts trivially on the log-free comparison. -/
theorem logFreeFundamental_add_of_exp_eq {z τ : ℂ} (hτ : exp (z + τ) = exp z) :
    logFreeFundamental (z + τ) = logFreeFundamental z := by
  change logFreeFundamentalAt (exp (z + τ)) = logFreeFundamentalAt (exp z)
  rw [hτ]

/-- The same canonical deck translation is trivial in the zero-coupling resonant model. -/
theorem logFreeFundamental_deck (z : ℂ) :
    logFreeFundamental (z + 2 * (Real.pi : ℂ) * I) = logFreeFundamental z :=
  logFreeFundamental_add_of_exp_eq (Complex.exp_periodic z)

/-! ## Exact output types for the generic construction -/

section GenericEndpoint

variable {d : ℕ}

/-- The already-known right side of the degree-`n` regular-singular gauge recurrence, after the
constant term has been moved to the coefficient operator. -/
def coefficientForcing (A H : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range n, A (k + 1) * H (n - 1 - k)

/-- The degree-`n` coefficient operator for `q H' = A H - H B` in arbitrary rank. -/
def gaugeCoefficientOperator (A₀ B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (n : ℂ) • X - A₀ * X + X * B

/-- The power-series gauge equation implies the exact coefficient-operator equation. -/
theorem gaugeCoefficientOperator_eq_forcing
    (A H : ℕ → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (h : (n : ℂ) • H n =
      A 0 * H n - H n * B + coefficientForcing A H n) :
    gaugeCoefficientOperator (A 0) B n (H n) = coefficientForcing A H n := by
  rw [gaugeCoefficientOperator, h]
  abel

/-- Conversely, the coefficient-operator equation is precisely the degree-`n` power-series gauge
equation; no compatibility or nonresonance hypothesis is hidden in the reformulation. -/
theorem gaugeCoefficientEquation_of_operator_eq
    (A H : ℕ → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (h : gaugeCoefficientOperator (A 0) B n (H n) = coefficientForcing A H n) :
    (n : ℂ) • H n = A 0 * H n - H n * B + coefficientForcing A H n := by
  calc
    (n : ℂ) • H n = gaugeCoefficientOperator (A 0) B n (H n) + A 0 * H n - H n * B := by
      simp only [gaugeCoefficientOperator]
      abel
    _ = coefficientForcing A H n + A 0 * H n - H n * B := by rw [h]
    _ = A 0 * H n - H n * B + coefficientForcing A H n := by abel

@[simp]
theorem coefficientForcing_zero (A H : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    coefficientForcing A H 0 = 0 := by
  simp [coefficientForcing]

@[simp]
theorem coefficientForcing_one (A H : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    coefficientForcing A H 1 = A 1 * H 0 := by
  simp [coefficientForcing]

/-- Taylor coefficients of the required forced rank-two system. -/
def forcedSystemCoeff : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => forcedResidue
  | 1 => forcedCoupling
  | _ => 0

/-- The normalized zeroth gauge coefficient used to expose the first obstruction. -/
def normalizedGaugeSeed : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | _ => 0

/-- The first recurrence forcing is precisely the nonzero resonant coupling. -/
theorem forcedCoefficientForcing_one :
    coefficientForcing forcedSystemCoeff normalizedGaugeSeed 1 = forcedCoupling := by
  simp [forcedSystemCoeff, normalizedGaugeSeed]

/-- Consequently no ordinary analytic gauge coefficient can solve the first resonant recurrence. -/
theorem no_ordinary_first_gauge_coefficient :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      coefficientOperator forcedResidue 1 X =
        coefficientForcing forcedSystemCoeff normalizedGaugeSeed 1 := by
  rw [forcedCoefficientForcing_one]
  exact fun h => coefficientOperator_one_ne_forcedCoupling h.choose h.choose_spec

/-- The logarithm cover of the punctured disc `0 < ‖q‖ < R`, represented by `q = exp z`. -/
@[expose] def coverRegion (R : ℝ) : Set ℂ :=
  {z | z.re < Real.log R}

/-- The exponential half-plane is open. -/
theorem isOpen_coverRegion (R : ℝ) : IsOpen (coverRegion R) := by
  change IsOpen {z : ℂ | z.re < Real.log R}
  exact isOpen_lt Complex.continuous_re continuous_const

/-- The exponential half-plane is convex. -/
theorem convex_coverRegion (R : ℝ) : Convex ℝ (coverRegion R) := by
  exact convex_halfSpace_re_lt (Real.log R)

/-- The half-plane is simply connected. -/
theorem isSimplyConnected_coverRegion (R : ℝ) : IsSimplyConnected (coverRegion R) := by
  let : ContractibleSpace (coverRegion R) :=
    (convex_coverRegion R).contractibleSpace
      ⟨(Real.log R - 1 : ℝ), by change Real.log R - 1 < Real.log R; linarith⟩
  change SimplyConnectedSpace (coverRegion R)
  infer_instance

/-- A canonical point one real unit inside the cover half-plane. -/
def coverBase (R : ℝ) : ℂ :=
  (Real.log R - 1 : ℝ)

@[simp]
theorem coverBase_mem (R : ℝ) : coverBase R ∈ coverRegion R := by
  change Real.log R - 1 < Real.log R
  linarith

/-- Every cover point exponentiates into the open disc of radius `R`. -/
theorem norm_exp_lt_radius {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ coverRegion R) :
    ‖exp z‖ < R := by
  rw [Complex.norm_exp, ← Real.exp_log hR]
  exact Real.exp_lt_exp.mpr hz

/-- A full fundamental matrix on the logarithm cover.  In particular, `represents` records the
required existence and uniqueness of the constant coordinate vector for every analytic solution;
it is a conclusion to be constructed, rather than an input to the generic theorem. -/
structure CoverFundamental (R : ℝ) (A : ℂ → Matrix (Fin d) (Fin d) ℂ) where
  /-- The constructed fundamental matrix on the logarithm cover. -/ Y : ℂ → Matrix (Fin d) (Fin d) ℂ
  isSolution : ∀ z ∈ coverRegion R,
    HasDerivAt Y (A (exp z) * Y z) z
  det_ne_zero : ∀ z ∈ coverRegion R, (Y z).det ≠ 0
  represents : ∀ y : ℂ → Fin d → ℂ,
    (∀ z ∈ coverRegion R, HasDerivAt y (A (exp z) *ᵥ y z) z) →
      ∃! c : Fin d → ℂ, ∀ z ∈ coverRegion R, y z = Y z *ᵥ c
/-- Matrix eigenvalue predicate stated directly on vectors. -/
@[expose]
def IsMatrixEigenvalue (M : Matrix (Fin d) (Fin d) ℂ) (μ : ℂ) : Prop :=
  ∃ v : Fin d → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v
/-- The multiset of deck eigenvalues equals the multiset of residue eigenvalues mapped by
`α ↦ exp (2πiα)`, counting algebraic multiplicities. -/
@[expose] def MonodromySpectrumMatchesResidue
    (A₀ M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (Matrix.charpoly M).roots =
    (Matrix.charpoly A₀).roots.map (fun α => exp (2 * (Real.pi : ℂ) * I * α))
/-- Exact right deck monodromy of a cover fundamental matrix. -/
structure DeckMonodromy {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (F : CoverFundamental R A) where
  /-- The exact right deck matrix. -/ M : Matrix (Fin d) (Fin d) ℂ
  law : ∀ z ∈ coverRegion R,
    F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M
/-- A scalar germ has a finite Laurent principal part when multiplication by one fixed nonnegative
power of `q` extends analytically across zero. -/
@[expose] def HasFinitePrincipalPart (f : ℂ → ℂ) : Prop :=
  ∃ N : ℕ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ q : ℂ, q ≠ 0 → f q = (q ^ N)⁻¹ * g q

/-- A germ analytic at zero has an empty (hence finite) principal part. -/
theorem _root_.AnalyticAt.hasFinitePrincipalPart {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFinitePrincipalPart f := by
  exact ⟨0, f, hf, by simp⟩

/-- Every entry of the explicit forced model's single-valued gauge is holomorphic at zero and
therefore has a finite principal part. -/
theorem logFreeFundamentalAt_hasFinitePrincipalPart (i j : Fin 2) :
    HasFinitePrincipalPart (fun q => logFreeFundamentalAt q i j) := by
  apply AnalyticAt.hasFinitePrincipalPart
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0
    fun_prop
  · change AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0
    fun_prop
  · change AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0
    fun_prop
  · change AnalyticAt ℂ (fun q : ℂ => q) 0
    fun_prop

/-- The Levelt gauge data required by the endpoint.  Meromorphicity is made quantitative by
`finitePrincipalPart`; no analytic invertible extension with `H 0 = 1` is assumed. -/
structure MeromorphicGaugeData {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (F : CoverFundamental R A) (D : DeckMonodromy F) where
  /-- The normalized constant logarithm of the deck matrix. -/ B : Matrix (Fin d) (Fin d) ℂ
  /-- The single-valued meromorphic Levelt gauge. -/ H : ℂ → Matrix (Fin d) (Fin d) ℂ
  exponential_eq_monodromy :
    NormedSpace.exp ((2 * (Real.pi : ℂ) * I) • B) = D.M
  normalizedEigenvalues : ∀ β : ℂ, IsMatrixEigenvalue B β → 0 ≤ β.re ∧ β.re < 1
  singleValuedFactorization : ∀ z ∈ coverRegion R,
    F.Y z = H (exp z) * NormedSpace.exp (z • B)
  holomorphicOnPuncturedDisc : ∀ i j,
    AnalyticOnNhd ℂ (fun q => H q i j) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R}
  det_ne_zero : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → (H q).det ≠ 0
  finitePrincipalPart : ∀ i j, HasFinitePrincipalPart (fun q => H q i j)
  finiteOrderGrowth :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r → ‖H q‖ ≤ C / ‖q‖ ^ N

/-- A Weierstrass-majorant formulation of normal convergence on a set. -/
@[expose] def NormallyConvergentOn {E : Type*} [NormedAddCommGroup E]
    (term : ℕ → ℂ → E) (K : Set ℂ) : Prop :=
  ∃ majorant : ℕ → ℝ, Summable majorant ∧
    ∀ n z, z ∈ K → ‖term n z‖ ≤ majorant n

/-- Normal convergence of an analytic series and every iterated derivative on compact subsets of
`U`.  Analyticity is recorded separately because `iteratedDeriv` is totalized outside the locus of
complex differentiability. -/
@[expose] def NormallyConvergentWithDerivatives
    (term : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∀ n, AnalyticOnNhd ℂ (term n) U) ∧
    ∀ k : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      NormallyConvergentOn (fun n z => iteratedDeriv k (term n) z) K

/-- Every summand of a normally convergent analytic series is analytic near its domain. -/
theorem NormallyConvergentWithDerivatives.analyticOnNhd
    {term : ℕ → ℂ → ℂ} {U : Set ℂ} (h : NormallyConvergentWithDerivatives term U) (n : ℕ) :
    AnalyticOnNhd ℂ (term n) U :=
  h.1 n

/-- Extract normal convergence of a chosen iterated derivative on a compact subset. -/
theorem NormallyConvergentWithDerivatives.normallyConvergentOn_iteratedDeriv
    {term : ℕ → ℂ → ℂ} {U K : Set ℂ} (h : NormallyConvergentWithDerivatives term U)
    (k : ℕ) (hK : IsCompact K) (hKU : K ⊆ U) :
    NormallyConvergentOn (fun n z => iteratedDeriv k (term n) z) K :=
  h.2 k K hK hKU

/-- Every iterated derivative of every summand is analytic at each point of the domain. -/
theorem NormallyConvergentWithDerivatives.analyticAt_iteratedDeriv
    {term : ℕ → ℂ → ℂ} {U : Set ℂ} (h : NormallyConvergentWithDerivatives term U)
    (n k : ℕ) {z : ℂ} (hz : z ∈ U) :
    AnalyticAt ℂ (iteratedDeriv k (term n)) z :=
  by
    simpa only [iteratedDeriv_eq_iterate (𝕜 := ℂ) (F := ℂ)] using
      (h.analyticOnNhd n z hz).iterated_deriv k

/-- Every iterated derivative of every summand is complex differentiable on the domain. -/
theorem NormallyConvergentWithDerivatives.differentiableAt_iteratedDeriv
    {term : ℕ → ℂ → ℂ} {U : Set ℂ} (h : NormallyConvergentWithDerivatives term U)
    (n k : ℕ) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (iteratedDeriv k (term n)) z :=
  (h.analyticAt_iteratedDeriv n k hz).differentiableAt

/-- On the empty domain the analytic and normal-convergence conditions are vacuous. -/
theorem normallyConvergentWithDerivatives_empty (term : ℕ → ℂ → ℂ) :
    NormallyConvergentWithDerivatives term ∅ := by
  refine ⟨fun _ z hz => hz.elim, ?_⟩
  intro k K _hK hKU
  refine ⟨fun _ => 0, summable_zero, ?_⟩
  intro n z hz
  exact (hKU hz).elim

/-- The zero series is normally convergent with all derivatives on every domain. -/
theorem normallyConvergentWithDerivatives_zero (U : Set ℂ) :
    NormallyConvergentWithDerivatives (fun _ _ => 0) U := by
  refine ⟨fun _ => analyticOnNhd_const, ?_⟩
  intro k K _hK _hKU
  refine ⟨fun _ => 0, summable_zero, ?_⟩
  intro _n _z _hz
  change ‖iteratedDeriv k (0 : ℂ → ℂ) _z‖ ≤ 0
  simp

/-- A convergent Laurent germ with a finite principal part and explicit normal convergence of every
derivative after clearing that principal part. -/
structure ConvergentLaurentGerm (R : ℝ) (f : ℂ → ℂ) where
  /-- A power that clears the finite principal part. -/ poleOrder : ℕ
  /-- Coefficients of the pole-cleared power series. -/ coefficient : ℕ → ℂ
  expansion : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
    HasSum (fun n => coefficient n * q ^ n) (q ^ poleOrder * f q)
  normallyConvergent : NormallyConvergentWithDerivatives
    (fun n q => coefficient n * q ^ n) {q : ℂ | ‖q‖ < R}

private theorem geometricDerivativesMajorant (k : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    NormallyConvergentOn (fun n z ↦ iteratedDeriv k (fun w : ℂ ↦ w ^ n) z)
      (Metric.closedBall 0 r) := by
  refine ⟨fun n ↦ ((n.descFactorial k : ℝ) * r ^ n) / r ^ k, ?_, ?_⟩
  · exact (summable_descFactorial_mul_geometric_of_norm_lt_one k
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr₁)).div_const _
  · intro n z hz
    have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    change ‖iteratedDeriv k (fun w : ℂ ↦ w ^ n) z‖ ≤ (n.descFactorial k : ℝ) * r ^ n / r ^ k
    rw [iteratedDeriv_pow, norm_mul, Complex.norm_natCast, norm_pow]
    by_cases hn : k ≤ n
    · have hpow : r ^ (n - k) * r ^ k = r ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      change (n.descFactorial k : ℝ) * ‖z‖ ^ (n - k) ≤ _ / (r ^ k)
      apply (le_div_iff₀ (pow_pos hr _)).2
      calc
        _ ≤ ((n.descFactorial k : ℝ) * r ^ (n - k)) * r ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity))
            (pow_nonneg hr.le _)
        _ = _ := by rw [mul_assoc, hpow]
    · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hn)]

/-- The geometric series converges normally on each positive-radius closed subdisc of the
open unit disc. -/
theorem normallyConvergentOn_geometric {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    NormallyConvergentOn (fun n z ↦ z ^ n) (Metric.closedBall 0 r) := by
  simpa only [iteratedDeriv_zero] using geometricDerivativesMajorant 0 hr hr₁

private theorem compact_unitDisc_norm_le {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {z : ℂ | ‖z‖ < 1}) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  have h0 : (0 : ℂ) ∈ insert 0 K := Set.mem_insert _ _
  obtain ⟨z, hz, hmax⟩ := (hK.insert 0).exists_isMaxOn ⟨0, h0⟩ continuous_norm.continuousOn
  have hnorm : ‖z‖ < 1 := by
    rcases Set.mem_insert_iff.mp hz with rfl | hzK
    · simp
    · exact hKU hzK
  refine ⟨max ‖z‖ (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt hnorm (by norm_num), fun w hw ↦ ?_⟩
  exact (hmax (Set.mem_insert_of_mem _ hw)).trans (le_max_left _ _)

/-- The geometric series consists of analytic terms, and every iterated derivative converges
normally on compact subsets of the open unit disc. -/
theorem normallyConvergentWithDerivatives_geometric :
    NormallyConvergentWithDerivatives (fun n z ↦ z ^ n) {z : ℂ | ‖z‖ < 1} := by
  refine ⟨fun n z _ ↦ ?_, fun k K hK hKU ↦ ?_⟩
  · fun_prop
  · obtain ⟨r, hr, hr₁, hbound⟩ := compact_unitDisc_norm_le hK hKU
    obtain ⟨majorant, hsum, hmajorant⟩ := geometricDerivativesMajorant k hr hr₁
    refine ⟨majorant, hsum, fun n z hz ↦ hmajorant n z ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hbound z hz

/-- The geometric series gives a nontrivial convergent Laurent germ of radius one. -/
theorem nonempty_convergentLaurentGerm_geometric :
    Nonempty (ConvergentLaurentGerm 1 (fun z : ℂ ↦ (1 - z)⁻¹)) := by
  refine ⟨⟨0, fun _ ↦ 1, ?_, ?_⟩⟩
  · intro z _ hz
    simpa only [one_mul, pow_zero] using hasSum_geometric_of_norm_lt_one hz
  · simpa only [one_mul] using normallyConvergentWithDerivatives_geometric

/-- A single column in the required finite logarithmic Frobenius form.  Indexing logarithmic
coefficients by `Fin d` makes the sharp bound `l ≤ d - 1` part of the type. -/
structure FiniteLogColumn (R : ℝ) (y : ℂ → Fin d → ℂ) where
  /-- Exponential exponent. -/ beta : ℂ
  /-- Laurent coefficient germs. -/ coefficient : Fin d → ℂ → Fin d → ℂ
  coefficient_finitePrincipalPart : ∀ l j,
    HasFinitePrincipalPart (fun q => coefficient l q j)
  /-- Normal convergence for every coefficient germ. -/ coefficientConvergent : ∀ l j,
    ConvergentLaurentGerm R (fun q => coefficient l q j)
  expansion : ∀ z ∈ coverRegion R,
    y z = ∑ l : Fin d, (exp (beta * z) * z ^ (l : ℕ)) • coefficient l (exp z)

/-- Columnwise finite-logarithm decomposition of a complete cover fundamental matrix. -/
structure FiniteLogDecomposition {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (F : CoverFundamental R A) where
  /-- The finite logarithmic expansion of each column. -/ column : ∀ j : Fin d,
    FiniteLogColumn R (fun z i => F.Y z i j)
/-- An invertible eigenvector matrix witnessing that the residue is diagonalizable. -/
def IsDiagonalizableResidue (A₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ P D : Matrix (Fin d) (Fin d) ℂ,
    P.det ≠ 0 ∧ (∀ i j, i ≠ j → D i j = 0) ∧ A₀ * P = P * D
/-- Eliminate the explicit diagonalizability certificate outside its defining module. -/
theorem IsDiagonalizableResidue.exists_eigenvectorMatrix {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (h : IsDiagonalizableResidue A₀) :
    ∃ P D, P.det ≠ 0 ∧ (∀ i j, i ≠ j → D i j = 0) ∧ A₀ * P = P * D := h
/-- The genuine distinct nonzero integer resonance required by the theorem. -/
def HasDistinctIntegerResonance (A₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ α γ : ℂ, ∃ n : ℤ,
    IsMatrixEigenvalue A₀ α ∧ IsMatrixEigenvalue A₀ γ ∧
      α ≠ γ ∧ n ≠ 0 ∧ α - γ = (n : ℂ)
/-- The complete analytic input.  No fundamental matrix, gauge, monodromy or convergence datum is
present here. -/
structure ResonantSystemInput (d : ℕ) where
  /-- Radius of the analytic coefficient disc. -/ R : ℝ
  radius_pos : 0 < R
  rank_ge_two : 2 ≤ d
  /-- The actual analytic coefficient matrix. -/ A : ℂ → Matrix (Fin d) (Fin d) ℂ
  analytic : AnalyticOnNhd ℂ A (Metric.ball 0 R)
  diagonalizable : IsDiagonalizableResidue (A 0)
  resonance : HasDistinctIntegerResonance (A 0)

/-- The forced rank-two model as a genuine resonant-system input on the unit disc. -/
noncomputable def forcedResonantSystemInput : ResonantSystemInput 2 where
  R := 1
  radius_pos := zero_lt_one
  rank_ge_two := le_rfl
  A := forcedSystemMatrix
  analytic := by
    intro q _hq
    change AnalyticAt ℂ (fun z => forcedResidue + z • forcedCoupling) q
    fun_prop
  diagonalizable := by
    refine ⟨1, forcedResidue, by simp, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [forcedResidue] at hij ⊢
    · simp [forcedSystemMatrix]
  resonance := by
    refine ⟨1, 0, 1, ?_, ?_, one_ne_zero, Int.one_ne_zero, by norm_num⟩
    · refine ⟨![0, 1], ?_, ?_⟩
      · simp
      · ext i
        fin_cases i <;> simp [forcedSystemMatrix, forcedResidue, forcedCoupling,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 0], ?_, ?_⟩
      · simp
      · ext i
        fin_cases i <;> simp [forcedSystemMatrix, forcedResidue, forcedCoupling,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The concrete forced system exposes its distinct integral resonance through the input field. -/
theorem forcedSystemMatrix_hasDistinctIntegerResonance :
    HasDistinctIntegerResonance (forcedSystemMatrix 0) :=
  forcedResonantSystemInput.resonance

/-- Pull the punctured-disc coefficient matrix back to the universal logarithm cover. -/
def ResonantSystemInput.coverCoefficient (input : ResonantSystemInput d) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  input.A (exp z)

/-- The pulled-back coefficient matrix is analytic throughout the cover half-plane. -/
theorem ResonantSystemInput.analytic_coverCoefficient (input : ResonantSystemInput d) :
    AnalyticOnNhd ℂ input.coverCoefficient (coverRegion input.R) := by
  intro z hz
  have hq : exp z ∈ Metric.ball (0 : ℂ) input.R := by
    simpa [Metric.mem_ball, dist_zero_left] using norm_exp_lt_radius input.radius_pos hz
  change AnalyticAt ℂ (fun w => input.A (exp w)) z
  exact (input.analytic (exp z) hq).comp analyticAt_id.cexp

/-- Construct a global cover solution with any prescribed matrix value at any cover point. -/
theorem ResonantSystemInput.exists_global_cover_matrix_at (input : ResonantSystemInput d)
    {a : ℂ} (ha : a ∈ coverRegion input.R) (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        iteratedDeriv 1 Y z = input.coverCoefficient z * Y z) ∧
      Y a = V := by
  obtain ⟨r, hr, hrU, Y₀, hY₀an, hY₀ode, hY₀base⟩ :=
    exists_local_matrix_solution (isOpen_coverRegion input.R)
      input.analytic_coverCoefficient ha V
  have hY₀germ : IsMatrixSolutionGerm input.coverCoefficient (coverRegion input.R)
      a Y₀ :=
    (isMatrixSolutionGerm_of_hasDerivAt Metric.isOpen_ball hY₀an hY₀ode
      (Metric.mem_ball_self hr)).mono hrU
  obtain ⟨Y, hYan, hYode, hYY₀⟩ :=
    hY₀germ.exists_global (isOpen_coverRegion input.R)
      (isSimplyConnected_coverRegion input.R) input.analytic_coverCoefficient
  refine ⟨Y, hYan, hYode, ?_⟩
  exact hYY₀.eq_of_nhds.trans hY₀base

/-- Identity-normalized specialization at the canonical base point. -/
theorem ResonantSystemInput.exists_global_cover_matrix (input : ResonantSystemInput d) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        iteratedDeriv 1 Y z = input.coverCoefficient z * Y z) ∧
      Y (coverBase input.R) = 1 :=
  input.exists_global_cover_matrix_at (coverBase_mem input.R) 1

/-- Derivative-form version of the constructed global cover matrix. -/
theorem ResonantSystemInput.exists_global_cover_matrix_hasDerivAt
    (input : ResonantSystemInput d) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        HasDerivAt Y (input.coverCoefficient z * Y z) z) ∧
      Y (coverBase input.R) = 1 := by
  obtain ⟨Y, hYan, hYode, hYbase⟩ := input.exists_global_cover_matrix
  refine ⟨Y, hYan, fun z hz => ?_, hYbase⟩
  rw [← hYode z hz]
  rw [iteratedDeriv_one]
  exact (hYan z hz).differentiableAt.hasDerivAt

/-- Every cover solution has unique constant coordinates in an identity-normalized global matrix
solution. -/
theorem ResonantSystemInput.unique_coordinates
    (input : ResonantSystemInput d) {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ z ∈ coverRegion input.R,
      HasDerivAt Y (input.coverCoefficient z * Y z) z)
    (hYbase : Y (coverBase input.R) = 1)
    (y : ℂ → Fin d → ℂ)
    (hy : ∀ z ∈ coverRegion input.R,
      HasDerivAt y (input.coverCoefficient z *ᵥ y z) z) :
    ∃! c : Fin d → ℂ, ∀ z ∈ coverRegion input.R, y z = Y z *ᵥ c := by
  let c := y (coverBase input.R)
  have hAcont : ∀ i j : Fin d,
      ContinuousOn (fun z => input.coverCoefficient z i j) (coverRegion input.R) := by
    intro i j z hz
    have hc : ContinuousAt input.coverCoefficient z :=
      (input.analytic_coverCoefficient z hz).continuousAt
    exact (continuousAt_pi.1 (continuousAt_pi.1 hc i) j).continuousWithinAt
  have hcomb : ∀ z ∈ coverRegion input.R,
      HasDerivAt (fun w => Y w *ᵥ c)
        (input.coverCoefficient z *ᵥ (Y z *ᵥ c)) z := by
    intro z hz
    simpa only [Matrix.mulVec_mulVec] using
      HasDerivAt.mulVec_const (d := d) (hY z hz) c
  have heq : Set.EqOn y (fun z => Y z *ᵥ c) (coverRegion input.R) :=
    (isOpen_coverRegion input.R).eqOn_of_hasDerivAt_mulVec
      (isSimplyConnected_coverRegion input.R).isPathConnected.isConnected.isPreconnected
      hAcont hy hcomb (coverBase_mem input.R) (by simp [c, hYbase])
  refine ⟨c, heq, ?_⟩
  intro c' hc'
  have hbase := hc' (coverBase input.R) (coverBase_mem input.R)
  simpa [c, hYbase] using hbase.symm

/-- The identity-normalized global cover matrix is nonsingular.  The proof constructs a right
inverse from globally normalized solutions, then takes determinants. -/
theorem ResonantSystemInput.det_ne_zero
    (input : ResonantSystemInput d) {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ z ∈ coverRegion input.R,
      HasDerivAt Y (input.coverCoefficient z * Y z) z)
    (hYbase : Y (coverBase input.R) = 1)
    {z : ℂ} (hz : z ∈ coverRegion input.R) : (Y z).det ≠ 0 := by
  obtain ⟨Z, hZan, hZode, hZz⟩ := input.exists_global_cover_matrix_at hz 1
  have hZ : ∀ w ∈ coverRegion input.R,
      HasDerivAt Z (input.coverCoefficient w * Z w) w := by
    intro w hw
    rw [← hZode w hw]
    rw [iteratedDeriv_one]
    exact (hZan w hw).differentiableAt.hasDerivAt
  have hcoord (j : Fin d) : ∃ c : Fin d → ℂ,
      ∀ w ∈ coverRegion input.R, (fun i => Z w i j) = Y w *ᵥ c := by
    apply (input.unique_coordinates hY hYbase (fun w i => Z w i j) ?_).exists
    intro w hw
    change HasDerivAt (fun w i => Z w i j)
      (fun i => ∑ k, input.coverCoefficient w i k * Z w k j) w
    exact HasDerivAt.matrixColumn (d := d) (hZ w hw) j
  choose c hc using hcoord
  let C : Matrix (Fin d) (Fin d) ℂ := fun i j => c j i
  have hright : Y z * C = 1 := by
    ext i j
    have hij := congrFun (hc j z hz).symm i
    change (Y z *ᵥ c j) i = (1 : Matrix (Fin d) (Fin d) ℂ) i j
    simpa [hZz] using hij
  intro hdet
  have h := congrArg Matrix.det hright
  simp [Matrix.det_mul, hdet] at h

/-- The full invertible fundamental matrix on the universal logarithm cover, constructed without
assuming a fundamental solution, determinant bound or coordinate theorem. -/
theorem ResonantSystemInput.exists_coverFundamental (input : ResonantSystemInput d) :
    Nonempty (CoverFundamental input.R input.A) := by
  obtain ⟨Y, -, hY, hYbase⟩ := input.exists_global_cover_matrix_hasDerivAt
  exact ⟨{
    Y := Y
    isSolution := by simpa only [ResonantSystemInput.coverCoefficient] using hY
    det_ne_zero := fun z hz => input.det_ne_zero hY hYbase hz
    represents := fun y hy => input.unique_coordinates hY hYbase y (by
      simpa only [ResonantSystemInput.coverCoefficient] using hy) }⟩

/-- Construct the exact constant right deck matrix of a cover fundamental. Its spectral comparison
with the residue is a separate goal of the regular-singular analysis. -/
theorem CoverFundamental.exists_deckMatrix {R : ℝ}
    {A : ℂ → Matrix (Fin d) (Fin d) ℂ} (F : CoverFundamental R A) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, ∀ z ∈ coverRegion R,
      F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M := by
  have hshift (j : Fin d) : ∀ z ∈ coverRegion R,
      HasDerivAt (fun w i => F.Y (w + 2 * (Real.pi : ℂ) * I) i j)
        (A (exp z) *ᵥ fun i => F.Y (z + 2 * (Real.pi : ℂ) * I) i j) z := by
    intro z hz
    change HasDerivAt (fun w i => F.Y (w + 2 * (Real.pi : ℂ) * I) i j)
      (fun i => ∑ k, A (exp z) i k * F.Y (z + 2 * (Real.pi : ℂ) * I) k j) z
    have hz' : z + 2 * (Real.pi : ℂ) * I ∈ coverRegion R := by
      simpa [coverRegion] using hz
    have ht : HasDerivAt (fun w : ℂ => w + 2 * (Real.pi : ℂ) * I) 1 z := by
      simpa using (hasDerivAt_id z).add_const (2 * (Real.pi : ℂ) * I)
    have houter : HasDerivAt F.Y
        (A (exp (z + 2 * (Real.pi : ℂ) * I)) * F.Y (z + 2 * (Real.pi : ℂ) * I))
        ((fun w : ℂ => w + 2 * (Real.pi : ℂ) * I) z) := by
      simpa using F.isSolution (z + 2 * (Real.pi : ℂ) * I) hz'
    have hcol := HasDerivAt.matrixColumn (d := d) houter j
    rw [Complex.exp_periodic] at hcol
    simpa only [Function.comp_def, one_smul, Matrix.mul_apply] using
      hcol.scomp_of_eq z ht rfl
  have hcoord (j : Fin d) : ∃ c : Fin d → ℂ, ∀ z ∈ coverRegion R,
      (fun i => F.Y (z + 2 * (Real.pi : ℂ) * I) i j) = F.Y z *ᵥ c :=
    (F.represents _ (hshift j)).exists
  choose c hc using hcoord
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j => c j i
  refine ⟨M, fun z hz => ?_⟩
  ext i j
  exact congrFun (hc j z hz) i

/-- The data required at the generic endpoint, all tied to one cover fundamental and its exact
right deck monodromy. An inhabitant must supply the residue-to-deck multiset equality together
with the gauge and expansion data. -/
structure ResonantSystemOutput (input : ResonantSystemInput d) where
  /-- Constructed cover fundamental. -/ fundamental : CoverFundamental input.R input.A
  /-- Exact deck monodromy. -/ deck : DeckMonodromy fundamental
  spectrum : MonodromySpectrumMatchesResidue (input.A 0) deck.M
  /-- Normalized Levelt factorization. -/ gauge : MeromorphicGaugeData fundamental deck
  /-- Normally convergent finite-log expansion. -/ logarithmicExpansion :
    FiniteLogDecomposition fundamental

end GenericEndpoint
end DistinctResonanceFrobenius
end TauCeti
