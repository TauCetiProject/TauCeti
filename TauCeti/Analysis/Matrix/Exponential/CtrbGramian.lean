/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Exponential.Vanishing
import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The finite-time controllability Gramian

For the real system `x' = A x + B u`, the quadratic form of the controllability Gramian
at `v` integrates the squared Euclidean length of the row `vᵀ exp(sA) B`. On a positive
time interval it vanishes exactly when `vᵀ A^k B = 0` for every `k`. Thus the Gramian is
positive definite exactly when the pair is controllable, with no stability condition on `A`.

## Main results

* `Matrix.ctrbGramian_mulVec_eq_zero_iff` characterizes the kernel at any positive time.
* `Matrix.posDef_ctrbGramian_iff` relates positive definiteness to controllability.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Theorems 3 (p. 89) and 5 (p. 109).
-/

public section

open MeasureTheory NormedSpace Set

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  (A : Matrix n n ℝ) (B : Matrix n m ℝ)

/-- The finite-time controllability Gramian, integrated entrywise from `0` to `t`. -/
noncomputable def ctrbGramian (t : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) i j

/-- Each entry of the controllability Gramian is an oriented interval integral. -/
theorem ctrbGramian_apply (t : ℝ) (i j : n) :
    ctrbGramian A B t i j = ∫ s in (0 : ℝ)..t, (exp (s • A) * B * Bᵀ * exp (s • Aᵀ)) i j :=
  (rfl)

@[simp] theorem ctrbGramian_zero : ctrbGramian A B 0 = 0 := by
  ext i j
  simp [ctrbGramian_apply]

open scoped Matrix.Norms.Operator in
/-- At nonnegative times the Gramian is positive semidefinite. Its quadratic form is the
integral of the squared length of the row `xᵀ exp(sA) B` over the open time interval. -/
theorem ctrbGramian_spec {t : ℝ} (ht : 0 ≤ t) :
    (ctrbGramian A B t).PosSemidef ∧ ∀ x : n → ℝ,
      x ⬝ᵥ (ctrbGramian A B t *ᵥ x) = ∫ s in Ioo (0 : ℝ) t,
        (x ᵥ* (exp (s • A) * B)) ⬝ᵥ (x ᵥ* (exp (s • A) * B)) := by
  let G : ℝ → Matrix n m ℝ := fun s ↦ exp (s • A) * B
  have hG : Continuous G :=
    (differentiable_exp_smul_const ℝ A).continuous.matrix_mul continuous_const
  have hint (i j : n) : IntegrableOn (fun s ↦ (G s * (G s)ᵀ) i j) (Ioo (0 : ℝ) t) :=
    ((hG.matrix_mul hG.matrix_transpose).matrix_elem i j).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hW : ctrbGramian A B t = Matrix.of fun i j ↦
      ∫ s in Ioo (0 : ℝ) t, (G s * (G s)ᵀ) i j := by
    simp only [ctrbGramian, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      G, ← transpose_smul, exp_transpose, transpose_mul, Matrix.mul_assoc]
  rw [hW]
  constructor
  · refine TauCeti.posSemidef_integral (ae_of_all _ fun s ↦ ?_) hint
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (G s)
  · intro x
    rw [TauCeti.dotProduct_mulVec_integral hint]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

open scoped Matrix.Norms.Operator in
/-- At positive times the kernel of the Gramian consists of the vectors orthogonal to every
column of every `A ^ k * B`. -/
theorem ctrbGramian_mulVec_eq_zero_iff {t : ℝ} (ht : 0 < t) (x : n → ℝ) :
    ctrbGramian A B t *ᵥ x = 0 ↔ ∀ k : ℕ, x ᵥ* (A ^ k * B) = 0 := by
  obtain ⟨hW, hq⟩ := ctrbGramian_spec A B ht.le
  -- The linear map N ↦ xᵀ N B tests both the exponential and all Taylor coefficients.
  let ℓ : Matrix n n ℝ →L[ℝ] (m → ℝ) :=
    LinearMap.toContinuousLinearMap ((vecMulBilin ℝ ℝ x).comp (mulRightLinearMap n ℝ B))
  let f : ℝ → m → ℝ := fun s ↦ ℓ (exp (s • A))
  have hf : Continuous f := ℓ.continuous.comp (differentiable_exp_smul_const ℝ A).continuous
  have hi : IntegrableOn (fun s ↦ f s ⬝ᵥ f s) (Ioo (0 : ℝ) t) :=
    (hf.dotProduct hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn (s : ℝ) : 0 ≤ f s ⬝ᵥ f s := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (f s)
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo ht.ne]
    exact ⟨le_rfl, ht.le⟩
  rw [← hW.dotProduct_mulVec_zero_iff, star_trivial, hq]
  refine Iff.trans ?_ (ℓ.forall_map_exp_smul_eq_zero_iff (a := A) isOpen_Ioo h0)
  refine (integral_eq_zero_iff_of_nonneg hn hi).trans ?_
  constructor
  · intro h s hs
    exact dotProduct_self_eq_zero.mp
      (Measure.eqOn_open_of_ae_eq h isOpen_Ioo (hf.dotProduct hf).continuousOn
        continuousOn_const hs)
  · intro h
    exact (ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun s hs ↦ dotProduct_self_eq_zero.mpr (h s hs))

/-- The controllability Gramian is positive definite at any positive time if and only if
`(A, B)` is controllable. -/
theorem posDef_ctrbGramian_iff {t : ℝ} (ht : 0 < t) :
    (ctrbGramian A B t).PosDef ↔ IsControllable A B := by
  rw [(ctrbGramian_spec A B ht.le).1.posDef_iff_mulVec_injective, ← coe_mulVecLin,
    ← LinearMap.ker_eq_bot, ker_mulVecLin_eq_bot_iff,
    isControllable_iff_forall_vecMul_pow_mul_eq_zero]
  simp_rw [ctrbGramian_mulVec_eq_zero_iff A B ht]

end Matrix
