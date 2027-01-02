/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.RungeKutta.SimplifyingAssumptions
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Module
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Nonlinear stability of Runge–Kutta steps

`ButcherTableau.isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg` restates algebraic
stability through the quadratic form of the symmetric matrix `ButcherTableau.algStabMatrix`.
`ButcherTableau.bilin_add_smul_sum_eq` expresses the value of a bilinear map on two updates in
terms of the weights and `ButcherTableau.algStabMatrix`. Its inner-product case
`ButcherTableau.norm_add_weighted_sum_sq` gives the change in squared norm; for an algebraically
stable tableau, `ButcherTableau.norm_add_weighted_sum_le_of_isAlgebraicallyStable` turns it into a
norm bound.
For two `ButcherTableau.IsStage` solutions
of the same nonnegative step, `ButcherTableau.norm_sub_le_of_isAlgebraicallyStable` gives
contractivity when the field is dissipative at the stage times.
`ButcherTableau.isStage_unique` uses a weighted quadratic-form bound on the inverse tableau
and a one-sided Lipschitz bound to prove uniqueness of the stages.

Under the simplifying assumption `C(m)`, the moments `∑ i j, c_i^k M_ij c_j^l` with `k, l < m`
of the matrix `M = ButcherTableau.algStabMatrix` are given by the quadrature moments
(`ButcherTableau.SimplifyingC.sum_algStabMatrix_mul_pow_mul_pow`), and a tableau satisfying
`B(2s)` and `C(s)` has `M = 0`
(`ButcherTableau.algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC`).

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57, Theorems 2.2 and 3.3.
* K. Dekker, [*On the iteration error in algebraically stable Runge–Kutta methods*](
  https://ir.cwi.nl/pub/6716), Report NW 138/82, Mathematisch Centrum, Amsterdam, 1982,
  Section 2, Lemmas 4.1 and 4.2, and the remark following Lemma 4.2.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The algebraic-stability matrix `BA + AᵀB − bbᵀ`, where `B` is diagonal with entries `b`
(Burrage and Butcher, 1979; see Dekker, 1982, equation (2.3)). -/
def algStabMatrix : Matrix (Fin s) (Fin s) ℝ :=
  fun i j ↦ T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j

/-- The `(i, j)` entry of the algebraic-stability matrix. -/
@[simp] theorem algStabMatrix_apply (i j : Fin s) :
    T.algStabMatrix i j = T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j := (rfl)

section

open Finset

variable {T}

/-- Under `C(m)`, the moments of the algebraic-stability matrix with both exponents below
`m` are determined by the quadrature moments. -/
theorem SimplifyingC.sum_algStabMatrix_mul_pow_mul_pow {m k l : ℕ} (hC : T.SimplifyingC m)
    (hk : k < m) (hl : l < m) :
    ∑ i, (∑ j, T.algStabMatrix i j * T.c j ^ l) * T.c i ^ k =
      (∑ i, T.b i * T.c i ^ (k + l + 1)) / (l + 1) +
      (∑ i, T.b i * T.c i ^ (k + l + 1)) / (k + 1) -
      (∑ i, T.b i * T.c i ^ k) * ∑ j, T.b j * T.c j ^ l := by
  let F (a b : ℕ) (i j : Fin s) := T.b i * T.c i ^ a * (T.A i j * T.c j ^ b)
  have hsum (a b : ℕ) (hb : b < m) :
      ∑ i, ∑ j, F a b i j = (∑ i, T.b i * T.c i ^ (a + b + 1)) / (b + 1) := by
    simp_rw [F, ← mul_sum, simplifyingC_iff.mp hC b hb, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hentry (i j : Fin s) :
      T.algStabMatrix i j * T.c j ^ l * T.c i ^ k =
        F k l i j + F l k j i - T.b i * T.c i ^ k * (T.b j * T.c j ^ l) := by
    rw [algStabMatrix_apply]
    unfold F
    ring
  simp only [sum_mul, hentry, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ F l k j i), hsum k l hl, hsum l k hk, Nat.add_comm l k]
  simp_rw [mul_sum]

/-- **`B(2s)` and `C(s)` give `M = 0`.** A tableau satisfying the simplifying assumptions `B(2s)`
and `C(s)` has the algebraic-stability matrix `M = BA + AᵀB - bbᵀ = 0`. -/
theorem algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.algStabMatrix = 0 := by
  have hc := (hB.mono (Nat.sub_le _ 1)).injective_c
  apply T.algStabMatrix.eq_zero_of_forall_sum_mul_pow_mul_pow_eq_zero hc hc
  intro k l
  have hb := simplifyingB_iff.mp hB
  rw [hC.sum_algStabMatrix_mul_pow_mul_pow k.isLt l.isLt,
    hb _ (by omega), hb _ (by omega), hb _ (by omega)]
  push_cast
  field_simp
  ring

end

/-- A tableau is algebraically stable when its weights are nonnegative and
`algStabMatrix` is positive semidefinite (Burrage and Butcher, 1979; see Dekker, 1982,
Section 2). -/
structure IsAlgebraicallyStable : Prop where
  /-- All weights `b i` are nonnegative. -/
  weights_nonneg : ∀ i, 0 ≤ T.b i
  /-- The algebraic-stability matrix `algStabMatrix` is positive semidefinite. -/
  posSemidef : T.algStabMatrix.PosSemidef

variable {T} in
/-- `B(2s)` and `C(s)` give algebraic stability. -/
theorem isAlgebraicallyStable_of_simplifyingB_of_simplifyingC
    (hB : T.SimplifyingB (2 * s)) (hC : T.SimplifyingC s) : T.IsAlgebraicallyStable :=
  ⟨fun i ↦ ((hB.mono (Nat.sub_le _ 1)).b_pos i).le,
    algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC hB hC ▸ .zero⟩

/-- The algebraic-stability matrix `BA + AᵀB − bbᵀ`, where `B = diag b`, as a matrix
identity. -/
theorem algStabMatrix_eq :
    T.algStabMatrix =
      Matrix.diagonal T.b * T.A + T.Aᵀ * Matrix.diagonal T.b - Matrix.vecMulVec T.b T.b := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- The algebraic-stability matrix is symmetric. -/
@[simp]
theorem algStabMatrix_transpose : T.algStabMatrixᵀ = T.algStabMatrix := by
  ext i j
  simp only [Matrix.transpose_apply, algStabMatrix_apply]
  ring

/-- The algebraic-stability matrix is symmetric, hence Hermitian as a real matrix. -/
theorem isHermitian_algStabMatrix : T.algStabMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, algStabMatrix_transpose]

variable {T} in
/-- Algebraic stability as a conjunction of its two conditions. -/
theorem isAlgebraicallyStable_iff :
    T.IsAlgebraicallyStable ↔ (∀ i, 0 ≤ T.b i) ∧ T.algStabMatrix.PosSemidef :=
  ⟨fun hT ↦ ⟨hT.weights_nonneg, hT.posSemidef⟩, fun hT ↦ ⟨hT.1, hT.2⟩⟩

variable {T} in
/-- Algebraic stability in terms of the quadratic form of the algebraic-stability matrix: the
weights are nonnegative and `0 ≤ ξ ⬝ᵥ (M *ᵥ ξ)` for every real vector `ξ`. -/
theorem isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg :
    T.IsAlgebraicallyStable ↔
      (∀ i, 0 ≤ T.b i) ∧ ∀ ξ : Fin s → ℝ, 0 ≤ ξ ⬝ᵥ (T.algStabMatrix *ᵥ ξ) := by
  simp only [isAlgebraicallyStable_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    T.isHermitian_algStabMatrix, true_and, star_trivial]

section Bilinear

variable {M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P]

/-- The value of a bilinear map `B` on two Runge–Kutta updates `d + h • ∑ i, b i • v i` and
`d' + h • ∑ i, b i • v' i`: it is `B d d'`, plus `h` times the `b`-weighted sum of
`B (v i) (Y' i) + B (Y i) (v' i)` over the stage values `Y i = d + h • ∑ j, A i j • v j` and
`Y' i = d' + h • ∑ j, A i j • v' j`, minus `h ^ 2` times the sum of `B (v i) (v' j)` weighted by
the algebraic-stability matrix. -/
theorem bilin_add_smul_sum_eq (B : M →ₗ[ℝ] N →ₗ[ℝ] P) (h : ℝ) (d : M) (v : Fin s → M)
    (d' : N) (v' : Fin s → N) :
    B (d + h • ∑ i, T.b i • v i) (d' + h • ∑ i, T.b i • v' i) =
      B d d' + h • ∑ i, T.b i • (B (v i) (d' + h • ∑ j, T.A i j • v' j) +
        B (d + h • ∑ j, T.A i j • v j) (v' i)) -
      h ^ 2 • ∑ i, ∑ j, T.algStabMatrix i j • B (v i) (v' j) := by
  -- Expand every term into the four double sums of `B (v i) (v' j)` with coefficients
  -- `b i * b j`, `b i * A i j`, `b j * A j i` and `algStabMatrix i j`.
  have hbb : B (∑ i, T.b i • v i) (∑ i, T.b i • v' i) =
      ∑ i, ∑ j, (T.b i * T.b j) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hbA : ∑ i, T.b i • B (v i) (∑ j, T.A i j • v' j) =
      ∑ i, ∑ j, (T.b i * T.A i j) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hAb : ∑ i, T.b i • B (∑ j, T.A i j • v j) (v' i) =
      ∑ i, ∑ j, (T.b j * T.A j i) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_comm
  have hM : ∑ i, ∑ j, T.algStabMatrix i j • B (v i) (v' j) =
      ∑ i, ∑ j, (T.b i * T.A i j) • B (v i) (v' j) +
        ∑ i, ∑ j, (T.b j * T.A j i) • B (v i) (v' j) -
        ∑ i, ∑ j, (T.b i * T.b j) • B (v i) (v' j) := by
    simp only [algStabMatrix_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hd : ∑ i, T.b i • B d (v' i) = B d (∑ i, T.b i • v' i) := by
    simp only [map_sum, map_smul]
  have hd' : ∑ i, T.b i • B (v i) d' = B (∑ i, T.b i • v i) d' := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
    Finset.sum_add_distrib]
  simp_rw [smul_comm (T.b _) h]
  rw [← Finset.smul_sum, ← Finset.smul_sum, hbb, hbA, hAb, hd, hd', hM]
  module

end Bilinear

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared-norm identity for a Runge–Kutta update with initial difference `d`
and slope differences `v`: the inner-product case of `bilin_add_smul_sum_eq`. Compare the energy
calculation in the proof of Dekker (1982), Lemma 4.1. -/
theorem norm_add_weighted_sum_sq (d : E) (h : ℝ) (v : Fin s → E) :
    ‖d + h • ∑ i, T.b i • v i‖ ^ 2 = ‖d‖ ^ 2 +
      2 * h * (∑ i, T.b i * ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ) -
      h ^ 2 * ∑ i, ∑ j, T.algStabMatrix i j * ⟪v i, v j⟫_ℝ := by
  have hB := T.bilin_add_smul_sum_eq (innerₗ E) h d v d v
  have hsymm (i : Fin s) : ⟪d + h • ∑ j, T.A i j • v j, v i⟫_ℝ =
      ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ := real_inner_comm _ _
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, hsymm, ← two_mul,
    mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at hB
  rw [hB]
  ring

/-- For an algebraically stable tableau and `h ≥ 0`, the vector `d + h • ∑ i, b i • v i` has norm
at most `‖d‖` as soon as every `v i` has nonpositive inner product with the corresponding stage
value `d + h • ∑ j, A i j • v j`. This is the energy estimate behind contractivity; compare the
proof of Dekker (1982), Lemma 4.1. -/
theorem norm_add_weighted_sum_le_of_isAlgebraicallyStable {T : ButcherTableau s}
    (hT : T.IsAlgebraicallyStable) {d : E} {h : ℝ} {v : Fin s → E} (hh : 0 ≤ h)
    (hv : ∀ i, ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ ≤ 0) :
    ‖d + h • ∑ i, T.b i • v i‖ ≤ ‖d‖ := by
  have hwork : (∑ i, T.b i * ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hT.weights_nonneg i) (hv i)
  have hpsd : (T.algStabMatrix.hadamard (Matrix.gram ℝ v)).PosSemidef :=
    hT.posSemidef.hadamard (Matrix.posSemidef_gram ℝ v)
  have hgram : 0 ≤ ∑ i, ∑ j, T.algStabMatrix i j * ⟪v i, v j⟫_ℝ := by
    simpa only [Matrix.hadamard_apply, Matrix.gram_apply] using hpsd.sum_entries_nonneg
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), T.norm_add_weighted_sum_sq]
  have hwork' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hh) hwork
  have hgram' := mul_nonneg (sq_nonneg h) hgram
  exact (sub_le_self _ hgram').trans (add_le_of_nonpos_right hwork')

/-- Algebraic stability makes a Runge–Kutta step contractive for nonnegative step size `h`
when `f` is dissipative on the stage pairs of two `IsStage` solutions. This is the contractivity
direction of Burrage and Butcher (1979), Theorem 2.2; see Dekker (1982), Theorem 2.1. -/
theorem norm_sub_le_of_isAlgebraicallyStable {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    {f : ℝ → E → E} {t h : ℝ} {y y' : E} {k k' : Fin s → E}
    (hf : ∀ i, ⟪f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j) -
      f (t + T.c i * h) (y' + h • ∑ j, T.A i j • k' j),
      (y + h • ∑ j, T.A i j • k j) - (y' + h • ∑ j, T.A i j • k' j)⟫_ℝ ≤ 0)
    (hh : 0 ≤ h) (hk : T.IsStage f t y h k) (hk' : T.IsStage f t y' h k') :
    ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ := by
  let v : Fin s → E := fun i ↦ k i - k' i
  have hsub (w : Fin s → ℝ) : (y + h • ∑ i, w i • k i) - (y' + h • ∑ i, w i • k' i) =
      (y - y') + h • ∑ i, w i • v i := by
    rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [v, smul_sub]
  rw [hsub T.b]
  refine norm_add_weighted_sum_le_of_isAlgebraicallyStable hT hh fun i ↦ ?_
  rw [← hsub (T.A i)]
  have hi := hf i
  rw [← isStage_iff.mp hk i, ← isStage_iff.mp hk' i] at hi
  simpa only [v] using hi

/-- Two `IsStage` solutions from the same initial value agree for a nonnegative step
when the weighted quadratic form of the inverse tableau is bounded below by `α`
and the one-sided Lipschitz bound `μ` on their stage pairs satisfies `h * μ < α`.
Compare Dekker (1982), Lemma 4.2 and the following remark, for `μ = 0`. -/
theorem isStage_unique {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hA : IsUnit T.A.det) {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ}
    (hbound : ∀ ξ : Fin s → ℝ,
      α * (∑ i, d i * ξ i ^ 2) ≤ ∑ i, ∑ j, (d i * (T.A⁻¹) i j) * ξ i * ξ j)
    {f : ℝ → F → F} {t h μ : ℝ} {y : F} {k k' : Fin s → F}
    (hf : ∀ i,
      ⟪f (t + T.c i * h) (y + h • ∑ j, T.A i j • k j) -
        f (t + T.c i * h) (y + h • ∑ j, T.A i j • k' j),
        (y + h • ∑ j, T.A i j • k j) - (y + h • ∑ j, T.A i j • k' j)⟫_ℝ ≤
        μ * ‖(y + h • ∑ j, T.A i j • k j) - (y + h • ∑ j, T.A i j • k' j)‖ ^ 2)
    (hh : 0 ≤ h) (hgap : h * μ < α)
    (hk : T.IsStage f t y h k) (hk' : T.IsStage f t y h k') : k = k' := by
  let x (i : Fin s) := y + h • ∑ j, T.A i j • k j
  let x' (i : Fin s) := y + h • ∑ j, T.A i j • k' j
  let u (i : Fin s) := x i - x' i
  let v (i : Fin s) := k i - k' i
  have hu (i : Fin s) : u i = h • ∑ j, T.A i j • v j := by
    simp only [u, x, x', v, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
  have hinv (i : Fin s) : (∑ j, (T.A⁻¹) i j • u j) = h • v i := by
    simp_rw [hu, smul_comm _ h, ← Finset.smul_sum, ← Matrix.sum_mul_apply_smul,
      Matrix.nonsing_inv_mul _ hA]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hlip (i : Fin s) : ⟪v i, u i⟫_ℝ ≤ μ * ‖u i‖ ^ 2 := by
    have hki : k i = f (t + T.c i * h) (x i) := isStage_iff.mp hk i
    have hki' : k' i = f (t + T.c i * h) (x' i) := isStage_iff.mp hk' i
    simpa only [v, hki, hki'] using hf i
  let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j ↦ d i * (T.A⁻¹) i j
  have hquad (ξ : Fin s → ℝ) :
      (∑ i, (α * d i) * ξ i ^ 2) ≤ ∑ i, ∑ j, M i j * ξ i * ξ j := by
    simpa only [M, Matrix.of_apply, Finset.mul_sum, mul_assoc] using hbound ξ
  have hlower : α * (∑ i, d i * ‖u i‖ ^ 2) ≤ ∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ := by
    simpa only [Finset.mul_sum, mul_assoc] using
      M.weighted_norm_sq_le_sum_inner_of_quadratic_le hquad u
  have hupper : (∑ i, ∑ j, M i j * ⟪u i, u j⟫_ℝ) ≤ (h * μ) * ∑ i, d i * ‖u i‖ ^ 2 := by
    simp only [M, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (∑ j, (T.A⁻¹) i j * ⟪u i, u j⟫_ℝ) = h * ⟪v i, u i⟫_ℝ := by
      have hinner := congrArg (fun z : F ↦ ⟪u i, z⟫_ℝ) (hinv i)
      simpa only [inner_sum, real_inner_smul_right, real_inner_comm (u i) (v i)] using hinner
    rw [← Finset.mul_sum, hrow]
    simpa only [mul_left_comm (d i) h, mul_left_comm (d i) μ] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlip i) hh) (hd i).le
  have hterm (i : Fin s) : 0 ≤ d i * ‖u i‖ ^ 2 := mul_nonneg (hd i).le (sq_nonneg _)
  have hzero : (∑ i, d i * ‖u i‖ ^ 2) = 0 := by
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) (Finset.sum_nonneg fun i _ ↦ hterm i)
    exact (not_lt_of_ge (hlower.trans hupper)) (mul_lt_mul_of_pos_right hgap hp)
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp hzero i (Finset.mem_univ i)
  have hui : u i = 0 := by
    have hs : ‖u i‖ ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hd i).ne'
    exact norm_eq_zero.mp (by simpa only [pow_eq_zero_iff (by decide : 2 ≠ 0)] using hs)
  have hx : x i = x' i := sub_eq_zero.mp hui
  exact (isStage_iff.mp hk i).trans ((congrArg (f (t + T.c i * h)) hx).trans
    (isStage_iff.mp hk' i).symm)

end TauCeti.ButcherTableau
