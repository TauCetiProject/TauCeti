/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.QuadraticForm

/-!
# Algebraic stability of Runge–Kutta methods

The **algebraic stability matrix** of a Butcher tableau `(A, b, c)` is

  `M = B A + Aᵀ B - b bᵀ`, with `B = diag b`,

whose entries are `b i * A i j + b j * A j i - b i * b j`. The tableau is **algebraically
stable** when its weights are nonnegative and `M` is positive semidefinite.

A field `f : ℝ → F → F` on a real inner product space is dissipative when
`⟪f r u - f r v, u - v⟫_ℝ ≤ 0` for all `r`, `u` and `v`: the differential equation `y' = f(t, y)`
does not increase the distance between two solutions. An algebraically stable Runge–Kutta method
inherits this property for every step `h ≥ 0`: two steps from `y` and `y'` at the same time and
with the same step differ by at most `‖y - y'‖`
(`TauCeti.ButcherTableau.norm_sub_le_of_isAlgebraicallyStable`). The existence of the stage
vectors is a hypothesis; for a dissipative field it can fail.

The proof rests on an identity valid for every tableau, every step and all vectors
(`TauCeti.ButcherTableau.norm_add_smul_sum_sq_eq`): with `Δk i` the differences of the stage
vectors and `ΔY i = Δy + h • ∑ j, A i j • Δk j` the differences of the stage values,

  `‖Δy + h • ∑ i, b i • Δk i‖² = ‖Δy‖² + 2 h ∑ i, b i ⟪Δk i, ΔY i⟫ - h² ∑ i j, M i j ⟪Δk i, Δk j⟫`.

Dissipativity makes the middle sum nonpositive, and the last sum is nonnegative because a positive
semidefinite real matrix stays nonnegative on Gram matrices (`Matrix.sum_mul_real_inner_nonneg`).

## Main declarations

* `TauCeti.ButcherTableau.algStabMatrix`: the algebraic stability matrix `B A + Aᵀ B - b bᵀ`.
* `TauCeti.ButcherTableau.IsAlgebraicallyStable`: nonnegative weights and a positive semidefinite
  algebraic stability matrix.

## Main results

* `TauCeti.ButcherTableau.isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg`: algebraic stability
  in terms of the quadratic form of the algebraic stability matrix.
* `TauCeti.ButcherTableau.norm_add_smul_sum_sq_eq`: the energy identity of a Runge–Kutta step.
* `TauCeti.ButcherTableau.norm_sub_le_of_isAlgebraicallyStable`: an algebraically stable method is
  contractive on dissipative fields.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*, SIAM J.
  Numer. Anal. **16** (1979), 46–57: algebraic stability and its sufficiency for contractivity.
* K. Dekker, *On the iteration error in algebraically stable Runge–Kutta methods*, Report NW
  138/82, Mathematisch Centrum, Amsterdam, 1982, <https://ir.cwi.nl/pub/6716>: Section 2 for the
  definitions, and the computation in the proof of Lemma 4.1 for the identity.
* B. Braams, lean-NASC, <https://github.com/bjbraams/lean-NASC>, `NASC/StiffAndGeometric.lean`:
  an independent formalization of the contractivity statement, with the stage values rather than
  the stage vectors as unknowns of the stage equations.
-/

public section

open Finset
open scoped InnerProductSpace Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **algebraic stability matrix** `M = B A + Aᵀ B - b bᵀ` of a Butcher tableau, where
`B = diag b`. Its entries are `b i * A i j + b j * A j i - b i * b j`
(`TauCeti.ButcherTableau.algStabMatrix_apply`). -/
noncomputable def algStabMatrix : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.diagonal T.b * T.A + T.Aᵀ * Matrix.diagonal T.b - Matrix.vecMulVec T.b T.b

/-- The algebraic stability matrix `B A + Aᵀ B - b bᵀ`, where `B = diag b`, as a matrix
identity. -/
theorem algStabMatrix_def :
    T.algStabMatrix =
      Matrix.diagonal T.b * T.A + T.Aᵀ * Matrix.diagonal T.b - Matrix.vecMulVec T.b T.b :=
  (rfl)

/-- The entries `b i * A i j + b j * A j i - b i * b j` of the algebraic stability matrix. -/
@[simp]
theorem algStabMatrix_apply (i j : Fin s) :
    T.algStabMatrix i j = T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j := by
  simp [algStabMatrix, Matrix.vecMulVec_apply, mul_comm]

/-- The algebraic stability matrix is symmetric. -/
@[simp]
theorem algStabMatrix_transpose : T.algStabMatrixᵀ = T.algStabMatrix := by
  ext i j
  simp only [Matrix.transpose_apply, algStabMatrix_apply]
  ring

/-- The algebraic stability matrix is symmetric, hence Hermitian as a real matrix. -/
theorem isHermitian_algStabMatrix : T.algStabMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, algStabMatrix_transpose]

/-- A Butcher tableau is **algebraically stable** when its weights are nonnegative and its
algebraic stability matrix `B A + Aᵀ B - b bᵀ` is positive semidefinite. -/
def IsAlgebraicallyStable : Prop := (∀ i, 0 ≤ T.b i) ∧ T.algStabMatrix.PosSemidef

variable {T}

theorem isAlgebraicallyStable_iff :
    T.IsAlgebraicallyStable ↔ (∀ i, 0 ≤ T.b i) ∧ T.algStabMatrix.PosSemidef := Iff.rfl

/-- Algebraic stability in terms of the quadratic form of the algebraic stability matrix: the
weights are nonnegative and `0 ≤ ξ ⬝ᵥ (M *ᵥ ξ)` for every real vector `ξ`. -/
theorem isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg :
    T.IsAlgebraicallyStable ↔
      (∀ i, 0 ≤ T.b i) ∧ ∀ ξ : Fin s → ℝ, 0 ≤ ξ ⬝ᵥ (T.algStabMatrix *ᵥ ξ) := by
  simp only [isAlgebraicallyStable_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    T.isHermitian_algStabMatrix, true_and, star_trivial]

/-- The weights of an algebraically stable tableau are nonnegative. -/
theorem IsAlgebraicallyStable.b_nonneg (hT : T.IsAlgebraicallyStable) (i : Fin s) : 0 ≤ T.b i :=
  hT.1 i

/-- The algebraic stability matrix of an algebraically stable tableau is positive semidefinite. -/
theorem IsAlgebraicallyStable.posSemidef (hT : T.IsAlgebraicallyStable) :
    T.algStabMatrix.PosSemidef :=
  hT.2

section InnerProduct

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (T) in
/-- **The energy identity of a Runge–Kutta step.** For every tableau, every step `h` and all
vectors `Δy`, `Δk i`, with `ΔY i = Δy + h • ∑ j, A i j • Δk j` and `M` the algebraic stability
matrix,
`‖Δy + h • ∑ i, b i • Δk i‖² = ‖Δy‖² + 2 h ∑ i, b i ⟪Δk i, ΔY i⟫ - h² ∑ i j, M i j ⟪Δk i, Δk j⟫`.
Applied to the differences of two steps, of their stage vectors and of their stage values, it
compares the distance after a step with the distance before it. -/
theorem norm_add_smul_sum_sq_eq (h : ℝ) (Δy : F) (Δk : Fin s → F) :
    ‖Δy + h • ∑ i, T.b i • Δk i‖ ^ 2 =
      ‖Δy‖ ^ 2 + 2 * h * ∑ i, T.b i * ⟪Δk i, Δy + h • ∑ j, T.A i j • Δk j⟫_ℝ -
        h ^ 2 * ∑ i, ∑ j, T.algStabMatrix i j * ⟪Δk i, Δk j⟫_ℝ := by
  -- Expand every inner product into the inner products `⟪Δk i, Δy⟫` and `⟪Δk i, Δk j⟫`.
  have hW : ‖∑ i, T.b i • Δk i‖ ^ 2 = ∑ i, ∑ j, T.b i * T.b j * ⟪Δk i, Δk j⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, mul_assoc]
  have hY : ∑ i, T.b i * ⟪Δk i, Δy + h • ∑ j, T.A i j • Δk j⟫_ℝ =
      ⟪Δy, ∑ i, T.b i • Δk i⟫_ℝ + h * ∑ i, ∑ j, T.b i * T.A i j * ⟪Δk i, Δk j⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right, inner_sum, mul_add, sum_add_distrib,
      mul_sum, real_inner_comm Δy]
    congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hM : ∑ i, ∑ j, T.algStabMatrix i j * ⟪Δk i, Δk j⟫_ℝ =
      2 * ∑ i, ∑ j, T.b i * T.A i j * ⟪Δk i, Δk j⟫_ℝ -
        ∑ i, ∑ j, T.b i * T.b j * ⟪Δk i, Δk j⟫_ℝ := by
    -- The term `b j * A j i * ⟪Δk i, Δk j⟫` is the term `b i * A i j * ⟪Δk i, Δk j⟫` with `i`
    -- and `j` exchanged, by symmetry of the inner product.
    have hswap : ∑ i, ∑ j, T.b j * T.A j i * ⟪Δk i, Δk j⟫_ℝ =
        ∑ i, ∑ j, T.b i * T.A i j * ⟪Δk i, Δk j⟫_ℝ := by
      simpa only [Matrix.transpose_apply, Matrix.of_apply] using
        Matrix.sum_sum_transpose_mul_real_inner (.of fun i j ↦ T.b i * T.A i j) Δk
    simp only [algStabMatrix_apply, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] at hswap ⊢
    linear_combination hswap
  simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    hW, hY, hM]
  ring

/-- **Algebraic stability implies contractivity** (Burrage and Butcher). Let the tableau be
algebraically stable and the field `f` dissipative, `⟪f r u - f r v, u - v⟫_ℝ ≤ 0`. If `k` and
`k'` are stage vectors from `y` and `y'` at the same time `t` and the same step `h ≥ 0`, then the
two steps differ by at most `‖y - y'‖`. -/
theorem norm_sub_le_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable) {f : ℝ → F → F}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) {t h : ℝ} {y y' : F} {k k' : Fin s → F}
    (hh : 0 ≤ h) (hk : T.IsStage f t y h k) (hk' : T.IsStage f t y' h k') :
    ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ := by
  have hstep : (y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i) =
      (y - y') + h • ∑ i, T.b i • (k i - k' i) := by
    simp only [smul_sub, sum_sub_distrib]
    abel
  -- Each stage contributes a nonpositive term, by dissipativity at its stage time.
  have hstage : ∀ i, ⟪k i - k' i, (y - y') + h • ∑ j, T.A i j • (k j - k' j)⟫_ℝ ≤ 0 := by
    intro i
    have hdiff : (y - y') + h • ∑ j, T.A i j • (k j - k' j) =
        (y + h • ∑ j, T.A i j • k j) - (y' + h • ∑ j, T.A i j • k' j) := by
      simp only [smul_sub, sum_sub_distrib]
      abel
    rw [hdiff, isStage_iff.mp hk i, isStage_iff.mp hk' i]
    exact hf _ _ _
  have hdiss : h * ∑ i, T.b i * ⟪k i - k' i, (y - y') + h • ∑ j, T.A i j • (k j - k' j)⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh
      (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hT.b_nonneg i) (hstage i))
  have hgram : 0 ≤ ∑ i, ∑ j, T.algStabMatrix i j * ⟪k i - k' i, k j - k' j⟫_ℝ :=
    Matrix.sum_mul_real_inner_nonneg
      (fun ξ ↦ by simpa using hT.posSemidef.dotProduct_mulVec_nonneg ξ) _
  rw [hstep]
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp ?_
  rw [T.norm_add_smul_sum_sq_eq]
  nlinarith [sq_nonneg h]

end InnerProduct

end ButcherTableau

end TauCeti
