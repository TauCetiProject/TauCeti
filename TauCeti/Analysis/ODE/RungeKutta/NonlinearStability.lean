/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Nonlinear stability of Runge–Kutta steps

`ButcherTableau.norm_add_weighted_sum_sq` expresses the change in squared norm in terms of
the weights and `ButcherTableau.algStabMatrix`; for an algebraically stable tableau,
`ButcherTableau.norm_add_weighted_sum_le_of_isAlgebraicallyStable` turns it into a norm bound.
For two `ButcherTableau.IsStage` solutions
of the same nonnegative step, `ButcherTableau.norm_sub_le_of_isAlgebraicallyStable` gives
contractivity when the field is dissipative at the stage times.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57, Theorems 2.2 and 3.3.
* K. Dekker, [*On the iteration error in algebraically stable Runge–Kutta methods*](
  https://ir.cwi.nl/pub/6716), Report NW 138/82, Mathematisch Centrum, Amsterdam, 1982,
  Section 2 and Lemma 4.1.
-/

public section

open scoped BigOperators InnerProductSpace

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The algebraic-stability matrix `BA + AᵀB − bbᵀ`, where `B` is diagonal with entries `b`
(Burrage and Butcher, 1979; see Dekker, 1982, equation (2.3)). -/
def algStabMatrix : Matrix (Fin s) (Fin s) ℝ :=
  fun i j ↦ T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j

/-- The `(i, j)` entry of the algebraic-stability matrix. -/
@[simp] theorem algStabMatrix_apply (i j : Fin s) :
    T.algStabMatrix i j = T.b i * T.A i j + T.b j * T.A j i - T.b i * T.b j := (rfl)

/-- A tableau is algebraically stable when its weights are nonnegative and
`algStabMatrix` is positive semidefinite (Burrage and Butcher, 1979; see Dekker, 1982,
Section 2). -/
structure IsAlgebraicallyStable : Prop where
  /-- All weights `b i` are nonnegative. -/
  weights_nonneg : ∀ i, 0 ≤ T.b i
  /-- The algebraic-stability matrix `algStabMatrix` is positive semidefinite. -/
  posSemidef : T.algStabMatrix.PosSemidef

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared-norm identity for a Runge–Kutta update with initial difference `d`
and slope differences `v`. Compare the energy calculation in the proof of Dekker (1982),
Lemma 4.1. -/
theorem norm_add_weighted_sum_sq (d : E) (h : ℝ) (v : Fin s → E) :
    ‖d + h • ∑ i, T.b i • v i‖ ^ 2 = ‖d‖ ^ 2 +
      2 * h * (∑ i, T.b i * ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ) -
      h ^ 2 * ∑ i, ∑ j, T.algStabMatrix i j * ⟪v i, v j⟫_ℝ := by
  have hlin : ⟪d, h • ∑ i, T.b i • v i⟫_ℝ = h * ∑ i, T.b i * ⟪v i, d⟫_ℝ := by
    simp only [real_inner_comm (h • ∑ i, T.b i • v i) d, real_inner_smul_left, sum_inner]
  have hquad : ‖h • ∑ i, T.b i • v i‖ ^ 2 =
      h ^ 2 * ∑ i, ∑ j, (T.b i * T.b j) * ⟪v i, v j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← pow_two]
    -- Expand the left and right sums in order, then distribute their scalar coefficients.
    simp_rw [sum_inner, real_inner_smul_left, inner_sum, real_inner_smul_right,
      Finset.mul_sum, mul_assoc]
  have hstage : (∑ i, T.b i * ⟪v i, d + h • ∑ j, T.A i j • v j⟫_ℝ) =
      (∑ i, T.b i * ⟪v i, d⟫_ℝ) + h * ∑ i, ∑ j, (T.b i * T.A i j) * ⟪v i, v j⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right, inner_sum, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : (∑ i, ∑ j, (T.b j * T.A j i) * ⟪v i, v j⟫_ℝ) =
      ∑ i, ∑ j, (T.b i * T.A i j) * ⟪v i, v j⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (v i) (v j)]
  rw [norm_add_sq_real, hlin, hquad, hstage]
  simp only [algStabMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hswap]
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

end TauCeti.ButcherTableau
