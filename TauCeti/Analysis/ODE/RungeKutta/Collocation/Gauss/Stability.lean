/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Gauss.Basic
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Polynomial
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.ODE.RungeKutta.Order.Simplifying
import TauCeti.Analysis.ODE.RungeKutta.Stability.Pade

/-!
# The stability function of the Gauss methods

The stability function of the `s`-stage Gauss method is the diagonal Padé approximant
`p_ss(z) / q_ss(z)` of the exponential, and the method is A-stable.

The results are proved for the tableaux that satisfy the simplifying assumptions `B(2s)` and `C(s)`.
These imply `D(s)`, hence the tree conditions through order `2s`. Numerator and denominator of the
stability function have degree at most `s`, so they form the `[s/s]` Padé pair.

For A-stability, `B(2s)` and `C(s)` make the algebraic-stability matrix vanish and the weights
positive, which bounds the stability function on the closed left half-plane away from its poles.
There are no poles there: if `v = z A v` with `Re z ≤ 0`, the energy estimate behind algebraic
stability gives `∑ i, b i * v i = 0`, then `D(s)` gives `∑ i, b i * c i ^ q * v i = 0` for all
`q ≤ s` by induction, and `v = 0` as the nodes are distinct.

On the imaginary axis the stability function has absolute value `1`, so the Gauss methods are not
L-stable.

## Main results

* `TauCeti.ButcherTableau.treeConditions_of_simplifyingB_of_simplifyingC`,
  `TauCeti.gauss_treeConditions`: the tree conditions through order `2s`.
* `TauCeti.ButcherTableau.stabNum_stabDen_of_simplifyingB_of_simplifyingC`: the Padé pair.
* `TauCeti.ButcherTableau.isAStable_of_simplifyingB_of_simplifyingC`: A-stability.
* `TauCeti.ButcherTableau.norm_stabilityFunction_mul_I_of_simplifyingB_of_simplifyingC`,
  `TauCeti.ButcherTableau.not_isLStable_of_simplifyingB_of_simplifyingC`: the absolute value on the
  imaginary axis, and the failure of L-stability.
* `TauCeti.gauss_stability`: the Padé pair and A-stability for the Gauss methods.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem IV.5.2, p. 72.
-/

public section

open Filter Finset Function Matrix

namespace TauCeti

variable {s : ℕ}

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- **`B(2s)` and `C(s)` give the tree conditions through order `2s`.** -/
theorem treeConditions_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.TreeConditions (2 * s) :=
  treeConditions_of_simplifying hB hC (simplifyingD_of_simplifyingB_of_simplifyingC hB hC)
    (by omega) (by omega)

/-- **Under `B(2s)` and `C(s)` the stability function is the `[s/s]` Padé approximant** of the
exponential. -/
theorem stabNum_stabDen_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.stabNum = padeNum s s ∧ T.stabDen = padeDen s s :=
  stabNum_eq_padeNum_and_stabDen_eq_padeDen T.natDegree_stabNum_le T.natDegree_stabDen_le
    fun _ hj ↦ (treeConditions_of_simplifyingB_of_simplifyingC hB hC).dotProduct_pow_mulVec_one
      (by omega)

/-- `B(2s)` and `C(s)` give algebraic stability. -/
private theorem isAlgebraicallyStable_of_simplifyingB_of_simplifyingC
    (hB : T.SimplifyingB (2 * s)) (hC : T.SimplifyingC s) : T.IsAlgebraicallyStable :=
  ⟨fun i ↦ ((hB.mono (Nat.sub_le _ 1)).b_pos i).le,
    algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC hB hC ▸ .zero⟩

/-- Under `B(2s)` and `C(s)` the equation `v = z A v` has only the solution `v = 0` if
`Re z ≤ 0`. -/
private theorem eq_zero_of_forall_eq_mul_sum (hB : T.SimplifyingB (2 * s)) (hC : T.SimplifyingC s)
    {z : ℂ} (hz : z.re ≤ 0) {v : Fin s → ℂ} (hv : ∀ i, v i = z * ∑ j, (T.A i j : ℂ) * v j) :
    v = 0 := by
  by_contra hv0
  -- the energy estimate for the slopes `v` and the initial value `0`
  have h0 : ∑ i, (T.b i : ℂ) * v i = 0 := by
    have h := norm_add_weighted_sum_le_of_isAlgebraicallyStable
      (isAlgebraicallyStable_of_simplifyingB_of_simplifyingC hB hC) (d := (0 : ℂ)) (v := v)
      zero_le_one fun i ↦ by
        simp only [zero_add, one_smul, Complex.real_smul]
        rw [hv i, Complex.real_inner_mul_self_left]
        exact mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _)
    simpa using h
  have hD := simplifyingD_iff.1 (simplifyingD_of_simplifyingB_of_simplifyingC hB hC)
  -- `D(s)` determines each weighted moment of `v` from the previous one
  have hmom (q : ℕ) (hq : q ≤ s) : ∑ i, (T.b i : ℂ) * T.c i ^ q * v i = 0 := by
    induction q with
    | zero => simpa using h0
    | succ q ih =>
      have hDq (j : Fin s) : ∑ i, (T.b i : ℂ) * T.c i ^ q * T.A i j =
          T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) := mod_cast hD q hq j
      have h : ∑ i, (T.b i : ℂ) * T.c i ^ q * v i =
          z / (q + 1) * (∑ i, (T.b i : ℂ) * v i - ∑ i, (T.b i : ℂ) * T.c i ^ (q + 1) * v i) := by
        calc ∑ i, (T.b i : ℂ) * T.c i ^ q * v i
            = z * ∑ i, ∑ j, (T.b i : ℂ) * T.c i ^ q * T.A i j * v j := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              conv_lhs => rw [hv i]
              simp only [mul_sum]
              exact sum_congr rfl fun j _ ↦ by ring
          _ = z * ∑ j, T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) * v j := by
              rw [sum_comm]
              simp only [← sum_mul, hDq]
          _ = _ := by
              rw [← sum_sub_distrib, mul_sum, mul_sum]
              exact sum_congr rfl fun j _ ↦ by ring
      rw [ih (by omega), h0, zero_sub, mul_neg, zero_eq_neg, mul_eq_zero] at h
      refine h.resolve_left (div_ne_zero (fun hz0 ↦ hv0 ?_) (Nat.cast_add_one_ne_zero q))
      exact funext fun i ↦ by simpa [hz0] using hv i
  have hbv : (fun i ↦ (T.b i : ℂ) * v i) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (Complex.ofReal_injective.comp (hB.mono (Nat.sub_le _ 1)).injective_c) fun q ↦ by
        rw [← hmom q q.isLt.le]
        exact sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply]; ring
  refine hv0 (funext fun i ↦ ?_)
  exact (mul_eq_zero.1 (congrFun hbv i)).resolve_left
    (Complex.ofReal_ne_zero.2 ((hB.mono (Nat.sub_le _ 1)).b_pos i).ne')

/-- **`B(2s)` and `C(s)` give A-stability.** -/
theorem isAStable_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.IsAStable := by
  refine isAStable_iff.2 fun z hz ↦ ?_
  have hdet : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
    refine hv0 (eq_zero_of_forall_eq_mul_sum hB hC hz fun i ↦ ?_)
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hv
    simpa [mulVec, dotProduct] using congrFun hv i
  refine mem_stabilityRegion_iff.2 ⟨hdet, ?_⟩
  rw [← anStabilityFunction_const]
  refine isANStable_iff.1 (isANStable_of_isAlgebraicallyStable
    (isAlgebraicallyStable_of_simplifyingB_of_simplifyingC hB hC)) _ (fun _ ↦ hz)
    (fun _ _ _ ↦ rfl) ?_
  rwa [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-- **Under `B(2s)` and `C(s)` the stability function has absolute value `1` on the imaginary
axis.** -/
theorem norm_stabilityFunction_mul_I_of_simplifyingB_of_simplifyingC
    (hB : T.SimplifyingB (2 * s)) (hC : T.SimplifyingC s) (y : ℝ) :
    ‖T.stabilityFunction (y * Complex.I)‖ = 1 := by
  obtain ⟨hP, hQ⟩ := stabNum_stabDen_of_simplifyingB_of_simplifyingC hB hC
  have hA := isAStable_of_simplifyingB_of_simplifyingC hB hC
  have hz := (mem_stabilityRegion_iff.1
    (isAStable_iff.1 hA (y * Complex.I) (by simp))).1
  rw [← eval_stabDen] at hz
  -- `Q (i y) = P (-i y)` is the conjugate of `P (i y)`
  have hconj : T.stabDen.eval (y * Complex.I) =
      (starRingEnd ℂ) (T.stabNum.eval (y * Complex.I)) := by
    have hy : -(y * Complex.I : ℂ) = (starRingEnd ℂ) (y * Complex.I) := by simp
    rw [hQ, padeDen_eq_padeNum_comp_neg_X, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, ← hP, hy, stabNum_eq_map_realStabNum]
    simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [stabilityFunction_eq_eval_stabNum_div_eval_stabDen hz, norm_div,
    ← Complex.norm_conj, ← hconj, div_self (norm_ne_zero_iff.2 hz)]

/-- **`B(2s)` and `C(s)` exclude L-stability.** In particular the Gauss methods are not L-stable. -/
theorem not_isLStable_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : ¬T.IsLStable := fun h ↦ by
  have hy : Tendsto (fun y : ℝ ↦ (y * Complex.I : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  have h1 := h.tendsto_norm_stabilityFunction.comp hy
  simp only [comp_def, norm_stabilityFunction_mul_I_of_simplifyingB_of_simplifyingC hB hC] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end ButcherTableau

variable {c : Fin s → ℝ}

/-- The Gauss methods satisfy the tree conditions through order `2s`. -/
theorem gauss_treeConditions (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).TreeConditions (2 * s) :=
  ButcherTableau.treeConditions_of_simplifyingB_of_simplifyingC (gauss_simplifyingB hc hroot)
    (simplifyingC_collocationTableau hc)

/-- **Stability of the Gauss methods.** The stability function of the `s`-stage Gauss method is the
`[s/s]` Padé approximant of the exponential, and the method is A-stable. -/
theorem gauss_stability (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).stabNum = padeNum s s ∧
      (collocationTableau c).stabDen = padeDen s s ∧ (collocationTableau c).IsAStable :=
  have hB := gauss_simplifyingB hc hroot
  have hC := simplifyingC_collocationTableau hc
  have h := ButcherTableau.stabNum_stabDen_of_simplifyingB_of_simplifyingC hB hC
  ⟨h.1, h.2, ButcherTableau.isAStable_of_simplifyingB_of_simplifyingC hB hC⟩

end TauCeti
