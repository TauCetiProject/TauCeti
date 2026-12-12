/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.DiscreteOrthogonality
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral
import TauCeti.NumericalAnalysis.Quadrature.Steklov

/-!
# Clenshaw–Curtis quadrature

The `(n + 1)`-point Clenshaw–Curtis rule on `[-1, 1]` takes as nodes the Chebyshev points
`x_j = cos (jπ/n)`, `j = 0, …, n` (`TauCeti.ccNode`, Mathlib's `Polynomial.Chebyshev.node`), and
as weights the integrals over `[-1, 1]` of the Lagrange basis polynomials of these nodes
(`TauCeti.ccWeight`), so that it integrates every polynomial of degree at most `n` exactly.

With `c_k = 1` for `k = 0, n` and `c_k = 2` for `0 < k < n`, the discrete orthogonality of the
Chebyshev polynomials at the nodes gives, for `n ≠ 0`, the explicit weights

`w_j = c_j / (2n) · ∑_{k=0}^{n} c_k T_k(x_j) ∫_{-1}^{1} T_k`,

where `∫_{-1}^{1} T_k = 2/(1 − k²)` for even `k` and `0` for odd `k`
(`TauCeti.integral_chebyshevT`). Since `∑_{k even, 2 ≤ k ≤ n} 4/(k² − 1) < 2`, the term `k = 0`
dominates and every weight is positive (Imhof's theorem). The weights are symmetric, so the rule
vanishes on every odd monomial; for even `n ≥ 2` it is therefore also exact on `x^{n+1}`, hence
on every polynomial of degree at most `n + 1`. Positivity and
exactness give, through Steklov's theorem, the convergence of the rules for every continuous
function on `[-1, 1]`.

At `n = 0` the single node is `cos 0 = 1` with weight `2`; the rule is then exact on constants
only, so the explicit weights and the exactness in degree `n + 1` assume `n ≠ 0`.

## Main definitions

* `TauCeti.legendreMeasure`: Lebesgue measure restricted to `[-1, 1]`.
* `TauCeti.ccNode n j`: the Chebyshev point `cos (jπ/n)`, `j : Fin (n + 1)`.
* `TauCeti.ccWeight n j`: the Clenshaw–Curtis weight, `∫ ℓ_j` against `legendreMeasure`.

## Main results

* `TauCeti.integral_eq_sum_ccWeight_mul`: the rule is exact on polynomials of degree at most `n`.
* `TauCeti.ccWeight_eq_sum`: the explicit weights.
* `TauCeti.ccWeight_pos`, `TauCeti.ccWeight_rev`: the weights are positive and symmetric.
* `TauCeti.sum_ccWeight_mul_pow_of_odd`: for `n ≠ 0` the rule vanishes on odd monomials.
* `TauCeti.integral_eq_sum_ccWeight_mul_of_even`: for even `n ≠ 0` the rule is exact on
  polynomials of degree at most `n + 1`.
* `TauCeti.ccWeight_pos_and_exact`: the four properties together, for `n ≥ 1`.
* `TauCeti.tendsto_clenshawCurtis`: the rules converge for every function continuous on
  `[-1, 1]`.

## References

* H. Brass, K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs 178, AMS, 2011,
  Definition 5.3.1 (p. 110) and Theorem 5.4.1 (Imhof, p. 115).
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 19,
  (19.6).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Finset Polynomial Real

namespace TauCeti

/-! ### Lebesgue measure on `[-1, 1]` -/

/-- Lebesgue measure on `[-1, 1]`, the orthogonality measure of the Legendre polynomials. -/
def legendreMeasure : Measure ℝ := volume.restrict (Icc (-1) 1)

/-- The defining formula of `TauCeti.legendreMeasure`. -/
theorem legendreMeasure_def : legendreMeasure = volume.restrict (Icc (-1) 1) := (rfl)

instance : IsFiniteMeasure legendreMeasure := by
  rw [legendreMeasure_def]
  exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

/-- `legendreMeasure` is carried by `[-1, 1]`. -/
theorem ae_mem_Icc_legendreMeasure : ∀ᵐ t ∂legendreMeasure, t ∈ Icc (-1 : ℝ) 1 := by
  rw [legendreMeasure_def]
  exact ae_restrict_mem measurableSet_Icc

/-- Integration against `legendreMeasure` is the interval integral over `[-1, 1]`. -/
theorem integral_legendreMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t, f t ∂legendreMeasure = ∫ t in (-1 : ℝ)..1, f t := by
  rw [legendreMeasure_def, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

/-! ### Nodes and weights -/

/-- The `n + 1` Clenshaw–Curtis nodes, the Chebyshev points `cos (jπ/n)`, `j = 0, …, n`. For
`n = 0` the only node is `cos 0 = 1`. -/
def ccNode (n : ℕ) (j : Fin (n + 1)) : ℝ := Chebyshev.node n j

/-- The defining formula of `TauCeti.ccNode`. -/
theorem ccNode_def (n : ℕ) (j : Fin (n + 1)) : ccNode n j = Chebyshev.node n j := (rfl)

/-- The first Clenshaw–Curtis node is `1`. -/
@[simp]
theorem ccNode_zero (n : ℕ) : ccNode n 0 = 1 := by
  rw [ccNode_def, Fin.val_zero, Chebyshev.node_eq_one]

/-- The Clenshaw–Curtis nodes lie in `[-1, 1]`. -/
theorem ccNode_mem_Icc (n : ℕ) (j : Fin (n + 1)) : ccNode n j ∈ Icc (-1 : ℝ) 1 := by
  rw [ccNode_def]
  exact Chebyshev.node_mem_Icc

/-- The Clenshaw–Curtis nodes are distinct. -/
theorem ccNode_injective (n : ℕ) : Function.Injective (ccNode n) := fun i j h ↦ by
  rw [ccNode_def, ccNode_def] at h
  exact Fin.ext <| (Chebyshev.strictAntiOn_node n).injOn (by simp [i.is_lt]) (by simp [j.is_lt]) h

/-- For `n ≠ 0` the Clenshaw–Curtis nodes are symmetric about `0`. -/
theorem ccNode_rev {n : ℕ} (hn : n ≠ 0) (j : Fin (n + 1)) : ccNode n j.rev = -ccNode n j := by
  have hj : n + 1 - (j + 1) = n - j := by omega
  rw [ccNode_def, ccNode_def, Fin.val_rev, hj]
  exact Chebyshev.node_sub hn (by omega)

/-- The Clenshaw–Curtis weights: `w_j = ∫ ℓ_j` against `legendreMeasure`, where `ℓ_j` is the
Lagrange basis polynomial of the node `x_j` among the `n + 1` Chebyshev points. -/
def ccWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ∫ t, (Lagrange.basis univ (ccNode n) j).eval t ∂legendreMeasure

/-- The defining formula of `TauCeti.ccWeight`. -/
theorem ccWeight_def (n : ℕ) (j : Fin (n + 1)) :
    ccWeight n j = ∫ t, (Lagrange.basis univ (ccNode n) j).eval t ∂legendreMeasure :=
  (rfl)

/-- The Clenshaw–Curtis rule with `n + 1` points integrates every polynomial of degree at most `n`
exactly. -/
theorem integral_eq_sum_ccWeight_mul {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j, ccWeight n j * q.eval (ccNode n j) := by
  have hdeg : q.degree < #(univ : Finset (Fin (n + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast n.lt_succ_self)
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (ccNode_injective n).injOn hdeg]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ccWeight_def, integral_legendreMeasure, mul_comm]

/-- The Clenshaw–Curtis weights sum to `2`, the length of `[-1, 1]`. -/
@[simp]
theorem sum_ccWeight (n : ℕ) : ∑ j, ccWeight n j = 2 := by
  have h := integral_eq_sum_ccWeight_mul (n := n) (q := 1) (by simp)
  simp only [eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- **The explicit Clenshaw–Curtis weights.** For `n ≠ 0`,
`w_j = c_j / (2n) · ∑_{k=0}^{n} c_k T_k(x_j) ∫_{-1}^{1} T_k`, where `c_k = 1` for `k = 0, n`
and `c_k = 2` for `0 < k < n`. -/
theorem ccWeight_eq_sum {n : ℕ} (hn : n ≠ 0) (j : Fin (n + 1)) :
    ccWeight n j = (if (j : ℕ) = 0 ∨ (j : ℕ) = n then 1 else 2) / (2 * n) *
      ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
        (Chebyshev.T ℝ k).eval (ccNode n j) * ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x := by
  -- Expand `∫ T_k` by exactness and sum over `k` by discrete orthogonality.
  have hsum : ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
        (Chebyshev.T ℝ k).eval (ccNode n j) * ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x =
      ∑ i, ccWeight n i * ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) *
        (Chebyshev.T ℝ k).eval (ccNode n i) * (Chebyshev.T ℝ k).eval (ccNode n j) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [integral_eq_sum_ccWeight_mul (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk)),
      mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [ccNode_def, Chebyshev.sum_range_ite_mul_eval_T_node_mul_eval_T_node hn
    (Nat.lt_succ_iff.mp (Fin.is_lt _)) (Nat.lt_succ_iff.mp j.is_lt), Fin.val_inj] at hsum
  rw [ccNode_def, hsum, Fintype.sum_eq_single j fun i hi ↦ by rw [ite_eq_right hi, mul_zero],
    ite_eq_left rfl]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  split_ifs <;> field_simp

/-- **Imhof's theorem** (Brass–Petras, Theorem 5.4.1): the Clenshaw–Curtis weights are positive.
For `n = 0` the single weight is `2`. -/
theorem ccWeight_pos (n : ℕ) (j : Fin (n + 1)) : 0 < ccWeight n j := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Fin.fin_one_eq_zero j, ← Fin.sum_univ_one (ccWeight 0), sum_ccWeight]
    exact two_pos
  rw [ccWeight_eq_sum hn]
  refine mul_pos (by positivity) ?_
  set f : ℕ → ℝ := fun k ↦ 2 / (2 * (k / 2 : ℕ) + 1) with hf
  -- Each term `k + 1 ≥ 1` is at least `-(f k - f (k + 1))`, and these bounds telescope.
  have hterm (k : ℕ) : -(f k - f (k + 1)) ≤ (if k + 1 = 0 ∨ k + 1 = n then (1 : ℝ) else 2) *
      (Chebyshev.T ℝ (k + 1 : ℕ)).eval (ccNode n j) *
        ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ (k + 1 : ℕ)).eval x := by
    have hc : |(if k + 1 = 0 ∨ k + 1 = n then (1 : ℝ) else 2)| ≤ 2 := by
      split_ifs <;> norm_num
    have hT : |(Chebyshev.T ℝ (k + 1 : ℕ)).eval (ccNode n j)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr (ccNode_mem_Icc n j))
    rw [hf, ← two_mul_abs_integral_chebyshevT_succ, neg_le]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    have hcT := mul_le_mul hc hT (abs_nonneg _) zero_le_two
    rw [mul_one] at hcT
    exact mul_le_mul_of_nonneg_right hcT (abs_nonneg _)
  have hsum := sum_le_sum fun k (_ : k ∈ range n) ↦ hterm k
  rw [sum_neg_distrib, sum_range_sub'] at hsum
  have h0 : (if 0 = 0 ∨ 0 = n then (1 : ℝ) else 2) *
      (Chebyshev.T ℝ (0 : ℕ)).eval (ccNode n j) *
        ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ (0 : ℕ)).eval x = 2 := by
    rw [integral_chebyshevT]
    norm_num
  have hf0 : f 0 = 2 := by norm_num [hf]
  have hfn : 0 < f n := by positivity
  rw [sum_range_succ', h0]
  linarith

/-- The Clenshaw–Curtis weights are symmetric: `w_{n-j} = w_j`. -/
theorem ccWeight_rev (n : ℕ) (j : Fin (n + 1)) : ccWeight n j.rev = ccWeight n j := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Fin.fin_one_eq_zero j, Fin.rev_zero, Fin.last_zero]
  rw [ccWeight_eq_sum hn, ccWeight_eq_sum hn, ccNode_rev hn, Fin.val_rev]
  congr 1
  · have := j.is_lt
    congr 1
    exact if_congr (by omega) rfl rfl
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [Chebyshev.T_eval_neg, integral_chebyshevT]
    by_cases hk : Even k
    · rw [Int.negOnePow_even _ (by exact_mod_cast hk.natCast), Units.val_one, Int.cast_one,
        one_mul]
    · simp only [ite_eq_right hk, mul_zero]

/-- For `n ≠ 0` the Clenshaw–Curtis rule gives `0` on every odd monomial `x^m`, since the nodes
and weights are symmetric. -/
theorem sum_ccWeight_mul_pow_of_odd {n m : ℕ} (hn : n ≠ 0) (hm : Odd m) :
    ∑ j, ccWeight n j * ccNode n j ^ m = 0 := by
  have h := Fintype.sum_equiv Fin.revPerm (fun j ↦ ccWeight n j * ccNode n j ^ m)
    (fun j ↦ ccWeight n j.rev * ccNode n j.rev ^ m) fun j ↦ by simp
  simp only [ccWeight_rev, ccNode_rev hn, hm.neg_pow, mul_neg, sum_neg_distrib] at h
  linarith

/-- For even `n ≠ 0` the Clenshaw–Curtis rule with `n + 1` points integrates every polynomial of
degree at most `n + 1` exactly. -/
theorem integral_eq_sum_ccWeight_mul_of_even {n : ℕ} (hn : n ≠ 0) (he : Even n) {q : ℝ[X]}
    (hq : q.natDegree ≤ n + 1) :
    ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j, ccWeight n j * q.eval (ccNode n j) := by
  -- Split off the monomial `x^{n+1}`, whose integral and rule both vanish.
  set a := q.coeff (n + 1)
  set r := q - C a * X ^ (n + 1) with hr
  have hrdeg : r.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hr, coeff_sub, coeff_C_mul_X_pow]
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
    · rw [← h, ite_eq_left rfl, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right (by omega), sub_zero]
  have hq' : q = r + C a * X ^ (n + 1) := by rw [hr, sub_add_cancel]
  have hX : ∫ x in (-1 : ℝ)..1, x ^ (n + 1) = 0 := by
    rw [integral_pow, (he.add_one.add_one).neg_pow, one_pow, sub_self, zero_div]
  rw [hq']
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_add, sum_add_distrib]
  rw [intervalIntegral.integral_add ((Polynomial.continuous r).intervalIntegrable _ _)
    (((continuous_pow _).const_mul a).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    hX, integral_eq_sum_ccWeight_mul hrdeg]
  simp only [mul_left_comm _ a, ← mul_sum, sum_ccWeight_mul_pow_of_odd hn he.add_one]

/-- **Clenshaw–Curtis weights.** For `n ≥ 1` the Clenshaw–Curtis weights are positive
(Brass–Petras, Theorem 5.4.1) and symmetric, and the rule is exact for every polynomial of degree
at most `n`, and of degree at most `n + 1` when `n` is even. -/
theorem ccWeight_pos_and_exact {n : ℕ} (hn : 1 ≤ n) :
    (∀ j, 0 < ccWeight n j) ∧ (∀ j, ccWeight n j = ccWeight n j.rev) ∧
      (∀ q : ℝ[X], q.natDegree ≤ n →
        ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j, ccWeight n j * q.eval (ccNode n j)) ∧
      (Even n → ∀ q : ℝ[X], q.natDegree ≤ n + 1 →
        ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j, ccWeight n j * q.eval (ccNode n j)) := by
  have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  exact ⟨ccWeight_pos n, fun j ↦ (ccWeight_rev n j).symm,
    fun _ ↦ integral_eq_sum_ccWeight_mul, fun he _ ↦ integral_eq_sum_ccWeight_mul_of_even hn' he⟩

/-- **Convergence of Clenshaw–Curtis quadrature.** The Clenshaw–Curtis rules converge to the
integral of every function continuous on `[-1, 1]`, by Steklov's theorem: the weights are positive
and the rules are eventually exact on every polynomial. -/
theorem tendsto_clenshawCurtis {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    Tendsto (fun n ↦ ∑ j, ccWeight n j * f (ccNode n j)) atTop
      (𝓝 (∫ x in (-1 : ℝ)..1, f x)) := by
  rw [← integral_legendreMeasure]
  refine tendsto_sum_of_nonneg_of_exact (κ := fun n ↦ Fin (n + 1)) ae_mem_Icc_legendreMeasure
    (Eventually.of_forall fun n j ↦ ccNode_mem_Icc n j)
    (Eventually.of_forall fun n j ↦ (ccWeight_pos n j).le)
    (fun p ↦ (eventually_ge_atTop p.natDegree).mono fun n hn ↦ ?_) hf
  rw [integral_legendreMeasure]
  exact integral_eq_sum_ccWeight_mul hn

end TauCeti
