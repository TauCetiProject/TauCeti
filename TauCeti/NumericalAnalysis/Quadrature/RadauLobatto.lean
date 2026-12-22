/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.NumericalAnalysis.Quadrature.Interpolatory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.NumericalAnalysis.Quadrature.Steklov

/-!
# The Gauss–Radau and Gauss–Lobatto rules

Let `μ` be an orthogonality measure. The *Gauss–Radau rule* with `n + 1` nodes prescribes the node
`a` at or to the left of the support of `μ` and takes as the other `n` nodes the zeros of the `n`-th
monic orthogonal polynomial of the *Radau measure* `|x − a| dμ(x)`. The *Gauss–Lobatto rule* with
`n + 2` nodes fixes both endpoints of `[a, b]` and takes as the other `n` nodes the zeros of the
`n`-th monic orthogonal polynomial of the *Lobatto measure* `|x − a| |x − b| dμ(x)`. Both rules
have the interpolatory weights of their nodes (`TauCeti.interpWeight`).

If `μ` is concentrated on `[a, ∞)`, the Radau measure is `(x − a) dμ(x)`, the node polynomial of
the Radau nodes is `(X − a) π_n(·; μ_a)`, and the orthogonality of `π_n(·; μ_a)` for `μ_a` says
that this node polynomial is orthogonal for `μ` to every polynomial of degree less than `n`. By
Jacobi's theorem the Radau rule is therefore exact in degree `2n`. In the same way, if `μ` is
concentrated on `[a, b]`, the Lobatto measure is `(x − a)(b − x) dμ(x)` and the Lobatto rule is
exact in degree `2n + 1`. All weights are positive: a Radau weight is the integral of the square
of its Lagrange basis polynomial, which has degree `2n`; the Lobatto weight at a node `x_j` is
`∫ q dμ / q(x_j)` for a polynomial `q` of degree at most `2n + 1` that is nonnegative on `[a, b]`,
positive at `x_j` and zero at every other node, namely `(b − x) π_n²`, `(x − a) π_n²`, or
`(x − a)(b − x) (π_n / (x − x_j))²`.

If `μ` is concentrated on `[a, b]`, all nodes of both rules lie in this interval. Both rules
have positive weights and integrate each fixed polynomial exactly for all sufficiently large `n`.
Steklov's theorem (Kress, Corollary 12.5) applied to the dense set of polynomials gives
convergence for every function continuous on `[a, b]`.

## Main definitions

* `TauCeti.OrthogonalPolynomials.radauMeasure μ a`: the measure `|x − a| dμ(x)`.
* `TauCeti.OrthogonalPolynomials.lobattoMeasure μ a b`: the measure `|x − a| |x − b| dμ(x)`.
* `TauCeti.OrthogonalPolynomials.radauNode μ a n`: the `n + 1` Radau nodes, `a` followed by the
  zeros of `monic (radauMeasure μ a) n`.
* `TauCeti.OrthogonalPolynomials.lobattoNode μ a b n`: the `n + 2` Lobatto nodes, `a`, the zeros
  of `monic (lobattoMeasure μ a b) n`, and `b`.

## Main results

* `TauCeti.OrthogonalPolynomials.radau_lobatto_spec`: for `μ` concentrated on `[a, b]`, both
  measures are orthogonality measures, both families of nodes are distinct, and the interior
  nodes lie in `(a, b)`.
* `TauCeti.OrthogonalPolynomials.radauNode_mem_Icc` and
  `TauCeti.OrthogonalPolynomials.lobattoNode_mem_Icc`: if `μ` is
  concentrated on `[a, b]`, every node of either rule lies in `[a, b]`, including the fixed nodes.
* `TauCeti.OrthogonalPolynomials.radau_exact`: the Radau rule is exact for every polynomial of
  degree at most `2n`, and its weights are positive.
* `TauCeti.OrthogonalPolynomials.lobatto_exact`: the Lobatto rule is exact for every polynomial
  of degree at most `2n + 1`, and its weights are positive.
* `TauCeti.OrthogonalPolynomials.tendsto_sum_interpWeight_radauNode` and
  `TauCeti.OrthogonalPolynomials.tendsto_sum_interpWeight_lobattoNode`:
  for `μ` concentrated on `[a, b]`, both rules converge to the integral of every real-valued
  function continuous on `[a, b]`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.4.2, (1.4.21)–(1.4.22), pp. 25–26.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Corollary 12.5, p. 222.
-/

public section

noncomputable section

open MeasureTheory Polynomial Finset Set

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {a b : ℝ}

/-! ### The Radau and Lobatto measures -/

/-- The Radau measure `|x − a| dμ(x)`. -/
def radauMeasure (μ : Measure ℝ) (a : ℝ) : Measure ℝ :=
  μ.withDensity fun x ↦ ENNReal.ofReal |x - a|

/-- The defining formula of `TauCeti.OrthogonalPolynomials.radauMeasure`. -/
theorem radauMeasure_def (μ : Measure ℝ) (a : ℝ) :
    radauMeasure μ a = μ.withDensity fun x ↦ ENNReal.ofReal |x - a| :=
  (rfl)

/-- The Lobatto measure `|x − a| |x − b| dμ(x)`. -/
def lobattoMeasure (μ : Measure ℝ) (a b : ℝ) : Measure ℝ :=
  μ.withDensity fun x ↦ ENNReal.ofReal (|x - a| * |x - b|)

/-- The defining formula of `TauCeti.OrthogonalPolynomials.lobattoMeasure`. -/
theorem lobattoMeasure_def (μ : Measure ℝ) (a b : ℝ) :
    lobattoMeasure μ a b = μ.withDensity fun x ↦ ENNReal.ofReal (|x - a| * |x - b|) :=
  (rfl)

/-- Integration against the Radau measure: `∫ f d(|x − a| μ) = ∫ |x − a| f(x) dμ(x)`. -/
theorem integral_radauMeasure (μ : Measure ℝ) (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂radauMeasure μ a = ∫ x, |x - a| * f x ∂μ := by
  rw [radauMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- Integration against the Lobatto measure:
`∫ f d(|x − a| |x − b| μ) = ∫ |x − a| |x − b| f(x) dμ(x)`. -/
theorem integral_lobattoMeasure (μ : Measure ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂lobattoMeasure μ a b = ∫ x, |x - a| * |x - b| * f x ∂μ := by
  rw [lobattoMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (abs_nonneg _)), smul_eq_mul]

/-- The Radau measure is absolutely continuous with respect to `μ`. -/
theorem radauMeasure_absolutelyContinuous (μ : Measure ℝ) (a : ℝ) : radauMeasure μ a ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- The Lobatto measure is absolutely continuous with respect to `μ`. -/
theorem lobattoMeasure_absolutelyContinuous (μ : Measure ℝ) (a b : ℝ) :
    lobattoMeasure μ a b ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- The Radau measure of an orthogonality measure is an orthogonality measure. -/
theorem isOrthogonalityMeasure_radauMeasure (hμ : IsOrthogonalityMeasure μ) (a : ℝ) :
    IsOrthogonalityMeasure (radauMeasure μ a) := by
  simpa [radauMeasure_def] using hμ.withDensity_abs_eval (X_sub_C_ne_zero a)

/-- The Lobatto measure of an orthogonality measure is an orthogonality measure. -/
theorem isOrthogonalityMeasure_lobattoMeasure (hμ : IsOrthogonalityMeasure μ) (a b : ℝ) :
    IsOrthogonalityMeasure (lobattoMeasure μ a b) := by
  simpa [lobattoMeasure_def, abs_mul] using
    hμ.withDensity_abs_eval (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))

/-- If `μ` is concentrated on `[a, ∞)`, the pairing of the Radau measure is
`⟨p, q⟩ = ∫ (x − a) p(x) q(x) dμ(x)`. -/
theorem pairing_radauMeasure (ha : ∀ᵐ x ∂μ, a ≤ x) (p q : ℝ[X]) :
    pairing (radauMeasure μ a) p q = ∫ x, (x - a) * (p.eval x * q.eval x) ∂μ := by
  rw [pairing_def, integral_radauMeasure]
  refine integral_congr_ae ?_
  filter_upwards [ha] with x hx
  rw [abs_of_nonneg (sub_nonneg.2 hx)]

/-- If `μ` is concentrated on `[a, b]`, the pairing of the Lobatto measure is
`⟨p, q⟩ = ∫ (x − a)(b − x) p(x) q(x) dμ(x)`. -/
theorem pairing_lobattoMeasure (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (p q : ℝ[X]) :
    pairing (lobattoMeasure μ a b) p q = ∫ x, (x - a) * (b - x) * (p.eval x * q.eval x) ∂μ := by
  rw [pairing_def, integral_lobattoMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hab] with x hx
  rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_of_nonpos (sub_nonpos.2 hx.2), neg_sub]

/-! ### The Radau and Lobatto nodes -/

/-- The `n + 1` Radau nodes: `a`, followed by the zeros of the `n`-th monic orthogonal polynomial
of the Radau measure `radauMeasure μ a`. -/
def radauNode (μ : Measure ℝ) (a : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons a (zeros (radauMeasure μ a) n)

/-- The first Radau node is `a`. -/
@[simp]
theorem radauNode_zero (μ : Measure ℝ) (a : ℝ) (n : ℕ) : radauNode μ a n 0 = a :=
  Fin.cons_zero _ _

/-- The interior Radau nodes are the zeros of `π_n(·; μ_a)`. -/
@[simp]
theorem radauNode_succ (μ : Measure ℝ) (a : ℝ) (n : ℕ) (i : Fin n) :
    radauNode μ a n i.succ = zeros (radauMeasure μ a) n i :=
  Fin.cons_succ _ _ _

/-- The `n + 2` Lobatto nodes: `a`, the zeros of the `n`-th monic orthogonal polynomial of the
Lobatto measure `lobattoMeasure μ a b`, and `b`. -/
def lobattoNode (μ : Measure ℝ) (a b : ℝ) (n : ℕ) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.snoc (zeros (lobattoMeasure μ a b) n) b)

/-- The first Lobatto node is `a`. -/
@[simp]
theorem lobattoNode_zero (μ : Measure ℝ) (a b : ℝ) (n : ℕ) : lobattoNode μ a b n 0 = a :=
  Fin.cons_zero _ _

/-- The interior Lobatto nodes are the zeros of `π_n(·; μ_{a,b})`. -/
@[simp]
theorem lobattoNode_succ_castSucc (μ : Measure ℝ) (a b : ℝ) (n : ℕ) (i : Fin n) :
    lobattoNode μ a b n i.castSucc.succ = zeros (lobattoMeasure μ a b) n i := by
  rw [lobattoNode, Fin.cons_succ, Fin.snoc_castSucc]

/-- The last Lobatto node is `b`. -/
@[simp]
theorem lobattoNode_last (μ : Measure ℝ) (a b : ℝ) (n : ℕ) :
    lobattoNode μ a b n (Fin.last (n + 1)) = b := by
  rw [lobattoNode, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- A quadrature sum over the Lobatto nodes, split into the two endpoints and the interior
nodes. -/
private theorem sum_mul_eval_lobattoNode (w : Fin (n + 2) → ℝ) (q : ℝ[X]) :
    ∑ j, w j * q.eval (lobattoNode μ a b n j) = w 0 * q.eval a +
      ∑ i : Fin n, w i.castSucc.succ * q.eval (zeros (lobattoMeasure μ a b) n i) +
        w (Fin.last _) * q.eval b := by
  simp only [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_castSucc (n := n), Fin.succ_last,
    lobattoNode_zero, lobattoNode_last, lobattoNode_succ_castSucc, add_assoc]

/-- If `μ` is concentrated on `[a, ∞)`, the interior Radau nodes are greater than `a`. -/
theorem lt_zeros_radauMeasure (hμ : IsOrthogonalityMeasure μ) (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ)
    (i : Fin n) : a < zeros (radauMeasure μ a) n i :=
  (isOrthogonalityMeasure_radauMeasure hμ a).lt_zeros
    (radauMeasure_absolutelyContinuous μ a |>.ae_le ha) n i

/-- If `μ` is concentrated on `[a, b]`, the interior Radau nodes lie in `(a, b)`. -/
theorem zeros_radauMeasure_mem_Ioo (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) (i : Fin n) : zeros (radauMeasure μ a) n i ∈ Ioo a b :=
  (isOrthogonalityMeasure_radauMeasure hμ a).zeros_mem_Ioo
    (radauMeasure_absolutelyContinuous μ a |>.ae_le hab) n i

/-- If an orthogonality measure `μ` is concentrated on `[a, b]`, all `n + 1` Radau nodes
with fixed node `a` lie in `[a, b]`. -/
theorem radauNode_mem_Icc (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) : ∀ i, radauNode μ a n i ∈ Icc a b := by
  simp only [Fin.forall_fin_succ, radauNode_zero, radauNode_succ]
  exact ⟨Set.left_mem_Icc.mpr (hμ.support_infinite.nontrivial.lt_of_ae_mem_Icc hab).le,
    fun i ↦ Ioo_subset_Icc_self (zeros_radauMeasure_mem_Ioo hμ hab n i)⟩

/-- If `μ` is concentrated on `[a, b]`, the interior Lobatto nodes lie in `(a, b)`. -/
theorem zeros_lobattoMeasure_mem_Ioo (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) (i : Fin n) :
    zeros (lobattoMeasure μ a b) n i ∈ Ioo a b :=
  (isOrthogonalityMeasure_lobattoMeasure hμ a b).zeros_mem_Ioo
    (lobattoMeasure_absolutelyContinuous μ a b |>.ae_le hab) n i

/-- If an orthogonality measure `μ` is concentrated on `[a, b]`, all `n + 2` Lobatto nodes
lie in `[a, b]`, including both endpoints. -/
theorem lobattoNode_mem_Icc (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) : ∀ i, lobattoNode μ a b n i ∈ Icc a b := by
  have hle := (hμ.support_infinite.nontrivial.lt_of_ae_mem_Icc hab).le
  simp only [Fin.forall_fin_succ (n := n + 1), Fin.forall_fin_succ' (n := n), Fin.succ_last,
    lobattoNode_zero, lobattoNode_succ_castSucc, lobattoNode_last]
  exact ⟨Set.left_mem_Icc.mpr hle,
    fun i ↦ Ioo_subset_Icc_self (zeros_lobattoMeasure_mem_Ioo hμ hab n i),
    Set.right_mem_Icc.mpr hle⟩

/-- If `μ` is concentrated on `[a, ∞)`, the Radau nodes are distinct. -/
theorem radauNode_injective (hμ : IsOrthogonalityMeasure μ) (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ) :
    Function.Injective (radauNode μ a n) :=
  Fin.cons_injective_of_injective
    (fun ⟨i, hi⟩ ↦ (lt_zeros_radauMeasure hμ ha n i).ne' hi)
    ((isOrthogonalityMeasure_radauMeasure hμ a).zeros_injective n)

/-- If `μ` is concentrated on `[a, b]`, the Lobatto nodes are distinct. -/
theorem lobattoNode_injective (hμ : IsOrthogonalityMeasure μ) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (n : ℕ) : Function.Injective (lobattoNode μ a b n) := by
  have hmem := zeros_lobattoMeasure_mem_Ioo hμ hab n
  refine Fin.cons_injective_of_injective ?_ (Fin.snoc_injective_of_injective
    ((isOrthogonalityMeasure_lobattoMeasure hμ a b).zeros_injective n)
    (fun ⟨i, hi⟩ ↦ (hmem i).2.ne hi))
  rintro ⟨j, hj⟩
  induction j using Fin.lastCases with
  | last => exact (hμ.support_infinite.nontrivial.lt_of_ae_mem_Icc hab).ne' (by simpa using hj)
  | cast i => exact (hmem i).1.ne' (by simpa using hj)

/-! ### Exactness -/

/-- The node polynomial of the Radau nodes is `(X − a) π_n(·; μ_a)`. -/
theorem nodal_radauNode (hμ : IsOrthogonalityMeasure μ) (a : ℝ) (n : ℕ) :
    Lagrange.nodal univ (radauNode μ a n) = (X - C a) * monic (radauMeasure μ a) n := by
  rw [(isOrthogonalityMeasure_radauMeasure hμ a).monic_eq_prod_zeros, Lagrange.nodal,
    Fin.prod_univ_succ, radauNode_zero]
  simp only [radauNode_succ]

/-- The node polynomial of the Lobatto nodes is `(X − a) (X − b) π_n(·; μ_{a,b})`. -/
theorem nodal_lobattoNode (hμ : IsOrthogonalityMeasure μ) (a b : ℝ) (n : ℕ) :
    Lagrange.nodal univ (lobattoNode μ a b n) =
      (X - C a) * (X - C b) * monic (lobattoMeasure μ a b) n := by
  rw [(isOrthogonalityMeasure_lobattoMeasure hμ a b).monic_eq_prod_zeros, Lagrange.nodal,
    Fin.prod_univ_succ, Fin.prod_univ_castSucc, Fin.succ_last, lobattoNode_zero, lobattoNode_last]
  simp only [lobattoNode_succ_castSucc]
  ring

/-- **Exactness of the Radau rule** (Gautschi, (1.4.21)). If `μ` is concentrated on `[a, ∞)`, the
`(n + 1)`-point Radau rule integrates every polynomial of degree at most `2n` exactly. -/
theorem integral_eval_eq_sum_interpWeight_radauNode_mul (hμ : IsOrthogonalityMeasure μ)
    (ha : ∀ᵐ x ∂μ, a ≤ x) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) :
    ∫ x, q.eval x ∂μ =
      ∑ i, interpWeight μ (radauNode μ a n) i * q.eval (radauNode μ a n i) := by
  refine (forall_integral_eval_eq_sum_interpWeight_mul_iff n
    (fun j _ ↦ hμ.integrable_pow j) (radauNode_injective hμ ha n)).2 (fun s hs ↦ ?_) q
    (by simp; omega)
  -- the node polynomial `(X − a) π_n(·; μ_a)` is orthogonal to `s` because `π_n(·; μ_a)` is
  simp_rw [nodal_radauNode hμ, eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
  rw [← pairing_radauMeasure ha]
  exact pairing_monic_eq_zero (isOrthogonalityMeasure_radauMeasure hμ a).integrable_pow hs

/-- **Exactness of the Lobatto rule** (Gautschi, (1.4.22)). If `μ` is concentrated on `[a, b]`,
the `(n + 2)`-point Lobatto rule integrates every polynomial of degree at most `2n + 1`
exactly. -/
theorem integral_eval_eq_sum_interpWeight_lobattoNode_mul (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n + 1) :
    ∫ x, q.eval x ∂μ =
      ∑ i, interpWeight μ (lobattoNode μ a b n) i * q.eval (lobattoNode μ a b n i) := by
  refine (forall_integral_eval_eq_sum_interpWeight_mul_iff n
    (fun j _ ↦ hμ.integrable_pow j) (lobattoNode_injective hμ hab n)).2 (fun s hs ↦ ?_) q
    (by simp; omega)
  -- `(x − a)(x − b) = −(x − a)(b − x)`, and `π_n(·; μ_{a,b})` is orthogonal to `s`
  have h := pairing_monic_eq_zero (isOrthogonalityMeasure_lobattoMeasure hμ a b).integrable_pow hs
  rw [pairing_lobattoMeasure hab] at h
  rw [nodal_lobattoNode hμ, ← neg_eq_zero, ← integral_neg, ← h]
  congr 1 with x
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

/-! ### Positivity of the weights -/

/-- If `μ` is concentrated on `[a, ∞)`, every Radau weight is positive. -/
theorem interpWeight_radauNode_pos (hμ : IsOrthogonalityMeasure μ) (ha : ∀ᵐ x ∂μ, a ≤ x)
    (n : ℕ) (i : Fin (n + 1)) : 0 < interpWeight μ (radauNode μ a n) i :=
  interpWeight_pos (radauNode_injective hμ ha n)
    (fun p hp _ ↦ by simpa only [pairing_def] using hμ.pairing_self_pos hp)
    (fun _ hq ↦ integral_eval_eq_sum_interpWeight_radauNode_mul hμ ha (by simpa using hq)) i

/-- A test polynomial of degree at most `2n + 1` with positive integral, on which the Lobatto rule
reduces to `w_j c` with `c > 0`, shows that the Lobatto weight `w_j` is positive. -/
private theorem interpWeight_lobattoNode_pos_of_sum_eq (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {n : ℕ} {j : Fin (n + 2)} (q : ℝ[X])
    (hq : q.natDegree ≤ 2 * n + 1) (hpos : 0 < ∫ x, q.eval x ∂μ) {c : ℝ} (hc : 0 < c)
    (hsum : ∑ k, interpWeight μ (lobattoNode μ a b n) k * q.eval (lobattoNode μ a b n k) =
      interpWeight μ (lobattoNode μ a b n) j * c) :
    0 < interpWeight μ (lobattoNode μ a b n) j := by
  rw [integral_eval_eq_sum_interpWeight_lobattoNode_mul hμ hab hq, hsum] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).2 hc

/-- The Lobatto weight at `a` is positive, by the test polynomial `(b − x) π_n²`. -/
private theorem interpWeight_lobattoNode_zero_pos (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) : 0 < interpWeight μ (lobattoNode μ a b n) 0 := by
  have hab' := hμ.zeros_mem_Ioo hab 1 0
  have hμab := isOrthogonalityMeasure_lobattoMeasure hμ a b
  set π := monic (lobattoMeasure μ a b) n
  have hπa : π.eval a ≠ 0 := (isOrthogonal_monic hμab.integrable_pow).eval_ne_zero_of_ae_le hμab
    (.inr ((lobattoMeasure_absolutelyContinuous μ a b).ae_le (hab.mono fun _ hx ↦ hx.1))) n
  refine interpWeight_lobattoNode_pos_of_sum_eq hμ hab ((C b - X) * (π * π))
    (natDegree_mul_le.trans ?_) ?_ (mul_pos (sub_pos.2 (hab'.1.trans hab'.2))
      (mul_self_pos.2 hπa)) ?_
  · have h1 : (C b - X).natDegree ≤ 1 := by compute_degree
    have h2 : (π * π).natDegree ≤ 2 * n := natDegree_mul_le.trans (by simp [π]; omega)
    omega
  · -- `∫ (b − x) π_n² dμ` is the squared norm of `π_n` for the Radau measure at `b`
    have h := (isOrthogonalityMeasure_radauMeasure hμ b).pairing_self_pos
      (monic_ne_zero (lobattoMeasure μ a b) n)
    rw [pairing_def, integral_radauMeasure] at h
    refine h.trans_eq (integral_congr_ae ?_)
    filter_upwards [hab] with x hx
    simp [π, abs_of_nonpos (sub_nonpos.2 hx.2)]
  · rw [sum_mul_eval_lobattoNode]
    simp [π, hμab.eval_monic_zeros]

/-- The Lobatto weight at `b` is positive, by the test polynomial `(x − a) π_n²`. -/
private theorem interpWeight_lobattoNode_last_pos (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) :
    0 < interpWeight μ (lobattoNode μ a b n) (Fin.last (n + 1)) := by
  have hab' := hμ.zeros_mem_Ioo hab 1 0
  have hμab := isOrthogonalityMeasure_lobattoMeasure hμ a b
  set π := monic (lobattoMeasure μ a b) n
  have hπb : π.eval b ≠ 0 := (isOrthogonal_monic hμab.integrable_pow).eval_ne_zero_of_ae_le hμab
    (.inl ((lobattoMeasure_absolutelyContinuous μ a b).ae_le (hab.mono fun _ hx ↦ hx.2))) n
  refine interpWeight_lobattoNode_pos_of_sum_eq hμ hab ((X - C a) * (π * π))
    (natDegree_mul_le.trans ?_) ?_ (mul_pos (sub_pos.2 (hab'.1.trans hab'.2))
      (mul_self_pos.2 hπb)) ?_
  · have h1 : (X - C a).natDegree ≤ 1 := by compute_degree
    have h2 : (π * π).natDegree ≤ 2 * n := natDegree_mul_le.trans (by simp [π]; omega)
    omega
  · -- `∫ (x − a) π_n² dμ` is the squared norm of `π_n` for the Radau measure at `a`
    have h := (isOrthogonalityMeasure_radauMeasure hμ a).pairing_self_pos
      (monic_ne_zero (lobattoMeasure μ a b) n)
    rw [pairing_radauMeasure (hab.mono fun _ hx ↦ hx.1)] at h
    simpa using h
  · rw [sum_mul_eval_lobattoNode]
    simp [π, hμab.eval_monic_zeros]

/-- The Lobatto weight at the interior node `x_i` is positive, by the test polynomial
`(x − a)(b − x) (π_n / (x − x_i))²`. -/
private theorem interpWeight_lobattoNode_succ_castSucc_pos (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) (i : Fin n) :
    0 < interpWeight μ (lobattoNode μ a b n) i.castSucc.succ := by
  have hμab := isOrthogonalityMeasure_lobattoMeasure hμ a b
  have hmem := zeros_lobattoMeasure_mem_Ioo hμ hab n i
  set z := zeros (lobattoMeasure μ a b) n i
  set ρ := monic (lobattoMeasure μ a b) n /ₘ (X - C z)
  have hρi : ρ.eval z ≠ 0 := hμab.eval_monic_divByMonic_zeros_ne_zero n i
  refine interpWeight_lobattoNode_pos_of_sum_eq hμ hab ((X - C a) * (C b - X) * (ρ * ρ))
    (natDegree_mul_le.trans ?_) ?_ (c := (z - a) * (b - z) * (ρ.eval z * ρ.eval z))
    (mul_pos (mul_pos (sub_pos.2 hmem.1) (sub_pos.2 hmem.2)) (mul_self_pos.2 hρi)) ?_
  · have h1 : ((X - C a) * (C b - X)).natDegree ≤ 2 := by compute_degree
    have h2 : (ρ * ρ).natDegree ≤ 2 * n - 2 := natDegree_mul_le.trans (by
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, natDegree_monic]
      omega)
    have := i.pos
    omega
  · -- `∫ (x − a)(b − x) ρ² dμ` is the squared norm of `ρ` for the Lobatto measure
    have h := hμab.pairing_self_pos (fun h0 : ρ = 0 ↦ hρi (by rw [h0, eval_zero]))
    rw [pairing_lobattoMeasure hab] at h
    simpa [mul_assoc] using h
  · rw [sum_mul_eval_lobattoNode, sum_eq_single i (fun k _ hki ↦ by
      simp [ρ, z, hμab.eval_monic_divByMonic_zeros_of_ne n hki]) (by simp)]
    simp [z]

/-- If `μ` is concentrated on `[a, b]`, every Lobatto weight is positive. -/
theorem interpWeight_lobattoNode_pos (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) (j : Fin (n + 2)) :
    0 < interpWeight μ (lobattoNode μ a b n) j := by
  induction j using Fin.cases with
  | zero => exact interpWeight_lobattoNode_zero_pos hμ hab n
  | succ k =>
    induction k using Fin.lastCases with
    | last => simpa [Fin.succ_last] using interpWeight_lobattoNode_last_pos hμ hab n
    | cast i => exact interpWeight_lobattoNode_succ_castSucc_pos hμ hab n i

/-! ### The headline statements -/

/-- **Well-posedness of the Radau and Lobatto rules.** For an orthogonality measure concentrated
on `[a, b]`, the Radau and Lobatto measures are orthogonality measures, the Radau and Lobatto
nodes are distinct, and the interior nodes lie in `(a, b)`. -/
theorem radau_lobatto_spec (hμ : IsOrthogonalityMeasure μ) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    IsOrthogonalityMeasure (radauMeasure μ a) ∧ IsOrthogonalityMeasure (lobattoMeasure μ a b) ∧
      ∀ n, Function.Injective (radauNode μ a n) ∧ Function.Injective (lobattoNode μ a b n) ∧
        (∀ i, zeros (radauMeasure μ a) n i ∈ Ioo a b) ∧
          ∀ i, zeros (lobattoMeasure μ a b) n i ∈ Ioo a b :=
  ⟨isOrthogonalityMeasure_radauMeasure hμ a, isOrthogonalityMeasure_lobattoMeasure hμ a b,
    fun n ↦ ⟨radauNode_injective hμ (hab.mono fun _ hx ↦ hx.1) n, lobattoNode_injective hμ hab n,
      zeros_radauMeasure_mem_Ioo hμ hab n, zeros_lobattoMeasure_mem_Ioo hμ hab n⟩⟩

/-- **The Radau rule** (Gautschi, (1.4.21) and p. 26). For an orthogonality measure concentrated
on `[a, ∞)`, the `(n + 1)`-point Radau rule is exact for every polynomial of degree at most `2n`,
and its weights are positive. -/
theorem radau_exact (hμ : IsOrthogonalityMeasure μ) (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ) :
    (∀ q : ℝ[X], q.natDegree ≤ 2 * n →
      ∫ t, q.eval t ∂μ =
        ∑ i, interpWeight μ (radauNode μ a n) i * q.eval (radauNode μ a n i)) ∧
      ∀ i, 0 < interpWeight μ (radauNode μ a n) i :=
  ⟨fun _ hq ↦ integral_eval_eq_sum_interpWeight_radauNode_mul hμ ha hq,
    interpWeight_radauNode_pos hμ ha n⟩

/-- **The Lobatto rule** (Gautschi, (1.4.22) and p. 26). For an orthogonality measure
concentrated on `[a, b]`, the `(n + 2)`-point Lobatto rule is exact for every polynomial of degree
at most `2n + 1`, and its weights are positive. -/
theorem lobatto_exact (hμ : IsOrthogonalityMeasure μ) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) :
    (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 →
      ∫ t, q.eval t ∂μ =
        ∑ i, interpWeight μ (lobattoNode μ a b n) i * q.eval (lobattoNode μ a b n i)) ∧
      ∀ i, 0 < interpWeight μ (lobattoNode μ a b n) i :=
  ⟨fun _ hq ↦ integral_eval_eq_sum_interpWeight_lobattoNode_mul hμ hab hq,
    interpWeight_lobattoNode_pos hμ hab n⟩

open Filter Topology

/-- **Convergence of Gauss–Radau quadrature.** For an orthogonality measure `μ` concentrated
on `[a, b]`, the `(n + 1)`-point Radau sums with fixed node `a` converge as `n → ∞` to the
integral of every real-valued function continuous on `[a, b]`. -/
theorem tendsto_sum_interpWeight_radauNode (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ i, interpWeight μ (radauNode μ a n) i * f (radauNode μ a n i))
      atTop (𝓝 (∫ t, f t ∂μ)) := by
  have := hμ.isFiniteMeasure
  have hRadau := radau_exact hμ (hab.mono fun _ hx ↦ hx.1)
  exact tendsto_sum_of_nonneg_of_exact (κ := fun n ↦ Fin (n + 1)) hab
    (Eventually.of_forall (radauNode_mem_Icc hμ hab))
    (Eventually.of_forall fun n i ↦ ((hRadau n).2 i).le)
    (fun p ↦ (eventually_ge_atTop p.natDegree).mono fun n hn ↦ (hRadau n).1 p (by omega)) hf

/-- **Convergence of Gauss–Lobatto quadrature.** For an orthogonality measure `μ` concentrated
on `[a, b]`, the `(n + 2)`-point Lobatto sums with fixed nodes `a` and `b` converge as `n → ∞`
to the integral of every real-valued function continuous on `[a, b]`. -/
theorem tendsto_sum_interpWeight_lobattoNode (hμ : IsOrthogonalityMeasure μ)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ i, interpWeight μ (lobattoNode μ a b n) i * f (lobattoNode μ a b n i))
      atTop (𝓝 (∫ t, f t ∂μ)) := by
  have := hμ.isFiniteMeasure
  have hLobatto := lobatto_exact hμ hab
  exact tendsto_sum_of_nonneg_of_exact (κ := fun n ↦ Fin (n + 2)) hab
    (Eventually.of_forall (lobattoNode_mem_Icc hμ hab))
    (Eventually.of_forall fun n i ↦ ((hLobatto n).2 i).le)
    (fun p ↦ (eventually_ge_atTop p.natDegree).mono fun n hn ↦ (hLobatto n).1 p (by omega)) hf

end TauCeti.OrthogonalPolynomials
