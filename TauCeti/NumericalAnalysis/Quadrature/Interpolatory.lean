/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# Interpolatory quadrature rules for a measure

For distinct nodes `x_i`, `i ∈ ι`, and a measure `μ` on `ℝ`, the *interpolatory weights* are
`w_i = ∫ ℓ_i dμ`, where `ℓ_i` is the Lagrange basis polynomial of the node `x_i`
(`TauCeti.interpWeight`). If the moments of `μ` of order less than the number `m` of
nodes are finite, the rule `∑_i w_i f(x_i)` integrates every polynomial of degree less than `m`
exactly, and its weights are the only ones that do.

The rule can be exact in higher degree. With `ω = ∏_i (X − x_i)` the node polynomial, it is exact
for every polynomial of degree less than `m + k` iff `∫ ω s dμ = 0` for every polynomial `s` of
degree less than `k`, provided the moments of order less than `m + k` are finite (Jacobi;
Gautschi, Theorem 1.45). The Gauss rule is the case `k = m`, and the Gauss–Radau and
Gauss–Lobatto rules, which prescribe one or both endpoints as nodes, are obtained from it with
`k = m − 1` and `k = m − 2`.

## Main definitions

* `TauCeti.interpWeight μ x i`: the interpolatory weight `∫ ℓ_i dμ` of the node `x i`.

## Main results

For general rules with finite moments through the degree of exactness under consideration:

* `Polynomial.sum_mul_eval_eq_integral_eval_of_moments`: exactness on monomials of degree
  below `n` gives exactness on all polynomials of degree below `n`.
* `Polynomial.sum_mul_eval_eq_integral_eval_of_orthogonal`: if in addition the nodes are roots
  of a polynomial of degree `n` orthogonal to the polynomials of degree below `k`, the rule is
  exact on every polynomial of degree below `n + k`.
* `Polynomial.injOn_of_sum_mul_pow_eq_integral_pow`,
  `Polynomial.pos_of_sum_mul_pow_eq_integral_pow`: a rule with `m` nodes exact in degree
  `< 2m - 1` has distinct nodes and positive weights if every nonzero polynomial of degree
  `< m` has positive square integral.

For interpolatory rules at distinct nodes:

* `TauCeti.integral_eval_eq_sum_interpWeight_mul`: the interpolatory rule is exact on polynomials
  of degree less than the number of nodes.
* `TauCeti.interpWeight_eq_of_forall_integral_eq_sum`: the interpolatory weights are the only
  weights with this exactness.
* `TauCeti.interpWeight_pos`: the interpolatory weights are positive when the rule is exact in
  degree `2(m − 1)` and `∫ p² dμ > 0` for nonzero polynomials `p` of degree less than `m`.
* `TauCeti.forall_integral_eval_eq_sum_interpWeight_mul_iff`: the rule is exact on polynomials of
  degree less than `m + k` iff the node polynomial is orthogonal to the polynomials of degree less
  than `k`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.4.1, Theorem 1.45, p. 22.
-/

public section

noncomputable section

open MeasureTheory Polynomial Finset

namespace Polynomial

open TauCeti

/-- For a measure with finite moments below order `n`, exactness on monomials of degree
below `n` implies exactness on all polynomials of degree below `n`. -/
theorem sum_mul_eval_eq_integral_eval_of_moments {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {n : ℕ} {μ : Measure ℝ} (hint : ∀ j < n, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (h : ∀ q < n, ∑ i ∈ S, w i * v i ^ q = ∫ x, x ^ q ∂μ) {p : ℝ[X]}
    (hp : p.degree < n) : ∑ i ∈ S, w i * p.eval (v i) = ∫ x, p.eval x ∂μ := by
  have hd (j) (hj : j ∈ p.support) : j < n := by
    exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hp
  rw [integral_eval_eq_sum_support (g := fun t ↦ t) (q := p) (fun j hj ↦ hint j (hd j hj))]
  simp_rw [eval_eq_sum, sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← h j (hd j hj), Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- **Orthogonality raises the order of a quadrature rule.** Suppose that the rule with nodes `v i`
and weights `w i`, `i ∈ S`, integrates the monomials `x ^ q`, `q < n`, exactly for a
measure `μ` with finite moments of order `< n + k`, and that its nodes are roots of a polynomial
`P` of degree `n` orthogonal to the polynomials of degree `< k`. Then it integrates every polynomial
of degree `< n + k` exactly. -/
theorem sum_mul_eval_eq_integral_eval_of_orthogonal {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {n k : ℕ} {μ : Measure ℝ}
    (hint : ∀ j < n + k, Integrable (fun t : ℝ ↦ t ^ j) μ)
    {P : ℝ[X]} (hP : P.degree = n)
    (hroot : ∀ i ∈ S, P.IsRoot (v i))
    (horth : ∀ q : ℝ[X], q.degree < k → ∫ x, q.eval x * P.eval x ∂μ = 0)
    (h : ∀ q < n, ∑ i ∈ S, w i * v i ^ q = ∫ x, x ^ q ∂μ) {p : ℝ[X]}
    (hp : p.degree < (n + k : ℕ)) : ∑ i ∈ S, w i * p.eval (v i) = ∫ x, p.eval x ∂μ := by
  -- Divide `p` by `P`: the quotient contributes zero by orthogonality and the remainder is
  -- integrated exactly.
  have hne : P ≠ 0 := degree_ne_bot.mp (by rw [hP]; exact WithBot.natCast_ne_bot n)
  set q := p / P
  set r := p % P
  have hpqr : p = P * q + r := (EuclideanDomain.div_add_mod p P).symm
  have hr : r.degree < n := by simpa only [hP] using degree_mod_lt p hne
  have hr' : r.degree < (n + k : ℕ) := hr.trans_le (by exact_mod_cast n.le_add_right k)
  have hPq : (P * q).degree < (n + k : ℕ) := by
    rw [show P * q = p - r from eq_sub_of_add_eq hpqr.symm]
    exact (degree_sub_le _ _).trans_lt (max_lt hp hr')
  have hq : q.degree < k := by
    rcases eq_or_ne q 0 with h | h
    · simp [h]
    rw [degree_mul, hP, degree_eq_natDegree h] at hPq
    rw [degree_eq_natDegree h]
    norm_cast at hPq ⊢
    omega
  have hsplit : ∫ x, p.eval x ∂μ =
      (∫ x, q.eval x * P.eval x ∂μ) + ∫ x, r.eval x ∂μ := by
    rw [hpqr, ← integral_add _ (integrable_eval_of_degree_lt (g := fun t ↦ t) hint hr')]
    · simp only [eval_add, eval_mul, mul_comm]
    · simpa only [eval_mul, mul_comm] using
        integrable_eval_of_degree_lt (g := fun t ↦ t) hint hPq
  rw [hsplit, horth q hq, zero_add, ← sum_mul_eval_eq_integral_eval_of_moments
    (fun j hj ↦ hint j (by omega)) h hr]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hpqr, eval_add, eval_mul, (hroot i hi).eq_zero, zero_mul, zero_add]

private theorem weight_pos_of_sum_mul_eval_mul_self_pos {ι : Type*} {S : Finset ι}
    {w v : ι → ℝ} (hinj : Set.InjOn v S)
    (h : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S →
      0 < ∑ j ∈ S, w j * (p.eval (v j) * p.eval (v j))) {i : ι} (hi : i ∈ S) :
    0 < w i := by
  classical
  have hc := card_pos.2 ⟨i, hi⟩
  have hsum := h _ (Lagrange.basis_ne_zero hinj hi)
    (by rw [Lagrange.natDegree_basis hinj hi]; omega)
  rw [sum_eq_single_of_mem i hi fun j hj hji ↦ by
    simp [Lagrange.eval_basis_of_ne hji.symm hj],
    Lagrange.eval_basis_self hinj hi, mul_one, mul_one] at hsum
  exact hsum

private theorem sum_mul_eval_mul_self_pos {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {μ : Measure ℝ} (hint : ∀ j < 2 * #S - 1, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x, x ^ q ∂μ)
    {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree < #S) :
    0 < ∑ i ∈ S, w i * (p.eval (v i) * p.eval (v i)) := by
  have hdeg : (p * p).degree < (2 * #S - 1 : ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_mul hp hp]
    exact_mod_cast (by omega : p.natDegree + p.natDegree < 2 * #S - 1)
  have heq := sum_mul_eval_eq_integral_eval_of_moments hint h hdeg
  simp only [eval_mul] at heq
  exact heq.symm ▸ hpos p hp hd

/-- A quadrature rule exact in degree `< 2 #S - 1` has distinct nodes if every nonzero
polynomial of degree `< #S` has positive square integral against `μ`. -/
theorem injOn_of_sum_mul_pow_eq_integral_pow {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {μ : Measure ℝ} (hint : ∀ j < 2 * #S - 1, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x, x ^ q ∂μ) :
    Set.InjOn v S := by
  by_contra hinj
  set D := S.image v
  have hD : #D < #S := card_image_le.lt_of_ne fun h ↦ hinj (card_image_iff.1 h)
  -- The nodal polynomial on the distinct nodes vanishes at every quadrature node.
  have hsum := sum_mul_eval_mul_self_pos hint hpos h (p := Lagrange.nodal D id)
    Lagrange.nodal_ne_zero (by rw [Lagrange.natDegree_nodal]; exact hD)
  apply hsum.ne
  symm
  refine sum_eq_zero fun i hi ↦ ?_
  have hz : (Lagrange.nodal D id).eval (v i) = 0 :=
    Lagrange.eval_nodal_at_node (v := id) (mem_image_of_mem v hi)
  rw [hz, zero_mul, mul_zero]

/-- A quadrature rule exact in degree `< 2 #S - 1` has positive weights if every nonzero
polynomial of degree `< #S` has positive square integral against `μ`. -/
theorem pos_of_sum_mul_pow_eq_integral_pow {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {μ : Measure ℝ} (hint : ∀ j < 2 * #S - 1, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x, x ^ q ∂μ)
    {i : ι} (hi : i ∈ S) : 0 < w i :=
  weight_pos_of_sum_mul_eval_mul_self_pos
    (injOn_of_sum_mul_pow_eq_integral_pow hint hpos h)
    (fun _ ↦ sum_mul_eval_mul_self_pos hint hpos h) hi

end Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interpolatory weight of the node `x i` for the measure `μ`: the integral `∫ ℓ_i dμ` of the
Lagrange basis polynomial `ℓ_i` of `x i` among the nodes `x`. -/
def interpWeight (μ : Measure ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∫ t, (Lagrange.basis univ x i).eval t ∂μ

/-- The defining formula of `TauCeti.interpWeight`. -/
theorem interpWeight_def (μ : Measure ℝ) (x : ι → ℝ) (i : ι) :
    interpWeight μ x i = ∫ t, (Lagrange.basis univ x i).eval t ∂μ :=
  (rfl)

variable {μ : Measure ℝ} {x : ι → ℝ}

/-- The interpolatory weights are the only weights of a rule at distinct nodes that integrates
every polynomial of degree less than the number of nodes exactly. -/
theorem interpWeight_eq_of_forall_integral_eq_sum (hx : Function.Injective x) {w : ι → ℝ}
    (hw : ∀ q : ℝ[X], q.natDegree < Fintype.card ι →
      ∫ t, q.eval t ∂μ = ∑ j, w j * q.eval (x j)) (i : ι) :
    interpWeight μ x i = w i := by
  have hdeg : (Lagrange.basis univ x i).natDegree < Fintype.card ι := by
    rw [Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ]
    have := Fintype.card_pos_iff.2 ⟨i⟩
    omega
  rw [interpWeight_def, hw _ hdeg, sum_eq_single i
    (fun j _ hji ↦ by rw [Lagrange.eval_basis_of_ne hji.symm (mem_univ j), mul_zero])
    (by simp), Lagrange.eval_basis_self hx.injOn (mem_univ i), mul_one]

omit [DecidableEq ι] in
/-- The degree form of `TauCeti.integral_eval_eq_sum_interpWeight_mul`, which also covers `q = 0`
for an empty set of nodes. -/
private theorem integral_eval_eq_sum_interpWeight_mul_of_degree_lt [DecidableEq ι]
    (hint : ∀ j < Fintype.card ι, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hx : Function.Injective x) {q : ℝ[X]} (hq : q.degree < Fintype.card ι) :
    ∫ t, q.eval t ∂μ = ∑ i, interpWeight μ x i * q.eval (x i) := by
  have hie (i : ι) : Integrable (fun t ↦ (Lagrange.basis univ x i).eval t) μ :=
    integrable_eval_of_degree_lt (g := fun t ↦ t) hint <| degree_le_natDegree.trans_lt <| by
      rw [Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ]
      exact_mod_cast Nat.sub_lt (Fintype.card_pos_iff.2 ⟨i⟩) one_pos
  rw [← card_univ] at hq
  conv_lhs => rw [Lagrange.eq_interpolate hx.injOn hq]
  simp_rw [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [integral_finsetSum _ fun i _ ↦ (hie i).const_mul _]
  simp_rw [integral_const_mul, interpWeight_def, mul_comm]

/-- **Exactness of interpolatory quadrature.** For distinct nodes and a measure whose moments of
order less than the number of nodes are finite, the interpolatory rule integrates every polynomial
of degree less than the number of nodes exactly. -/
theorem integral_eval_eq_sum_interpWeight_mul
    (hint : ∀ j < Fintype.card ι, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hx : Function.Injective x) {q : ℝ[X]} (hq : q.natDegree < Fintype.card ι) :
    ∫ t, q.eval t ∂μ = ∑ i, interpWeight μ x i * q.eval (x i) :=
  integral_eval_eq_sum_interpWeight_mul_of_degree_lt hint hx
    (degree_le_natDegree.trans_lt (by exact_mod_cast hq))

/-- **Positivity of interpolatory weights.** If `∫ p² dμ > 0` for every nonzero polynomial `p` of
degree less than the number `m` of nodes, and the interpolatory rule at distinct nodes is exact
for every polynomial of degree at most `2(m − 1)`, then all of its weights are positive. -/
theorem interpWeight_pos (hx : Function.Injective x)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < Fintype.card ι →
      0 < ∫ t, p.eval t * p.eval t ∂μ)
    (hex : ∀ q : ℝ[X], q.natDegree ≤ 2 * (Fintype.card ι - 1) →
      ∫ t, q.eval t ∂μ = ∑ j, interpWeight μ x j * q.eval (x j)) (i : ι) :
    0 < interpWeight μ x i := by
  refine Polynomial.weight_pos_of_sum_mul_eval_mul_self_pos hx.injOn ?_ (mem_univ i)
  intro p hp hd
  rw [card_univ] at hd
  have h := hex (p * p) (natDegree_mul_le.trans (by omega))
  simp only [eval_mul] at h
  rw [← h]
  exact hpos p hp hd

/-- **Jacobi's theorem on interpolatory quadrature** (Gautschi, Theorem 1.45). For `m` distinct
nodes with node polynomial `ω = ∏_i (X − x_i)` and a measure whose moments of order less than
`m + k` are finite, the interpolatory rule integrates every polynomial of degree less than `m + k`
exactly iff `∫ ω s dμ = 0` for every polynomial `s` of degree less than `k`. -/
theorem forall_integral_eval_eq_sum_interpWeight_mul_iff (k : ℕ)
    (hint : ∀ j < Fintype.card ι + k, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hx : Function.Injective x) :
    (∀ q : ℝ[X], q.natDegree < Fintype.card ι + k →
      ∫ t, q.eval t ∂μ = ∑ i, interpWeight μ x i * q.eval (x i)) ↔
      ∀ s : ℝ[X], s.natDegree < k →
        ∫ t, (Lagrange.nodal univ x).eval t * s.eval t ∂μ = 0 := by
  set ω := Lagrange.nodal univ x
  have hω : ω.natDegree = Fintype.card ι := by rw [Lagrange.natDegree_nodal, card_univ]
  have hnode (i : ι) : ω.eval (x i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  refine ⟨fun h s hs ↦ ?_, fun h q hq ↦ ?_⟩
  · -- the rule vanishes on `ω s`, which has degree less than `m + k`
    by_cases hs0 : s = 0
    · simp [hs0]
    have hdeg : (ω * s).natDegree < Fintype.card ι + k := by
      rw [natDegree_mul Lagrange.nodal_ne_zero hs0, hω]
      omega
    simpa [hnode] using h _ hdeg
  · symm
    refine sum_mul_eval_eq_integral_eval_of_orthogonal hint
      (P := ω) (by rw [Lagrange.degree_nodal, card_univ])
      (fun i _ ↦ hnode i) ?_ ?_ (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
    · intro s hs
      by_cases hs0 : s = 0
      · simp [hs0]
      rw [degree_eq_natDegree hs0] at hs
      simpa only [mul_comm] using h s (by exact_mod_cast hs)
    · intro j hj
      simpa using (integral_eval_eq_sum_interpWeight_mul (q := X ^ j)
        (fun l hl ↦ hint l (by omega)) hx (by simpa using hj)).symm

end TauCeti
