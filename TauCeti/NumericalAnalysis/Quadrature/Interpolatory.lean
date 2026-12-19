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

/-- A polynomial of degree less than `N` is integrable for a measure whose moments of order less
than `N` are finite. -/
private theorem integrable_eval_of_degree_lt {N : ℕ}
    (hint : ∀ j < N, Integrable (fun t : ℝ ↦ t ^ j) μ) {p : ℝ[X]} (hp : p.degree < N) :
    Integrable (fun t ↦ p.eval t) μ :=
  integrable_eval_of_forall_mem_support (g := id) fun j hj ↦
    hint j (by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hp)

omit [DecidableEq ι] in
/-- The degree form of `TauCeti.integral_eval_eq_sum_interpWeight_mul`, which also covers `q = 0`
for an empty set of nodes. -/
private theorem integral_eval_eq_sum_interpWeight_mul_of_degree_lt [DecidableEq ι]
    (hint : ∀ j < Fintype.card ι, Integrable (fun t : ℝ ↦ t ^ j) μ)
    (hx : Function.Injective x) {q : ℝ[X]} (hq : q.degree < Fintype.card ι) :
    ∫ t, q.eval t ∂μ = ∑ i, interpWeight μ x i * q.eval (x i) := by
  have hie (i : ι) : Integrable (fun t ↦ (Lagrange.basis univ x i).eval t) μ :=
    integrable_eval_of_degree_lt hint <| degree_le_natDegree.trans_lt <| by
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
  -- the rule applied to `ℓ_i²` returns the weight of `x i`
  set ℓ := Lagrange.basis univ x i
  have hℓ : ℓ.natDegree = Fintype.card ι - 1 := by
    rw [Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ]
  have hm := Fintype.card_pos_iff.2 ⟨i⟩
  have h := hex (ℓ * ℓ) (natDegree_mul_le.trans (by omega))
  rw [sum_eq_single i (fun j _ hji ↦ by
      rw [eval_mul, Lagrange.eval_basis_of_ne hji.symm (mem_univ j), zero_mul, mul_zero])
    (by simp), eval_mul, Lagrange.eval_basis_self hx.injOn (mem_univ i), mul_one, mul_one] at h
  rw [← h]
  simpa only [eval_mul] using hpos ℓ (Lagrange.basis_ne_zero hx.injOn (mem_univ i)) (by omega)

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
  · -- divide `q` by `ω`: the remainder is integrated exactly and the quotient has degree `< k`
    have hdiv : ∫ t, ω.eval t * (q /ₘ ω).eval t ∂μ = 0 := by
      by_cases hq0 : q /ₘ ω = 0
      · simp [hq0]
      refine h _ ?_
      rw [natDegree_divByMonic _ Lagrange.nodal_monic, hω]
      have : Fintype.card ι ≤ q.natDegree := hω ▸ natDegree_le_natDegree
        (not_lt.1 <| (divByMonic_eq_zero_iff Lagrange.nodal_monic).not.1 hq0)
      omega
    have hdeg : (q %ₘ ω).degree < Fintype.card ι :=
      (degree_modByMonic_lt _ Lagrange.nodal_monic).trans_eq (by
        rw [Lagrange.degree_nodal, card_univ])
    have hrem := integral_eval_eq_sum_interpWeight_mul_of_degree_lt
      (fun j hj ↦ hint j (by omega)) hx hdeg
    have hval (i : ι) : q.eval (x i) = (q %ₘ ω).eval (x i) := by
      conv_lhs => rw [← modByMonic_add_div q ω]
      rw [eval_add, eval_mul, hnode, zero_mul, add_zero]
    conv_lhs => rw [← modByMonic_add_div q ω]
    simp_rw [eval_add, eval_mul]
    have hq' : q.degree < ↑(Fintype.card ι + k) :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hq)
    have hrem' : (q %ₘ ω).degree < ↑(Fintype.card ι + k) :=
      hdeg.trans_le (by exact_mod_cast Nat.le_add_right _ _)
    have hdiv' : (ω * (q /ₘ ω)).degree < ↑(Fintype.card ι + k) := by
      rw [eq_sub_of_add_eq' (modByMonic_add_div q ω)]
      exact (degree_sub_le _ _).trans_lt (max_lt hq' hrem')
    rw [integral_add (integrable_eval_of_degree_lt hint hrem')
      (by simpa using integrable_eval_of_degree_lt hint hdiv'), hdiv, add_zero, hrem]
    simp_rw [hval]

end TauCeti
