/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral

/-!
# Butcher's simplifying assumptions

Butcher's simplifying assumptions are polynomial conditions on a Butcher tableau `(A, b, c)`
which reduce the number of order conditions that have to be checked by hand, and which the
collocation methods satisfy. They are indexed from zero:

* `B(p)`: `∑ i, b i * c i ^ q = 1 / (q + 1)` for `q < p`, so the quadrature rule with nodes `c`
  and weights `b` integrates `τ ^ q` over `[0, 1]` exactly;
* `C(η)`: `∑ j, A i j * c j ^ q = c i ^ (q + 1) / (q + 1)` for every stage `i` and `q < η`, so
  the quadrature rule with nodes `c` and weights `A i` integrates `τ ^ q` over `[0, c i]`
  exactly.

`B(1)` is the consistency condition `∑ i, b i = 1`, and `C(1)` is the row-sum condition
`c i = ∑ j, A i j`. With distinct nodes, `B(s)` determines the weights and `C(s)` determines the
matrix of an `s`-stage tableau, by the invertibility of the Vandermonde matrix of the nodes.

## Main declarations

* `TauCeti.ButcherTableau.SimplifyingB`: the condition `B(p)`.
* `TauCeti.ButcherTableau.SimplifyingC`: the condition `C(η)`.

## Main results

* `TauCeti.ButcherTableau.simplifyingB_one_iff`: `B(1)` holds iff `∑ i, b i = 1`.
* `TauCeti.ButcherTableau.simplifyingC_one_iff`: `C(1)` holds iff `c i = ∑ j, A i j` for all
  `i`.
* `TauCeti.ButcherTableau.b_eq_of_simplifyingB`: two `s`-stage tableaux with the same distinct
  nodes which both satisfy `B(s)` have the same weights.
* `TauCeti.ButcherTableau.A_eq_of_simplifyingC`: two `s`-stage tableaux with the same distinct
  nodes which both satisfy `C(s)` have the same matrix.
* `TauCeti.ButcherTableau.SimplifyingB.sum_b_mul_eval`: under `B(m)` the quadrature rule of a
  tableau integrates the polynomials of degree `< m` exactly over `[0, 1]`.
* `TauCeti.ButcherTableau.SimplifyingB.of_orthogonal`: if the nodes are the roots of a polynomial
  of degree `s` orthogonal on `[0, 1]` to the polynomials of degree `< k`, then `B(s)` gives
  `B(s + k)`.
* `TauCeti.ButcherTableau.SimplifyingB.injective_c` and
  `TauCeti.ButcherTableau.SimplifyingB.b_nonneg`: under `B(2s - 1)` the nodes are distinct and the
  weights are nonnegative.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, (7.11).
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Subsection 321.
-/

public section

open Function

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- Butcher's simplifying assumption **`B(p)`**: `∑ i, b i * c i ^ q = 1 / (q + 1)` for every
`q < p`. The quadrature rule with nodes `c` and weights `b` is exact on polynomials of degree
`< p` over `[0, 1]`. -/
def SimplifyingB (p : ℕ) : Prop := ∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1)

/-- Butcher's simplifying assumption **`C(η)`**: `∑ j, A i j * c j ^ q = c i ^ (q + 1) / (q + 1)`
for every stage `i` and every `q < η`. For each `i`, the quadrature rule with nodes `c` and
weights `A i` is exact on polynomials of degree `< η` over `[0, c i]`. -/
def SimplifyingC (η : ℕ) : Prop :=
  ∀ q < η, ∀ i, ∑ j, T.A i j * T.c j ^ q = T.c i ^ (q + 1) / (q + 1)

variable {T}

theorem simplifyingB_iff {p : ℕ} :
    T.SimplifyingB p ↔ ∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1) :=
  Iff.rfl

theorem simplifyingC_iff {η : ℕ} :
    T.SimplifyingC η ↔ ∀ q < η, ∀ i, ∑ j, T.A i j * T.c j ^ q = T.c i ^ (q + 1) / (q + 1) :=
  Iff.rfl

theorem SimplifyingB.mono {p p' : ℕ} (hB : T.SimplifyingB p) (hp : p' ≤ p) :
    T.SimplifyingB p' :=
  fun q hq ↦ hB q (hq.trans_le hp)

theorem SimplifyingC.mono {η η' : ℕ} (hC : T.SimplifyingC η) (hη : η' ≤ η) :
    T.SimplifyingC η' :=
  fun q hq ↦ hC q (hq.trans_le hη)

variable (T) in
@[simp]
theorem simplifyingB_zero : T.SimplifyingB 0 := fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

variable (T) in
@[simp]
theorem simplifyingC_zero : T.SimplifyingC 0 := fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

/-- `B(1)` is the consistency condition `∑ i, b i = 1`. -/
theorem simplifyingB_one_iff : T.SimplifyingB 1 ↔ ∑ i, T.b i = 1 := by
  simp [simplifyingB_iff]

/-- `C(1)` is the row-sum condition `c i = ∑ j, A i j`. -/
theorem simplifyingC_one_iff : T.SimplifyingC 1 ↔ ∀ i, T.c i = ∑ j, T.A i j := by
  simp [simplifyingC_iff, eq_comm]

/-- With distinct nodes, `B(s)` determines the weights of an `s`-stage tableau: two tableaux with
the same injective nodes which both satisfy `B(s)` have the same weights. -/
theorem b_eq_of_simplifyingB {T' : ButcherTableau s} (hc : Injective T.c) (hcc : T.c = T'.c)
    (hB : T.SimplifyingB s) (hB' : T'.SimplifyingB s) : T.b = T'.b := by
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc fun q ↦ ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hB q q.isLt, hcc, hB' q q.isLt, sub_self]

/-- With distinct nodes, `C(s)` determines the matrix of an `s`-stage tableau: two tableaux with
the same injective nodes which both satisfy `C(s)` have the same matrix. -/
theorem A_eq_of_simplifyingC {T' : ButcherTableau s} (hc : Injective T.c) (hcc : T.c = T'.c)
    (hC : T.SimplifyingC s) (hC' : T'.SimplifyingC s) : T.A = T'.A := by
  funext i
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc fun q ↦ ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hC q q.isLt i, hcc, hC' q q.isLt i, sub_self]

section Quadrature

open Finset Polynomial

/-- Under the simplifying assumption `B(m)`, the quadrature rule of the weights `b` and the nodes
`c` integrates the polynomials of degree `< m` exactly over `[0, 1]`. -/
theorem SimplifyingB.sum_b_mul_eval {m : ℕ} (hB : T.SimplifyingB m) {p : ℝ[X]}
    (hp : p.degree < m) : ∑ i, T.b i * p.eval (T.c i) = ∫ t in (0 : ℝ)..1, p.eval t := by
  refine sum_mul_eval_eq_integral_eval (fun k hk ↦ ?_) hp
  simpa [integral_pow] using simplifyingB_iff.mp hB k hk

/-- **Orthogonality raises the order of the quadrature.** If a tableau satisfies `B(s)` and its
nodes are roots of a polynomial `P` of degree `s` which is orthogonal on `[0, 1]` to the
polynomials of degree `< k`, then it satisfies `B(s + k)`. -/
theorem SimplifyingB.of_orthogonal (hB : T.SimplifyingB s) {P : ℝ[X]} (hP : P.degree = s)
    {k : ℕ} (horth : ∀ q : ℝ[X], q.degree < k → ∫ t in (0 : ℝ)..1, q.eval t * P.eval t = 0)
    (hroot : ∀ i, P.IsRoot (T.c i)) : T.SimplifyingB (s + k) := by
  refine simplifyingB_iff.2 fun m hm ↦ ?_
  -- Divide `X ^ m` by `P`: the quotient contributes zero by orthogonality and the remainder is
  -- integrated exactly.
  have hne : P ≠ 0 := degree_ne_bot.mp (by rw [hP]; exact WithBot.natCast_ne_bot s)
  set p : ℝ[X] := X ^ m
  set q := p / P
  set r := p % P
  have hp : p.degree < (s + k : ℕ) := by
    simpa [p] using (by exact_mod_cast hm : (m : WithBot ℕ) < (s + k : ℕ))
  have hpqr : p = P * q + r := (EuclideanDomain.div_add_mod p P).symm
  have hr : r.degree < s := by simpa only [hP] using degree_mod_lt p hne
  have hq : q.degree < k := by
    rcases eq_or_ne q 0 with h | h
    · simp [h]
    have hPq : (P * q).degree < (s + k : ℕ) := by
      rw [show P * q = p - r by rw [hpqr]; ring]
      refine (degree_sub_le _ _).trans_lt (max_lt hp (hr.trans_le ?_))
      exact_mod_cast (by omega : s ≤ s + k)
    rw [degree_mul, hP, degree_eq_natDegree h] at hPq
    rw [degree_eq_natDegree h]
    norm_cast at hPq ⊢
    omega
  have hsplit : ∫ t in (0 : ℝ)..1, p.eval t =
      (∫ t in (0 : ℝ)..1, q.eval t * P.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
    have hqP : IntervalIntegrable (fun t ↦ q.eval t * P.eval t) MeasureTheory.volume 0 1 :=
      ((Polynomial.continuous q).mul (Polynomial.continuous P)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hqP ((Polynomial.continuous r).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hpqr, eval_add, eval_mul, mul_comm]
  have hexact : ∑ i, T.b i * p.eval (T.c i) = ∫ t in (0 : ℝ)..1, p.eval t := by
    rw [hsplit, horth q hq, zero_add, ← hB.sum_b_mul_eval hr]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hpqr, eval_add, eval_mul, (hroot j).eq_zero, zero_mul, zero_add]
  simpa [p, integral_pow] using hexact

/-- The nodes of a tableau satisfying `B(2s - 1)` are distinct. -/
theorem SimplifyingB.injective_c (hB : T.SimplifyingB (2 * s - 1)) : Injective T.c := by
  by_contra hinj
  set D := univ.image T.c
  have hD : D.card < s := by
    refine (card_image_le.trans_eq (card_fin s)).lt_of_ne fun h ↦ hinj ?_
    have h' : D.card = (univ : Finset (Fin s)).card := by rw [card_univ, Fintype.card_fin, h]
    exact fun i j hij ↦ card_image_iff.1 h' (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hij
  set p : ℝ[X] := ∏ d ∈ D, (X - C d) ^ 2
  have hmon : p.Monic := monic_prod_of_monic _ _ fun d _ ↦ (monic_X_sub_C d).pow 2
  have hdeg : p.degree < (2 * s - 1 : ℕ) := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_prod_of_monic _ _
      fun d _ ↦ (monic_X_sub_C d).pow 2]
    simp only [natDegree_pow, natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact_mod_cast (by omega : D.card * 2 < 2 * s - 1)
  have hzero : ∑ i, T.b i * p.eval (T.c i) = 0 := sum_eq_zero fun i _ ↦ by
    rw [eval_prod, prod_eq_zero (mem_image_of_mem T.c (mem_univ i)) (by simp), mul_zero]
  have hpos := Polynomial.integral_eval_pos hmon.ne_zero zero_lt_one fun x _ ↦ by
    rw [eval_prod]
    exact prod_nonneg fun d _ ↦ by rw [eval_pow]; positivity
  rw [← hB.sum_b_mul_eval hdeg, hzero] at hpos
  exact lt_irrefl 0 hpos

/-- Under `B(2s - 1)`, every quadrature weight is nonnegative. -/
theorem SimplifyingB.b_nonneg (hB : T.SimplifyingB (2 * s - 1)) (i : Fin s) : 0 ≤ T.b i := by
  -- The quadrature integrates `ℓ_i²`, of degree `2s - 2`, exactly.
  set ℓ := Lagrange.basis univ T.c i
  have hinj : Set.InjOn T.c (univ : Finset (Fin s)) := fun _ _ _ _ h ↦ hB.injective_c h
  have hdeg : (ℓ ^ 2).degree < (2 * s - 1 : ℕ) := by
    refine (degree_pow_le _ _).trans_lt ?_
    rw [Lagrange.degree_basis hinj (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := i.pos
    norm_cast
    omega
  have h := hB.sum_b_mul_eval hdeg
  rw [sum_eq_single i (fun j _ hji ↦ by
      simp [ℓ, eval_pow, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]) (by simp)] at h
  simp only [ℓ, eval_pow, Lagrange.eval_basis_self hinj (mem_univ i), one_pow, mul_one] at h
  rw [h]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity

end Quadrature

end ButcherTableau

end TauCeti
