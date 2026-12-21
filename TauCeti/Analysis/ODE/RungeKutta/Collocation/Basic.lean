/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
public import TauCeti.Analysis.ODE.RungeKutta.SimplifyingAssumptions
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Collocation tableaux

Given nodes `c : Fin s → ℝ`, the collocation method looks for a polynomial `u` of degree at most
`s` with `u (t₀) = y₀` whose derivative agrees with the field at the points `t₀ + c i * h`. It is
the Runge–Kutta method of the **collocation tableau** of the nodes, whose entries integrate the
Lagrange basis polynomials `ℓ_j` of the nodes:

  `A i j = ∫ τ in 0..c i, ℓ_j τ`, `b j = ∫ τ in 0..1, ℓ_j τ`, with the nodes `c`.

For distinct nodes, the rows of `A` and the weights `b` are interpolatory quadrature rules on
`[0, c i]` and on `[0, 1]`, exact on polynomials of degree `< s`. In terms of Butcher's
simplifying assumptions, the collocation tableau satisfies `B(s)` and `C(s)`, and in particular
the row-sum condition `c i = ∑ j, A i j`. Conversely `B(s)` and `C(s)` determine the weights and
the matrix of an `s`-stage tableau with distinct nodes, so a tableau with distinct nodes which
satisfies `B(s)` is the collocation tableau of its nodes exactly when it satisfies `C(s)`.

## Main declarations

* `TauCeti.collocationTableau`: the collocation tableau of the nodes `c`.

## Main results

* `TauCeti.sum_collocationTableau_A_mul_eval` and `TauCeti.sum_collocationTableau_b_mul_eval`:
  for distinct nodes, the rows of `A` and the weights `b` integrate the polynomials of degree
  `< s` exactly over `[0, c i]` and `[0, 1]`.
* `TauCeti.simplifyingB_collocationTableau`, `TauCeti.simplifyingC_collocationTableau` and
  `TauCeti.eq_sum_collocationTableau_A`: for distinct nodes, the collocation tableau satisfies
  `B(s)`, `C(s)` and `c i = ∑ j, A i j`.
* `TauCeti.ButcherTableau.eq_collocationTableau_iff`: a tableau with distinct nodes satisfying
  `B(s)` is the collocation tableau of its nodes iff it satisfies `C(s)`.

* `TauCeti.ButcherTableau.SimplifyingB.sum_b_mul_eval`: under `B(m)` the quadrature rule of a
  tableau integrates the polynomials of degree `< m` exactly over `[0, 1]`;
  `TauCeti.ButcherTableau.SimplifyingB.injective_c`: under `B(2s - 1)` the nodes are distinct.
* `TauCeti.sum_collocationTableau_b_mul_eval_of_orthogonal`: orthogonality of the node
  polynomial extends exactness to higher degrees.
* `TauCeti.ButcherTableau.SimplifyingB.b_nonneg`: under `B(2s - 1)` the weights are nonnegative.
* `TauCeti.ButcherTableau.algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC`: a tableau
  satisfying `B(2s)` and `C(s)` has `M = 0`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Theorem II.7.7 with (7.16), and Theorem II.7.8.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer,
  2006, Theorem II.1.4.
-/

public section

open Finset Function Polynomial

namespace TauCeti

variable {s : ℕ}

/-- The **collocation tableau** of the nodes `c`: `A i j = ∫ τ in 0..c i, ℓ_j τ` and
`b j = ∫ τ in 0..1, ℓ_j τ`, where `ℓ_j` is the Lagrange basis polynomial of the nodes `c` at
`c j`, and the nodes are `c`. -/
noncomputable def collocationTableau (c : Fin s → ℝ) : ButcherTableau s where
  A i j := ∫ τ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval τ
  b j := ∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c j).eval τ
  c := c

theorem collocationTableau_A (c : Fin s → ℝ) (i j : Fin s) :
    (collocationTableau c).A i j = ∫ τ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval τ :=
  (rfl)

theorem collocationTableau_b (c : Fin s → ℝ) (j : Fin s) :
    (collocationTableau c).b j = ∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c j).eval τ :=
  (rfl)

@[simp]
theorem collocationTableau_c (c : Fin s → ℝ) : (collocationTableau c).c = c :=
  (rfl)

variable {c : Fin s → ℝ}

/-- For distinct nodes, the row `A i` of the collocation tableau is a quadrature rule on
`[0, c i]` that is exact on the polynomials of degree `< s`. -/
theorem sum_collocationTableau_A_mul_eval (hc : Injective c) {p : ℝ[X]} (hp : p.degree < s)
    (i : Fin s) :
    ∑ j, (collocationTableau c).A i j * p.eval (c j) = ∫ τ in (0 : ℝ)..c i, p.eval τ := by
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (s := Finset.univ) (fun _ _ _ _ h ↦ hc h)
    (by simpa using hp)]
  simp_rw [collocationTableau_A, mul_comm]

/-- For distinct nodes, the weights `b` of the collocation tableau are a quadrature rule on
`[0, 1]` that is exact on the polynomials of degree `< s`. -/
theorem sum_collocationTableau_b_mul_eval (hc : Injective c) {p : ℝ[X]} (hp : p.degree < s) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ τ in (0 : ℝ)..1, p.eval τ := by
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (s := Finset.univ) (fun _ _ _ _ h ↦ hc h)
    (by simpa using hp)]
  simp_rw [collocationTableau_b, mul_comm]

/-- If the degree-`s` node polynomial is orthogonal on `[0, 1]` to polynomials of degree
`< k`, collocation quadrature is exact on polynomials of degree `< s + k`. -/
theorem sum_collocationTableau_b_mul_eval_of_orthogonal (hc : Injective c) {P : ℝ[X]}
    (hP : P.degree = s) {k : ℕ}
    (horth : ∀ q : ℝ[X], q.degree < k → ∫ t in (0 : ℝ)..1, q.eval t * P.eval t = 0)
    (hroot : ∀ i, P.IsRoot (c i)) {p : ℝ[X]} (hp : p.degree < (s + k : ℕ)) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ t in (0 : ℝ)..1, p.eval t := by
  -- The quotient contributes zero by orthogonality and the remainder is integrated exactly.
  have hne : P ≠ 0 := degree_ne_bot.mp (by rw [hP]; exact WithBot.natCast_ne_bot s)
  set q := p / P
  set r := p % P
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
  have hint (f g : ℝ[X]) : IntervalIntegrable (fun t ↦ f.eval t * g.eval t) MeasureTheory.volume
      0 1 := ((Polynomial.continuous f).mul (Polynomial.continuous g)).intervalIntegrable _ _
  calc ∑ j, (collocationTableau c).b j * p.eval (c j)
      = ∑ j, (collocationTableau c).b j * r.eval (c j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [hpqr, eval_add, eval_mul, (hroot j).eq_zero, zero_mul, zero_add]
    _ = ∫ t in (0 : ℝ)..1, r.eval t := sum_collocationTableau_b_mul_eval hc hr
    _ = ∫ t in (0 : ℝ)..1, p.eval t := by
        have h0 := horth q hq
        have hsplit : ∫ t in (0 : ℝ)..1, p.eval t =
            (∫ t in (0 : ℝ)..1, q.eval t * P.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
          rw [← intervalIntegral.integral_add (hint q P)
            ((Polynomial.continuous r).intervalIntegrable _ _)]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hpqr, eval_add, eval_mul, mul_comm]
        rw [hsplit, h0, zero_add]

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- Under the simplifying assumption `B(m)`, the quadrature rule of the weights `b` and the nodes
`c` integrates the polynomials of degree `< m` exactly over `[0, 1]`. -/
theorem SimplifyingB.sum_b_mul_eval {m : ℕ} (hB : T.SimplifyingB m) {p : ℝ[X]}
    (hp : p.degree < m) : ∑ i, T.b i * p.eval (T.c i) = ∫ t in (0 : ℝ)..1, p.eval t := by
  refine sum_mul_eval_eq_integral_eval (fun k hk ↦ ?_) hp
  simpa [integral_pow] using simplifyingB_iff.mp hB k hk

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

end ButcherTableau

/-- For distinct nodes, the collocation tableau satisfies the simplifying assumption `B(s)`. -/
theorem simplifyingB_collocationTableau (hc : Injective c) :
    (collocationTableau c).SimplifyingB s := by
  refine ButcherTableau.simplifyingB_iff.2 fun q hq ↦ ?_
  have := sum_collocationTableau_b_mul_eval hc (p := X ^ q) (by simpa using hq)
  simpa [integral_pow] using this

/-- For distinct nodes, the collocation tableau satisfies the simplifying assumption `C(s)`. -/
theorem simplifyingC_collocationTableau (hc : Injective c) :
    (collocationTableau c).SimplifyingC s := by
  refine ButcherTableau.simplifyingC_iff.2 fun q hq i ↦ ?_
  have := sum_collocationTableau_A_mul_eval hc (p := X ^ q) (by simpa using hq) i
  simpa [integral_pow] using this

/-- For distinct nodes, the collocation tableau satisfies the row-sum condition
`c i = ∑ j, A i j`. -/
theorem eq_sum_collocationTableau_A (hc : Injective c) (i : Fin s) :
    c i = ∑ j, (collocationTableau c).A i j := by
  simpa using ButcherTableau.simplifyingC_one_iff.1
    ((simplifyingC_collocationTableau hc).mono i.pos) i

/-- A tableau with distinct nodes satisfying `B(s)` is the collocation tableau of its nodes if and
only if it satisfies `C(s)`. -/
theorem ButcherTableau.eq_collocationTableau_iff (T : ButcherTableau s) (hc : Injective T.c)
    (hB : T.SimplifyingB s) : T = collocationTableau T.c ↔ T.SimplifyingC s := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · rw [h]
    exact simplifyingC_collocationTableau hc
  · ext1
    · exact A_eq_of_simplifyingC hc rfl hC (simplifyingC_collocationTableau hc)
    · exact b_eq_of_simplifyingB hc rfl hB (simplifyingB_collocationTableau hc)
    · rfl

end TauCeti
