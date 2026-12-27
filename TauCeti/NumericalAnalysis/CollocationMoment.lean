/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Analysis.Polynomial.Integral

/-!
# Orthogonality integrals of collocation parameters

For collocation parameters `c₁, …, cₘ` the orthogonality integrals are
`J(ν) = ∫₀¹ s^ν ∏ᵢ (s - cᵢ) ds`, `ν = 0, 1, …`. The number `κ` of leading moments that vanish
governs the superconvergence of collocation methods for Volterra integral equations at the mesh
points. If `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and `κ ≤ m - 1` when `1` is one of the
parameters: the degree-`m` polynomial `p = ∏ᵢ (X - cᵢ)` is orthogonal on `[0, 1]` to every
polynomial of degree `< κ`, so it cannot be orthogonal to itself, and if `p = (X - 1) q` it cannot
be orthogonal to `q`, since `(s - 1) q(s)² ≤ 0` on `[0, 1]`. The parameters need not be distinct
or lie in `[0, 1]`.

## Main definitions

* `TauCeti.collocationMoment c ν`: the integral `J(ν)`.

## Main results

* `TauCeti.collocationMoment_order_le`: if `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and
  `κ ≤ m - 1` when `1` is a collocation parameter.
* `TauCeti.quadrature_order_le`: an `m`-point quadrature rule that is exact on the monomials of
  degree `< p` over `[0, 1]` has `p ≤ 2 m`.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, (2.2.42) and Theorem 2.2.6, p. 98.
* J. C. Butcher, *B-Series: Algebraic Analysis of Numerical Methods*, Springer, 2021,
  Section 5.6, p. 202.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The orthogonality integrals `J(ν) = ∫₀¹ s^ν ∏ᵢ (s - cᵢ) ds` of collocation parameters
`c : Fin m → ℝ`. -/
noncomputable def collocationMoment {m : ℕ} (c : Fin m → ℝ) (ν : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ ν * ∏ i, (s - c i)

/-- The defining formula of `TauCeti.collocationMoment`. -/
theorem collocationMoment_def {m : ℕ} (c : Fin m → ℝ) (ν : ℕ) :
    collocationMoment c ν = ∫ s in (0 : ℝ)..1, s ^ ν * ∏ i, (s - c i) :=
  (rfl)

/-- **How many collocation moments vanish.** If `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and
`κ ≤ m - 1` when `1` is a collocation parameter. -/
theorem collocationMoment_order_le {m : ℕ} (c : Fin m → ℝ) {κ : ℕ}
    (hJ : ∀ ν < κ, collocationMoment c ν = 0) : κ ≤ m ∧ (1 ∈ Set.range c → κ ≤ m - 1) := by
  classical
  have horth : ∀ q : ℝ[X], q.natDegree < κ →
      ∫ s in (0 : ℝ)..1, (q * ∏ i, (X - C (c i))).eval s = 0 := fun q hq => by
    have h := Polynomial.integral_mul_eval_eq_zero_of_moments (m := κ) (μ := MeasureTheory.volume)
      (p := q) (u := fun s ↦ ∏ i, (s - c i))
      (by apply Continuous.intervalIntegrable; fun_prop) (fun i hi ↦ by
        simpa [collocationMoment_def, mul_comm] using hJ i hi)
      (Polynomial.mem_degreeLT.2 (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hq)))
    simpa [eval_prod, mul_comm] using h
  have hp : (∏ i, (X - C (c i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i)
  constructor
  · by_contra! h
    have hpos := integral_eval_pos (mul_ne_zero hp.ne_zero hp.ne_zero) zero_lt_one
      fun x _ => by rw [eval_mul]; exact mul_self_nonneg _
    rw [horth _ (by rwa [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin])]
      at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨j, hj⟩
    by_contra! h
    set q := ∏ i ∈ univ.erase j, (X - C (c i))
    have hq : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i)
    have hpq : ∏ i, (X - C (c i)) = (X - C 1) * q := by
      rw [← hj]
      exact (mul_prod_erase _ _ (mem_univ j)).symm
    have hqdeg : q.natDegree < κ := by
      rwa [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ j), card_univ,
        Fintype.card_fin]
    have hpos := integral_eval_pos (p := -(q * ((X - C 1) * q)))
      (neg_ne_zero.mpr (mul_ne_zero hq.ne_zero (mul_ne_zero (X_sub_C_ne_zero 1) hq.ne_zero)))
      zero_lt_one fun x hx => by
        simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C]
        nlinarith [hx.2, mul_self_nonneg (q.eval x)]
    simp only [eval_neg, intervalIntegral.integral_neg] at hpos
    rw [← hpq, horth q hqdeg, neg_zero] at hpos
    exact lt_irrefl _ hpos

/-- **The degree bound for quadrature rules.** If an `m`-point rule with weights `b` and nodes `c`
integrates the monomials `x ^ q`, `q < p`, exactly over `[0, 1]`, then `p ≤ 2 m`. The nodes need
not be distinct and the weights need not be positive. -/
theorem quadrature_order_le {m p : ℕ} {b c : Fin m → ℝ}
    (h : ∀ q < p, ∑ i, b i * c i ^ q = 1 / (q + 1)) : p ≤ 2 * m := by
  by_contra! hp
  -- For `ν ≤ m` the rule integrates `x ^ ν ∏ i, (x - c i)` exactly, so this integral vanishes.
  refine absurd (collocationMoment_order_le c (κ := m + 1) fun ν hν ↦ ?_).1 (by simp)
  have hdeg : (X ^ ν * Lagrange.nodal univ c).degree < (p : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, Lagrange.degree_nodal, card_fin]
    exact_mod_cast (by omega : ν + m < p)
  have hexact := sum_mul_eval_eq_integral_eval (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (s := univ) (w := b) (v := c) (fun q hq ↦ by simpa using h q hq) hdeg
  rw [sum_eq_zero fun i hi ↦ by simp [Lagrange.eval_nodal_at_node hi]] at hexact
  simpa [collocationMoment_def, Lagrange.eval_nodal] using hexact.symm

end TauCeti
