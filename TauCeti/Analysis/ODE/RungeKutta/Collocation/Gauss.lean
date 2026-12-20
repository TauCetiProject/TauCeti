/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Basic
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.LinearAlgebra.Vandermonde

/-!
# The Gauss collocation methods

The `s`-stage **Gauss method** is the collocation method whose nodes are the `s` roots of the
shifted Legendre polynomial `P_s(x) = Pₛ(1 - 2x)` of degree `s`, the node polynomial
`TauCeti.gaussNodePoly s`. Since `P_s` is orthogonal on `[0, 1]` to the polynomials of degree
`< s`, its quadrature rule is exact on the polynomials of degree `< 2s`, which is the simplifying
assumption `B(2s)`.

Together with `C(s)` this makes the algebraic-stability matrix `M = BA + AᵀB - bbᵀ` vanish: for
any tableau satisfying `B(2s)` and `C(s)`,
`∑ i j, c_i^k M_ij c_j^l = 1/((l+1)(k+l+2)) + 1/((k+1)(k+l+2)) - 1/((k+1)(l+1)) = 0` for
`k, l < s`, and the Vandermonde matrix of the nodes is invertible, since `B(2s)` forces the nodes
to be distinct. The weights of the Gauss
method are `b_i = ∫₀¹ ℓ_i² ≥ 0` for the Lagrange basis polynomials `ℓ_i`, so the Gauss methods are
algebraically stable.

## Main declarations

* `TauCeti.gaussNodePoly`: the node polynomial of the Gauss methods.

## Main results

* `TauCeti.integral_eval_mul_eval_gaussNodePoly_eq_zero`: the node polynomial is orthogonal on
  `[0, 1]` to the polynomials of degree `< s`.
* `TauCeti.ButcherTableau.algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC`: a tableau
  satisfying `B(2s)` and `C(s)` has `M = 0`.
* `TauCeti.gauss_sum_collocationTableau_b_mul_eval`, `TauCeti.gauss_simplifyingB`: the Gauss
  quadrature rule is exact on the polynomials of degree `< 2s`.
* `TauCeti.gauss_algStabMatrix_eq_zero`, `TauCeti.gauss_isAlgebraicallyStable`: the Gauss methods
  have `M = 0` and are algebraically stable.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem IV.12.9, p. 184.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer,
  2006, Theorem VI.4.2, p. 192.
-/

public section

open Finset Function Polynomial

namespace TauCeti

variable {s : ℕ}

/-- The node polynomial of the `s`-stage Gauss methods: the shifted Legendre polynomial
`P_s(x) = Pₛ(1 - 2x)` of degree `s`, with real coefficients. -/
noncomputable def gaussNodePoly (s : ℕ) : ℝ[X] := (shiftedLegendre s).map (Int.castRingHom ℝ)

theorem gaussNodePoly_def (s : ℕ) :
    gaussNodePoly s = (shiftedLegendre s).map (Int.castRingHom ℝ) := (rfl)

@[simp]
theorem degree_gaussNodePoly (s : ℕ) : (gaussNodePoly s).degree = s := by
  rw [gaussNodePoly, degree_map_eq_of_injective (Int.castRingHom ℝ).injective_int,
    degree_shiftedLegendre]

@[simp]
theorem natDegree_gaussNodePoly (s : ℕ) : (gaussNodePoly s).natDegree = s :=
  natDegree_eq_of_degree_eq_some (degree_gaussNodePoly s)

theorem gaussNodePoly_ne_zero (s : ℕ) : gaussNodePoly s ≠ 0 := by
  rw [← degree_ne_bot, degree_gaussNodePoly]
  exact WithBot.natCast_ne_bot s

/-- The node polynomial of the Gauss methods is orthogonal on `[0, 1]` to every real polynomial
of degree `< s`. -/
theorem integral_eval_mul_eval_gaussNodePoly_eq_zero {q : ℝ[X]} (hq : q.degree < s) :
    ∫ t in (0 : ℝ)..1, q.eval t * (gaussNodePoly s).eval t = 0 := by
  -- Substitute `t = (1 - x) / 2` in the orthogonality of the Legendre polynomials on `[-1, 1]`.
  have hdeg : (q.comp (C (1 / 2 : ℝ) - C (1 / 2) * X)).degree < s := by
    rcases eq_or_ne q 0 with rfl | h0
    · simp
    have hL : (C (1 / 2 : ℝ) - C (1 / 2) * X).natDegree ≤ 1 := by compute_degree
    have h1 := natDegree_comp_le (p := q) (q := C (1 / 2 : ℝ) - C (1 / 2) * X)
    have h2 := (natDegree_lt_iff_degree_lt h0).2 hq
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast h1.trans_lt (by nlinarith)
  set f : ℝ → ℝ := fun t ↦ q.eval t * (gaussNodePoly s).eval t
  have h : ∫ x in (-1 : ℝ)..1, f (1 / 2 - 1 / 2 * x) = 0 := by
    rw [← integral_eval_mul_legP_eq_zero _ hdeg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f, gaussNodePoly, eval_comp, eval_sub, eval_C, eval_mul, eval_X]
    rw [show (1 - x) / 2 = 1 / 2 - 1 / 2 * x by ring]
  have hsub := intervalIntegral.integral_comp_sub_mul (a := -1) (b := 1) f
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  rw [h] at hsub
  norm_num at hsub
  exact hsub

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- Under `C(m)`, the moments of the algebraic-stability matrix with both exponents below
`m` are determined by the quadrature moments. -/
theorem SimplifyingC.sum_algStabMatrix_mul_pow_mul_pow {m k l : ℕ} (hC : T.SimplifyingC m)
    (hk : k < m) (hl : l < m) :
    ∑ i, (∑ j, T.algStabMatrix i j * T.c j ^ l) * T.c i ^ k =
      (∑ i, T.b i * T.c i ^ (k + l + 1)) / (l + 1) +
      (∑ i, T.b i * T.c i ^ (k + l + 1)) / (k + 1) -
      (∑ i, T.b i * T.c i ^ k) * ∑ j, T.b j * T.c j ^ l := by
  let F (a b : ℕ) (i j : Fin s) := T.b i * T.c i ^ a * (T.A i j * T.c j ^ b)
  have hsum (a b : ℕ) (hb : b < m) :
      ∑ i, ∑ j, F a b i j = (∑ i, T.b i * T.c i ^ (a + b + 1)) / (b + 1) := by
    simp_rw [F, ← mul_sum, simplifyingC_iff.mp hC b hb, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hentry (i j : Fin s) :
      T.algStabMatrix i j * T.c j ^ l * T.c i ^ k =
        F k l i j + F l k j i - T.b i * T.c i ^ k * (T.b j * T.c j ^ l) := by
    rw [algStabMatrix_apply]
    unfold F
    ring
  simp only [sum_mul, hentry, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ F l k j i), hsum k l hl, hsum l k hk, Nat.add_comm l k]
  simp_rw [mul_sum]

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

variable {c : Fin s → ℝ}

/-- **The Gauss quadrature rule.** For distinct roots `c` of the node polynomial of the Gauss
methods, the weights of the collocation tableau integrate the polynomials of degree `< 2s`
exactly over `[0, 1]`. -/
theorem gauss_sum_collocationTableau_b_mul_eval (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) {p : ℝ[X]} (hp : p.degree < (2 * s : ℕ)) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ t in (0 : ℝ)..1, p.eval t := by
  rw [two_mul] at hp
  exact sum_collocationTableau_b_mul_eval_of_orthogonal hc (degree_gaussNodePoly s)
    (fun _ ↦ integral_eval_mul_eval_gaussNodePoly_eq_zero) hroot hp

/-- The Gauss methods satisfy the simplifying assumption `B(2s)`. -/
theorem gauss_simplifyingB (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).SimplifyingB (2 * s) := by
  refine ButcherTableau.simplifyingB_iff.2 fun m hm ↦ ?_
  have := gauss_sum_collocationTableau_b_mul_eval hc hroot (p := X ^ m)
    (by simpa using (by exact_mod_cast hm : (m : WithBot ℕ) < (2 * s : ℕ)))
  simpa [integral_pow] using this

/-- **The Gauss methods satisfy `M = 0`.** The collocation tableau of distinct roots of the node
polynomial of the Gauss methods has the algebraic-stability matrix `M = 0`. -/
theorem gauss_algStabMatrix_eq_zero (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) : (collocationTableau c).algStabMatrix = 0 :=
  ButcherTableau.algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC
    (gauss_simplifyingB hc hroot)
    (simplifyingC_collocationTableau hc)

/-- **The Gauss methods are algebraically stable.** The collocation tableau of distinct roots of
the node polynomial of the Gauss methods has nonnegative weights `b_i = ∫₀¹ ℓ_i²` and `M = 0`. -/
theorem gauss_isAlgebraicallyStable (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).IsAlgebraicallyStable := by
  refine ⟨fun i ↦ ?_, by rw [gauss_algStabMatrix_eq_zero hc hroot]; exact .zero⟩
  -- The Gauss quadrature integrates `ℓ_i²`, of degree `2s - 2`, exactly.
  set ℓ := Lagrange.basis univ c i
  have hinj : Set.InjOn c (univ : Finset (Fin s)) := fun _ _ _ _ h ↦ hc h
  have hdeg : (ℓ ^ 2).degree < (2 * s : ℕ) := by
    refine (degree_pow_le _ _).trans_lt ?_
    rw [Lagrange.degree_basis hinj (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := i.pos
    norm_cast
    omega
  have h := gauss_sum_collocationTableau_b_mul_eval hc hroot hdeg
  rw [sum_eq_single i (fun j _ hji ↦ by
      simp [ℓ, eval_pow, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]) (by simp)] at h
  simp only [ℓ, eval_pow, Lagrange.eval_basis_self hinj (mem_univ i), one_pow, mul_one] at h
  rw [h]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity

end TauCeti
