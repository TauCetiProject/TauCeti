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
method are `b_i = ∫₀¹ ℓ_i² > 0` for the Lagrange basis polynomials `ℓ_i`, so the Gauss methods are
algebraically stable.

## Main declarations

* `TauCeti.gaussNodePoly`: the node polynomial of the Gauss methods.

## Main results

* `TauCeti.integral_eval_mul_eval_gaussNodePoly_eq_zero`: the node polynomial is orthogonal on
  `[0, 1]` to the polynomials of degree `< s`.
* `TauCeti.gauss_sum_collocationTableau_b_mul_eval`, `TauCeti.gauss_simplifyingB`: the Gauss
  quadrature rule is exact on the polynomials of degree `< 2s`.
* `TauCeti.ButcherTableau.SimplifyingB.isRoot_gaussNodePoly`: the nodes of a tableau with `B(2 s)`
  are roots of the node polynomial of the Gauss methods.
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
  simpa only [gaussNodePoly_def] using integral_eval_mul_shiftedLegendre_eq_zero q hq

variable {c : Fin s → ℝ}

/-- The Gauss methods satisfy the simplifying assumption `B(2s)`. -/
theorem gauss_simplifyingB (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).SimplifyingB (2 * s) := by
  rw [two_mul]
  exact (simplifyingB_collocationTableau hc).of_orthogonal (degree_gaussNodePoly s)
    (fun _ ↦ integral_eval_mul_eval_gaussNodePoly_eq_zero) (by simpa using hroot)

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- The nodes of an `s`-stage tableau that satisfies the quadrature conditions `B(2 s)` are roots of
the node polynomial of the Gauss methods. -/
theorem SimplifyingB.isRoot_gaussNodePoly (hB : T.SimplifyingB (2 * s)) (i : Fin s) :
    (gaussNodePoly s).IsRoot (T.c i) := by
  have hB' : T.SimplifyingB (2 * s - 1) := hB.mono (Nat.sub_le _ _)
  have hinj : Set.InjOn T.c (univ : Finset (Fin s)) := hB'.injective_c.injOn
  -- Integrate the product with the Lagrange basis polynomial of the node `c i`.
  have hdeg : (Lagrange.basis univ T.c i).degree < s := by
    rw [Lagrange.degree_basis hinj (mem_univ i), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_lt i.pos one_pos
  have h := hB.sum_b_mul_eval (p := Lagrange.basis univ T.c i * gaussNodePoly s) (by
    rw [degree_mul, degree_gaussNodePoly, two_mul, Nat.cast_add]
    exact WithBot.add_lt_add_right (WithBot.natCast_ne_bot s) hdeg)
  simp only [eval_mul] at h
  rw [integral_eval_mul_eval_gaussNodePoly_eq_zero hdeg, sum_eq_single i
    (fun j _ hj ↦ by rw [Lagrange.eval_basis_of_ne hj.symm (mem_univ j), zero_mul, mul_zero])
    (fun hi ↦ absurd (mem_univ i) hi), Lagrange.eval_basis_self hinj (mem_univ i), one_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (hB'.b_pos i).ne'

end ButcherTableau

/-- **The Gauss quadrature rule.** For distinct roots `c` of the node polynomial of the Gauss
methods, the weights of the collocation tableau integrate the polynomials of degree `< 2s`
exactly over `[0, 1]`. -/
theorem gauss_sum_collocationTableau_b_mul_eval (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) {p : ℝ[X]} (hp : p.degree < (2 * s : ℕ)) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ t in (0 : ℝ)..1, p.eval t := by
  simpa using (gauss_simplifyingB hc hroot).sum_b_mul_eval hp

/-- **The Gauss methods satisfy `M = 0`.** The collocation tableau of distinct roots of the node
polynomial of the Gauss methods has the algebraic-stability matrix `M = 0`. -/
theorem gauss_algStabMatrix_eq_zero (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) : (collocationTableau c).algStabMatrix = 0 :=
  ButcherTableau.algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC
    (gauss_simplifyingB hc hroot)
    (simplifyingC_collocationTableau hc)

/-- **The Gauss methods are algebraically stable.** The collocation tableau of distinct roots of
the node polynomial of the Gauss methods has nonnegative weights and a positive
semidefinite algebraic-stability matrix. -/
theorem gauss_isAlgebraicallyStable (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).IsAlgebraicallyStable := by
  refine ⟨fun i ↦ ((gauss_simplifyingB hc hroot).mono (Nat.sub_le _ 1)).b_pos i |>.le, ?_⟩
  rw [gauss_algStabMatrix_eq_zero hc hroot]
  exact .zero

end TauCeti
