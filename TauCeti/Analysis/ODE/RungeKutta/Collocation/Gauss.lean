/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Basic
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral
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
method are `b_i = ∫₀¹ ℓ_i² ≥ 0` for the Lagrange basis polynomials `ℓ_i`, so the Gauss methods are
algebraically stable.

## Main declarations

* `TauCeti.gaussNodePoly`: the node polynomial of the Gauss methods.

## Main results

* `TauCeti.integral_eval_mul_eval_gaussNodePoly_eq_zero`: the node polynomial is orthogonal on
  `[0, 1]` to the polynomials of degree `< s`.
* `TauCeti.ButcherTableau.SimplifyingB.sum_b_mul_eval`: under `B(m)` the quadrature rule of a
  tableau integrates the polynomials of degree `< m` exactly over `[0, 1]`;
  `TauCeti.ButcherTableau.SimplifyingB.injective_c`: under `B(2s)` the nodes are distinct.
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

@[simp]
theorem degree_gaussNodePoly (s : ℕ) : (gaussNodePoly s).degree = s := by
  rw [gaussNodePoly, degree_map_eq_of_injective (Int.castRingHom ℝ).injective_int,
    degree_shiftedLegendre]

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

/-- Under the simplifying assumption `B(m)`, the quadrature rule of the weights `b` and the nodes
`c` integrates the polynomials of degree `< m` exactly over `[0, 1]`. -/
theorem SimplifyingB.sum_b_mul_eval {m : ℕ} (hB : T.SimplifyingB m) {p : ℝ[X]}
    (hp : p.degree < m) : ∑ i, T.b i * p.eval (T.c i) = ∫ t in (0 : ℝ)..1, p.eval t := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  have hn : p.natDegree < m := (natDegree_lt_iff_degree_lt h0).2 hp
  simp only [eval_eq_sum_range' hn, mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    ((continuous_pow k).const_mul (p.coeff k)).intervalIntegrable (μ := MeasureTheory.volume) 0 1,
    sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := ButcherTableau.simplifyingB_iff.1 hB k (mem_range.1 hk)
  simp_rw [intervalIntegral.integral_const_mul, integral_pow, mul_left_comm (T.b _), ← mul_sum,
    hk']
  simp

/-- The nodes of a tableau satisfying the simplifying assumption `B(2s)` are distinct: for
repeated nodes, the square of the polynomial vanishing at the nodes would have degree `< 2s`, a
positive integral over `[0, 1]`, and a vanishing quadrature sum. -/
theorem SimplifyingB.injective_c (hB : T.SimplifyingB (2 * s)) : Injective T.c := by
  by_contra hinj
  set D := univ.image T.c
  have hD : D.card < s := by
    refine (card_image_le.trans_eq (card_fin s)).lt_of_ne fun h ↦ hinj ?_
    have h' : D.card = (univ : Finset (Fin s)).card := by rw [card_univ, Fintype.card_fin, h]
    exact fun i j hij ↦ card_image_iff.1 h' (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) hij
  set p : ℝ[X] := ∏ d ∈ D, (X - C d) ^ 2
  have hmon : p.Monic := monic_prod_of_monic _ _ fun d _ ↦ (monic_X_sub_C d).pow 2
  have hdeg : p.degree < (2 * s : ℕ) := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_prod_of_monic _ _
      fun d _ ↦ (monic_X_sub_C d).pow 2]
    simp only [natDegree_pow, natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact_mod_cast (by omega : D.card * 2 < 2 * s)
  have hzero : ∑ i, T.b i * p.eval (T.c i) = 0 := sum_eq_zero fun i _ ↦ by
    rw [eval_prod, prod_eq_zero (mem_image_of_mem T.c (mem_univ i)) (by simp), mul_zero]
  have hpos := Polynomial.integral_eval_pos hmon.ne_zero zero_lt_one fun x _ ↦ by
    rw [eval_prod]
    exact prod_nonneg fun d _ ↦ by rw [eval_pow]; positivity
  rw [← hB.sum_b_mul_eval hdeg, hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **`B(2s)` and `C(s)` give `M = 0`.** A tableau satisfying the simplifying assumptions `B(2s)`
and `C(s)` has the algebraic-stability matrix `M = BA + AᵀB - bbᵀ = 0`. -/
theorem algStabMatrix_eq_zero_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.algStabMatrix = 0 := by
  have hc := hB.injective_c
  -- The moments `∑ i j, c_i^k M_ij c_j^l` with `k, l < s` vanish.
  have hmom (k l : Fin s) :
      ∑ i, (∑ j, T.algStabMatrix i j * T.c j ^ (l : ℕ)) * T.c i ^ (k : ℕ) = 0 := by
    have hrow (i : Fin s) (m : Fin s) :
        ∑ j, T.A i j * T.c j ^ (m : ℕ) = T.c i ^ ((m : ℕ) + 1) / ((m : ℕ) + 1) :=
      ButcherTableau.simplifyingC_iff.1 hC m m.isLt i
    have hb (m : ℕ) (hm : m < 2 * s) : ∑ i, T.b i * T.c i ^ m = 1 / (m + 1) :=
      ButcherTableau.simplifyingB_iff.1 hB m hm
    have hkl : (k : ℕ) + l + 1 < 2 * s := by omega
    calc ∑ i, (∑ j, T.algStabMatrix i j * T.c j ^ (l : ℕ)) * T.c i ^ (k : ℕ)
        = (∑ i, T.b i * T.c i ^ ((k : ℕ) + l + 1)) / ((l : ℕ) + 1) +
            (∑ j, T.b j * T.c j ^ ((k : ℕ) + l + 1)) / ((k : ℕ) + 1) -
            (∑ i, T.b i * T.c i ^ (k : ℕ)) * ∑ j, T.b j * T.c j ^ (l : ℕ) := by
          simp only [algStabMatrix_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
            sum_mul, sum_div, mul_sum]
          congr 1
          · congr 1
            · refine sum_congr rfl fun i _ ↦ ?_
              rw [show T.b i * T.c i ^ ((k : ℕ) + l + 1) / ((l : ℕ) + 1) =
                T.b i * T.c i ^ (k : ℕ) * (T.c i ^ ((l : ℕ) + 1) / ((l : ℕ) + 1)) by ring,
                ← hrow i l, mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              ring
            · rw [sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [show T.b j * T.c j ^ ((k : ℕ) + l + 1) / ((k : ℕ) + 1) =
                T.b j * T.c j ^ (l : ℕ) * (T.c j ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) by ring,
                ← hrow j k, mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              ring
          · rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
            ring
      _ = 0 := by
          rw [hb _ hkl, hb _ (by omega), hb _ (by omega)]
          push_cast
          field_simp
          ring
  ext i j
  -- Two applications of the invertibility of the Vandermonde matrix of the nodes.
  have hrow (l : Fin s) : (fun i ↦ ∑ j, T.algStabMatrix i j * T.c j ^ (l : ℕ)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc (hmom · l)
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc (v := T.algStabMatrix i)
    fun l ↦ congr_fun (hrow l) i
  exact congr_fun this j

end ButcherTableau

variable {c : Fin s → ℝ}

/-- **The Gauss quadrature rule.** For distinct roots `c` of the node polynomial of the Gauss
methods, the weights of the collocation tableau integrate the polynomials of degree `< 2s`
exactly over `[0, 1]`. -/
theorem gauss_sum_collocationTableau_b_mul_eval (hc : Injective c)
    (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) {p : ℝ[X]} (hp : p.degree < (2 * s : ℕ)) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ t in (0 : ℝ)..1, p.eval t := by
  -- Divide `p` by the node polynomial: `p = P q + r` with `q` and `r` of degree `< s`.
  set P := gaussNodePoly s
  set q := p / P
  set r := p % P
  have hpqr : p = P * q + r := (EuclideanDomain.div_add_mod p P).symm
  have hr : r.degree < s := by simpa using degree_mod_lt p (gaussNodePoly_ne_zero s)
  have hq : q.degree < s := by
    rcases eq_or_ne q 0 with h | h
    · simp [h]
    have hPq : (P * q).degree < (2 * s : ℕ) := by
      rw [show P * q = p - r by rw [hpqr]; ring]
      refine (degree_sub_le _ _).trans_lt (max_lt hp (hr.trans_le ?_))
      exact_mod_cast (by omega : s ≤ 2 * s)
    rw [degree_mul, degree_gaussNodePoly, degree_eq_natDegree h] at hPq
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
        have h0 := integral_eval_mul_eval_gaussNodePoly_eq_zero hq
        have hsplit : ∫ t in (0 : ℝ)..1, p.eval t =
            (∫ t in (0 : ℝ)..1, q.eval t * P.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
          rw [← intervalIntegral.integral_add (hint q P)
            ((Polynomial.continuous r).intervalIntegrable _ _)]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hpqr, eval_add, eval_mul, mul_comm]
        rw [hsplit, h0, zero_add]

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
