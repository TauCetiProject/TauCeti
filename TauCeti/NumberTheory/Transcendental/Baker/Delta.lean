/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Polynomial.Majorant
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.MvPolynomial.ProdXSubC
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.RingTheory.Binomial

/-!
# Baker's binomial polynomials

For `k : ℕ`, Baker's binomial polynomial is

`Δ(X; k) = (X + 1) (X + 2) ⋯ (X + k) / k!`,

so that `Δ(n; k) = (n + k choose k)` at natural numbers `n`. In the language of binomial rings this
is the multiset coefficient `Ring.multichoose (X + 1 : ℚ[X]) k`, which is how it is written here;
its Pascal recursion is `Ring.multichoose_succ_succ`, and its translates and values follow from
`Ring.map_multichoose`. In the method of linear forms in logarithms, archimedean as well as
`p`-adic, the auxiliary functions are built from the divided derivatives

`Δ(x; k, l, m) = (1 / m!) (d / dx) ^ m (Δ(x; k) ^ l)`,

which are written here as `(hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x`. The
estimates on such an auxiliary function at integral points use two bounds for these numbers: a
denominator bound and a size bound.

* **Denominators.** If `L` is an integer divisible by each of `1, …, k`, for instance
  `L = lcm(1, …, k)`, then `L ^ m Δ(x; k, l, m)` is an integer for every integer `x`. The
  polynomial form of this is that `Δ(a + L X; k)` has integral coefficients for every integer
  `a`. For `a = 0` it is the product of the integral linear polynomials `1 + (L / j) X`, and the
  Pascal recursion `Δ(X + 1; k + 1) = Δ(X; k + 1) + Δ(X + 1; k)` moves `a` up and down. The
  Taylor expansion of `Δ(X; k) ^ l` at `x`, rescaled by `L`, has the numbers `L ^ m Δ(x; k, l, m)`
  as coefficients.
* **Size.** If `x` is rational with `|x| ≤ n`, then `|Δ(x; k, l, m)| ≤ 2 ^ (l (n + k + 1))`,
  because the coefficient length of `Δ(X + x; k)` is at most `(n + k + 1 choose k)`. Yu's sharper
  bound `|Δ(z; k, l, m)| ≤ (e (|z| + k) / k) ^ (k l)` holds at every real or complex `z`: the Taylor
  expansion of `Δ(z + Y; k)` is majorized coefficientwise by `(Y + |z| + k) ^ k / k!`, and
  Stirling's formula bounds the resulting binomial coefficients. For a product of values at
  points `z j` with `|z j| ≤ A` and orders `τ j` with `∑ j, τ j ≤ T`, the weighted
  arithmetic-geometric mean inequality gives `∏ j, |Δ(z j; τ j)| ≤ e ^ T (1 + n A / T) ^ T`, where
  `n` is the number of factors. These two bounds control the integer coefficients of the
  auxiliary function in Yu's `p`-adic method.

Read at a single prime `p`, the denominator bound with `L = lcm(1, …, k)` says that
`v_p(Δ(x; k, l, m)) ≥ -m v_p(lcm(1, …, k))` for every integer `x`.

## Main results

* `TauCeti.degree_multichoose_X_add_one`: `Δ(X; k)` has degree `k`.
* `TauCeti.multichoose_X_add_one_ne_zero`: Baker's binomial polynomials are nonzero.
* `TauCeti.factorial_mul_multichoose_X_add_one`: `k! Δ(X; k)` is the rising factorial
  `(X + 1) ⋯ (X + k)`.
* `TauCeti.multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts`: `Δ(a + L X; k)` has integral
  coefficients.
* `TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`: Baker's
  denominator bound, `L ^ m Δ(x; k, l, m) ∈ ℤ` for integral `x`.
* `TauCeti.lcm_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`: its classical
  form, with `L = lcm(1, …, k)`.
* `TauCeti.factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`:
  at a rational `x` with `d x ∈ ℤ`, `k! ^ l d ^ (k l) Δ(x; k, l, m) ∈ ℤ`.
* `TauCeti.pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast`: the
  denominator bound for `Δ(q X; k)` over a field of characteristic zero, at points `x` with
  `q x` integral.
* `TauCeti.eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast`: its case `m = 0`,
  `Δ(q x; k) ∈ ℤ`.
* `TauCeti.bakerDeltaSequence`: for `q ≠ 0`, the polynomials `Δ(q X; k)` over a field of
  characteristic zero form a polynomial sequence.
* `TauCeti.eval_prod_aeval_X_bakerDeltaSequence` and
  `TauCeti.prod_aeval_X_bakerDeltaSequence_mem_restrictTotalDegree`: the values and the total
  degree of the products `∏ i, Δ(q X i; τ i)` in separate variables.
* `TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`: the transfer of vanishing
  from the system `∑_l d_l ∏ i, Δ(w_{l i}; τ i)` to the system with the extra factors
  `(∑ i, w_{l i} ℓ i) ^ v`, since the products `∏ i, Δ(X i; τ i)` span the polynomials of
  bounded total degree.
* `TauCeti.norm_sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_le`: its approximate form in an
  ultrametric seminormed ring with `‖1‖ = 1`: if `‖∑_l d_l ∏ i, Δ(w_{l i}; τ i)‖ ≤ ε` for
  `∑ i, τ i ≤ N` and `‖ℓ i‖ ≤ ϑ`, the system with the factors `(∑ i, w_{l i} ℓ i) ^ v` is bounded
  by `ϑ ^ v ε` for `∑ i, τ i + v ≤ N`.
* `TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_eq_zero_of_mul_add`: the vanishing of
  `∑_l d_l ∏ i, Δ(a w_{l i} + c i; τ i)` for all `∑ i, τ i ≤ N`, with `a ≠ 0`, implies that of
  `∑_l d_l ∏ i, Δ(w_{l i}; τ i)`.
* `TauCeti.sum_filter_eq_zero_of_forall_sum_algebraMap_prod_aeval_multichoose_mul_eq_zero`: if
  `∑_l d_l ∏ i, Δ(w_{l i}; τ i)` vanishes for all `∑ i, τ i ≤ N` and the points `w_l` lie in a box
  `∏ i, A i` with `∑ i, (#(A i) - 1) ≤ N`, then the coefficients `d_l` sharing one point `w_l`
  sum to zero.
* `TauCeti.l1Norm_taylor_multichoose_X_add_one_le`: the coefficient length of `Δ(X + x; k)` is
  at most `(n + k + 1 choose k)` when `|x| ≤ n`.
* `TauCeti.abs_eval_hasseDeriv_multichoose_X_add_one_pow_le`: the size bound.
* `TauCeti.abs_eval_hasseDeriv_multichoose_X_add_one_pow_comp_C_mul_X_le`: the size bound for
  `Δ(q X; k)`, at points `x` with `|q x| ≤ n`.
* `abs_sum_eval_iterate_derivative_mul_eval_hasseDeriv_multichoose_X_add_one_comp_C_mul_X_le`
  (in `TauCeti`): a bound on a differential operator `P(d/dX)` applied to `Δ(q X; τ)`, with
  rational rescaling and evaluation parameters.
* `TauCeti.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le`: Yu's size bound
  `|Δ(z; k, l, m)| ≤ (e (|z| + k) / k) ^ (k l)` at real or complex `z` (Yu, Lemma 1.6, (1.11)).
* `TauCeti.norm_aeval_multichoose_X_add_one_le`: its case `|Δ(z; k)| ≤ e ^ k (1 + A / k) ^ k`
  for `|z| ≤ A`.
* `TauCeti.prod_norm_aeval_multichoose_X_add_one_le`: Yu's product bound
  `∏ j, |Δ(z j; τ j)| ≤ e ^ T (1 + n A / T) ^ T` (Yu, Lemma 1.7).

## References

* A. Baker, *A sharpening of the bounds for linear forms in logarithms*, Acta Arith. **21**
  (1972), 117–129.
* Kunrui Yu, *Linear forms in p-adic logarithms II*, Compositio Math. **74** (1990), 15–113, §1,
  Lemmas 1.6 and 1.7.
* Kunrui Yu, *Linear forms in p-adic logarithms*, Acta Arith. **53** (1989), 107–186, Lemmas 2.3
  and 2.4.
* J. H. Loxton, M. Mignotte, A. J. van der Poorten and M. Waldschmidt, *A lower bound for linear
  forms in the logarithms of algebraic numbers*, C. R. Math. Rep. Acad. Sci. Canada **11** (1987),
  119–124.
-/

public section

open Polynomial Finset
open scoped Nat

namespace TauCeti

/-- The product recursion: `Δ(X; k + 1) = Δ(X; k) (X / (k + 1) + 1)`, the case `r = X + 1` of
`TauCeti.Ring.add_one_nsmul_multichoose_add_one`. -/
private theorem multichoose_X_add_one_succ (k : ℕ) :
    Ring.multichoose (X + 1 : ℚ[X]) (k + 1) =
      Ring.multichoose (X + 1 : ℚ[X]) k * (C ((k + 1 : ℚ)⁻¹) * X + 1) := by
  have h : C ((k + 1 : ℚ)⁻¹) * ((k : ℚ[X]) + 1) = 1 := by
    simpa using congrArg C (inv_mul_cancel₀ (by positivity : (k + 1 : ℚ) ≠ 0))
  rw [← nsmul_right_inj k.succ_ne_zero, TauCeti.Ring.add_one_nsmul_multichoose_add_one,
    nsmul_eq_mul]
  push_cast
  linear_combination -(Ring.multichoose (X + 1 : ℚ[X]) k * X) * h

/-- Baker's binomial polynomial `Δ(X; k)` has degree `k`. -/
@[simp]
theorem degree_multichoose_X_add_one (k : ℕ) :
    (Ring.multichoose (X + 1 : ℚ[X]) k).degree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_X_add_one_succ, degree_mul, ih, ← C_1,
      degree_linear (inv_ne_zero (by positivity))]
    norm_cast

/-- Baker's binomial polynomials are nonzero. -/
theorem multichoose_X_add_one_ne_zero (k : ℕ) : Ring.multichoose (X + 1 : ℚ[X]) k ≠ 0 :=
  fun h ↦ by simpa [h] using degree_multichoose_X_add_one k

/-- Baker's binomial polynomial `Δ(X; k)` has natural degree `k`. -/
@[simp]
theorem natDegree_multichoose_X_add_one (k : ℕ) :
    (Ring.multichoose (X + 1 : ℚ[X]) k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_multichoose_X_add_one k)

/-- `k! Δ(X; k)` is the rising factorial `(X + 1) (X + 2) ⋯ (X + k)`, a monic polynomial with
integer coefficients. -/
theorem factorial_mul_multichoose_X_add_one (k : ℕ) :
    (k ! : ℚ[X]) * Ring.multichoose (X + 1 : ℚ[X]) k = (ascPochhammer ℚ k).comp (X + 1) := by
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval, ← ascPochhammer_map (C : ℚ →+* ℚ[X]), eval_map, comp]

/-- Composition with `q` is the binomial-ring specialisation `X ↦ q`: `Δ(q; n)` is
`Ring.multichoose (q + 1) n`. -/
private theorem multichoose_X_add_one_comp (q : ℚ[X]) (n : ℕ) :
    (Ring.multichoose (X + 1 : ℚ[X]) n).comp q = Ring.multichoose (q + 1) n := by
  simpa using Ring.map_multichoose (compRingHom q) (X + 1) n

/-- `Δ(L X; k)` has integral coefficients when each of `1, …, k` divides `L`: it is the product of
the integral linear polynomials `1 + (L / j) X` for `1 ≤ j ≤ k`. -/
private theorem multichoose_X_add_one_comp_C_mul_X_mem_lifts {k : ℕ} {L : ℤ}
    (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) :
    (Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (L : ℚ) * X) ∈
      lifts (Int.castRingHom ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := hL (k + 1) (by simp)
    have hlin : (C ((k + 1 : ℚ)⁻¹) * X + 1).comp (C (L : ℚ) * X) =
        C (Int.castRingHom ℚ c) * X + 1 := by
      have hc' : C ((k + 1 : ℚ)⁻¹) * (L : ℚ[X]) = c := by
        simpa using congrArg C (show (k + 1 : ℚ)⁻¹ * L = c by rw [hc]; push_cast; field_simp)
      simp [← mul_assoc, hc']
    rw [multichoose_X_add_one_succ, mul_comp, hlin]
    refine mul_mem (ih fun j hj => hL j ?_) (add_mem (mul_mem (C_mem_lifts _ c) (X_mem_lifts _))
      (one_mem _))
    simp only [Finset.mem_Icc] at hj ⊢
    omega

/-- **Integer translates of Baker's binomial polynomial.** If each of `1, …, k` divides the
integer `L`, then `Δ(a + L X; k)` has integral coefficients for every integer `a`. -/
theorem multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts {k : ℕ} {L : ℤ}
    (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (a : ℤ) :
    (Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (a : ℚ) + C (L : ℚ) * X) ∈
      lifts (Int.castRingHom ℚ) := by
  rw [lifts_iff_liftsRing]
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have ih' : ∀ a : ℤ,
        (Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (a : ℚ) + C (L : ℚ) * X) ∈
          liftsRing (Int.castRingHom ℚ) := ih fun j hj => hL j (by
      simp only [Finset.mem_Icc] at hj ⊢
      omega)
    -- The Pascal recursion `Ring.multichoose_succ_succ` evaluated along `a + L X`.
    have hP : ∀ a : ℤ, (Ring.multichoose (X + 1 : ℚ[X]) (k + 1)).comp
        (C ((a + 1 : ℤ) : ℚ) + C (L : ℚ) * X) =
          (Ring.multichoose (X + 1 : ℚ[X]) (k + 1)).comp (C (a : ℚ) + C (L : ℚ) * X) +
            (Ring.multichoose (X + 1 : ℚ[X]) k).comp
              (C ((a + 1 : ℤ) : ℚ) + C (L : ℚ) * X) := by
      intro a
      convert Ring.multichoose_succ_succ (C (a : ℚ) + C (L : ℚ) * X + 1) k using 2 <;>
        simp only [multichoose_X_add_one_comp, Int.cast_add, Int.cast_one, map_add, map_one] <;>
        congr 1 <;> ring
    induction a using Int.induction_on with
    | zero => simpa [← lifts_iff_liftsRing] using multichoose_X_add_one_comp_C_mul_X_mem_lifts hL
    | succ n hn =>
      rw [hP]
      exact add_mem hn (ih' _)
    | pred n hn =>
      have h := hP (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [eq_sub_of_add_eq h.symm]
      exact sub_mem hn (ih' _)

/-- **Baker's denominator bound.** If each of `1, …, k` divides the integer `L`, then for every
integer `x` and all `l, m`,

`L ^ m Δ(x; k, l, m) = L ^ m (1 / m!) (d / dx) ^ m (Δ(x; k) ^ l)`

is an integer. -/
theorem pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast {k : ℕ} {L : ℤ}
    (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (l m : ℕ) (x : ℤ) :
    (L : ℚ) ^ m * (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval (x : ℚ) ∈
      Set.range (Int.cast : ℤ → ℚ) :=
  pow_mul_eval_hasseDeriv_mem_range_intCast_of_comp_mem_lifts
    (by rw [pow_comp]; exact pow_mem (multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts hL x) l) m

/-- **Baker's denominator bound**, classical form: for every integer `x` and all `l, m`,
`lcm(1, …, k) ^ m Δ(x; k, l, m)` is an integer. -/
theorem lcm_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
    (k l m : ℕ) (x : ℤ) :
    (((Finset.Icc 1 k).lcm id : ℕ) : ℚ) ^ m *
        (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval (x : ℚ) ∈
      Set.range (Int.cast : ℤ → ℚ) := by
  simpa using pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
    (L := ((Finset.Icc 1 k).lcm id : ℕ)) (fun j hj => Int.natCast_dvd_natCast.mpr
      (Finset.dvd_lcm (f := id) hj)) l m x

/-- **Baker's denominator bound at rational points.** If `d x` is an integer for a natural number
`d`, then for all `k, l, m`, the number `k! ^ l d ^ (k l) Δ(x; k, l, m)` is an integer, where
`Δ(x; k, l, m)` is the value at `x` of the `m`-th Hasse derivative of `Δ(X; k) ^ l`. The factor
`k! ^ l` clears the denominators of the coefficients, and `d ^ (k l)` those of the powers of `x`
up to the degree `k l` of `Δ(X; k) ^ l`. -/
theorem factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
    (k l m : ℕ) {d : ℕ} {x : ℚ} (hx : (d : ℚ) * x ∈ Set.range (Int.cast : ℤ → ℚ)) :
    (k ! : ℚ) ^ l * (d : ℚ) ^ (k * l) *
        (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x ∈
      Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨n, hn⟩ := hx
  -- `k! ^ l Δ(X; k) ^ l` is the image of the integer polynomial `Q`.
  set Q : ℤ[X] := ((ascPochhammer ℤ k).comp (X + 1)) ^ l
  have hQ : Q.map (Int.castRingHom ℚ) =
      C ((k ! : ℚ) ^ l) * Ring.multichoose (X + 1 : ℚ[X]) k ^ l := by
    rw [C_pow, ← mul_pow, show C (k ! : ℚ) = (k ! : ℚ[X]) by simp,
      factorial_mul_multichoose_X_add_one]
    simp [Q, Polynomial.map_pow, Polynomial.map_comp, ascPochhammer_map]
  set R := hasseDeriv m Q
  have hR : R.natDegree ≤ k * l := by
    refine (natDegree_hasseDeriv_le Q m).trans (Nat.sub_le _ _ |>.trans ?_)
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left l ?_).trans_eq (mul_comm l k))
    refine natDegree_comp_le.trans ?_
    simp [ascPochhammer_natDegree]
  have hRx : (k ! : ℚ) ^ l * (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x =
      eval₂ (Int.castRingHom ℚ) x R := by
    rw [← eval_map, ← hasseDeriv_map, hQ, ← smul_eq_C_mul, LinearMap.map_smul, eval_smul,
      smul_eq_mul]
  -- Clearing the denominator of `x` in `R(x)` with `scaleRoots`.
  have hscale : ((eval n (scaleRoots R d) : ℤ) : ℚ) =
      (d : ℚ) ^ R.natDegree * eval₂ (Int.castRingHom ℚ) x R := by
    simpa [← hn, eval₂_at_intCast] using
      scaleRoots_eval₂_mul (p := R) (Int.castRingHom ℚ) x (d : ℤ)
  refine ⟨(d : ℤ) ^ (k * l - R.natDegree) * eval n (scaleRoots R d), ?_⟩
  rw [mul_comm ((k ! : ℚ) ^ l), mul_assoc, hRx, Int.cast_mul, hscale, ← mul_assoc]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel hR]

/-- **Baker's denominator bound at points of a scaled lattice.** Let `K` be a field of
characteristic zero, `q` an integer and `x ∈ K` with `q x` an integer, and let `L` be an integer
divisible by each of `1, …, k`. Then for every `m`,

`L ^ m (1 / m!) (d / dx) ^ m Δ(q x; k)`

is an integer. Here `Δ(q X; k)` is mapped to `K[X]` and differentiated in `X`. For `q = 1` and
`x` integral this is the case `l = 1` of
`TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`. -/
theorem pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast
    {K : Type*} [Field K] [CharZero K] {k : ℕ} {L : ℤ}
    (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (q : ℤ) {x : K}
    (hx : (q : K) * x ∈ Set.range (Int.cast : ℤ → K)) (m : ℕ) :
    (L : K) ^ m * (hasseDeriv m (((Ring.multichoose (X + 1 : ℚ[X]) k).comp
      (C (q : ℚ) * X)).map (algebraMap ℚ K))).eval x ∈ Set.range (Int.cast : ℤ → K) := by
  obtain ⟨a, ha⟩ := hx
  -- The Taylor expansion of `Δ(q X; k)` at `x` is `Δ(a + q X; k)`, with `a = q x`.
  have htaylor : taylor x (((Ring.multichoose (X + 1 : ℚ[X]) k).comp
      (C (q : ℚ) * X)).map (algebraMap ℚ K)) =
      ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (a : ℚ) + C (q : ℚ) * X)).map
        (algebraMap ℚ K) := by
    rw [taylor_apply, Polynomial.map_comp, Polynomial.map_comp, comp_assoc]
    congr 1
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      mul_comp, C_comp, X_comp]
    rw [mul_add, ← C_mul, map_intCast (algebraMap ℚ K), map_intCast (algebraMap ℚ K), ha, add_comm]
  -- Rescaling `X` by `L` makes the coefficients integral.
  have hL' : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ q * L := fun j hj ↦ (hL j hj).mul_left q
  have h := multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts hL' a
  have e : (Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (a : ℚ) + C ((q * L : ℤ) : ℚ) * X) =
      ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (a : ℚ) + C (q : ℚ) * X)).comp
        (C (L : ℚ) * X) := by
    rw [comp_assoc]
    congr 1
    simp only [add_comp, C_comp, mul_comp, X_comp, Int.cast_mul, C_mul]
    ring
  rw [e, lifts_iff_coeff_lifts] at h
  obtain ⟨z, hz⟩ := h m
  rw [comp_C_mul_X_coeff, eq_intCast] at hz
  refine ⟨z, ?_⟩
  rw [← taylor_coeff, htaylor, coeff_map, ← map_intCast (algebraMap ℚ K) L, ← map_pow, ← map_mul,
    mul_comm, ← hz, map_intCast]

/-- **Integer values of Baker's binomial polynomial at points of a scaled lattice.** Let `K` be a
field of characteristic zero, `q` an integer and `x ∈ K` with `q x` an integer. Then `Δ(q x; k)`
is an integer. -/
theorem eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast {K : Type*} [Field K]
    [CharZero K] (k : ℕ) (q : ℤ) {x : K} (hx : (q : K) * x ∈ Set.range (Int.cast : ℤ → K)) :
    (((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (q : ℚ) * X)).map (algebraMap ℚ K)).eval x ∈
      Set.range (Int.cast : ℤ → K) := by
  -- This is the case `m = 0` of the denominator bound, with `L = k!`.
  simpa using pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast
    (L := (k.factorial : ℤ)) (fun j hj ↦ Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)) q hx 0

/-- For an integer `q ≠ 0`, Baker's binomial polynomials `Δ(q X; k)`, mapped to `K[X]` for a
field `K` of characteristic zero, form a polynomial sequence: `Δ(q X; k)` has degree `k`. -/
noncomputable def bakerDeltaSequence (K : Type*) [Field K] [CharZero K] {q : ℤ} (hq : q ≠ 0) :
    Polynomial.Sequence K where
  elems' k := ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (q : ℚ) * X)).map (algebraMap ℚ K)
  degree_eq' k := by
    have hlin : (C (q : ℚ) * X).degree = 1 := degree_C_mul_X (Int.cast_ne_zero.2 hq)
    rw [degree_map_eq_of_injective (algebraMap ℚ K).injective,
      degree_comp (by rw [hlin]; exact zero_lt_one), hlin, degree_multichoose_X_add_one, mul_one]

/-- The `k`-th term of `TauCeti.bakerDeltaSequence K hq` is `Δ(q X; k)`. -/
@[simp]
theorem bakerDeltaSequence_apply (K : Type*) [Field K] [CharZero K] {q : ℤ} (hq : q ≠ 0)
    (k : ℕ) :
    bakerDeltaSequence K hq k =
      ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C (q : ℚ) * X)).map (algebraMap ℚ K) :=
  (rfl)

/-- The leading coefficients of the polynomials `Δ(q X; k)` are units. -/
theorem isUnit_leadingCoeff_bakerDeltaSequence (K : Type*) [Field K] [CharZero K] {q : ℤ}
    (hq : q ≠ 0) (k : ℕ) : IsUnit (bakerDeltaSequence K hq k).leadingCoeff :=
  isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 ((bakerDeltaSequence K hq).ne_zero k))

section Transfer

variable {F : Type*} [Field F] [CharZero F] {ι κ : Type*} [Fintype ι]

/-- The value at `w` of the product `∏ i, Δ(q X i; τ i)` of Baker's binomial polynomials in
separate variables is `∏ i, Δ(q w i; τ i)`. -/
theorem eval_prod_aeval_X_bakerDeltaSequence {q : ℤ} (hq : q ≠ 0) (w : ι → F) (τ : ι → ℕ) :
    MvPolynomial.eval w (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F)
      (bakerDeltaSequence F hq (τ i))) =
      ∏ i, aeval ((q : F) * w i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)) := by
  simp only [map_prod, MvPolynomial.eval_polynomial_aeval, MvPolynomial.eval_X,
    bakerDeltaSequence_apply, eval_map_algebraMap, aeval_comp, map_mul, aeval_X,
    map_intCast]

/-- The product `∏ i, Δ(q X i; τ i)` of Baker's binomial polynomials in separate variables has
total degree at most `∑ i, τ i`. -/
theorem prod_aeval_X_bakerDeltaSequence_mem_restrictTotalDegree {q : ℤ} (hq : q ≠ 0)
    (τ : ι → ℕ) :
    ∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F) (bakerDeltaSequence F hq (τ i)) ∈
      MvPolynomial.restrictTotalDegree ι F (∑ i, τ i) := by
  classical
  rw [← (bakerDeltaSequence F hq).span_prod_aeval_X_eq_restrictTotalDegree
    fun k _ ↦ isUnit_leadingCoeff_bakerDeltaSequence F hq k]
  exact Submodule.subset_span ⟨Finsupp.equivFunOnFinite.symm τ, by simp [Finsupp.degree_eq_sum],
    by simp⟩

section Semiring

variable {K : Type*} [Semiring K] [Algebra F K]

/-- If `∑_l d_l ∏ i, Δ(w_{l i}; τ i)` vanishes for every `τ` of degree at most `N`, then
`∑_l d_l R(w_l)` vanishes for every polynomial `R` of total degree at most `N`. -/
private theorem sum_algebraMap_eval_mul_eq_zero {s : Finset κ} {w : κ → ι → F} {d : κ → K}
    {N : ℕ} (h : ∀ τ : ι → ℕ, ∑ i, τ i ≤ N → ∑ l ∈ s,
      algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) * d l = 0)
    {R : MvPolynomial ι F} (hR : R ∈ MvPolynomial.restrictTotalDegree ι F N) :
    ∑ l ∈ s, algebraMap F K (MvPolynomial.eval (w l) R) * d l = 0 := by
  classical
  let ev : MvPolynomial ι F →ₗ[F] K :=
    ∑ l ∈ s, (MvPolynomial.aeval (w l)).toLinearMap.smulRight (d l)
  have hev (R : MvPolynomial ι F) :
      ev R = ∑ l ∈ s, algebraMap F K (MvPolynomial.eval (w l) R) * d l := by
    simp [ev, Algebra.smul_def, MvPolynomial.aeval_eq_eval]
  have key : MvPolynomial.restrictTotalDegree ι F N ≤ LinearMap.ker ev := by
    rw [← (bakerDeltaSequence F one_ne_zero).span_prod_aeval_X_eq_restrictTotalDegree
      fun k _ ↦ isUnit_leadingCoeff_bakerDeltaSequence F one_ne_zero k, Submodule.span_le]
    rintro _ ⟨τ, hτ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hev]
    simp only [eval_prod_aeval_X_bakerDeltaSequence, Int.cast_one, one_mul]
    exact h τ (by simpa [Finsupp.degree_eq_sum] using hτ)
  rw [← hev]
  exact key hR

/-- **Changing the arguments of Baker's binomial polynomials by an affine map.** Let `F` be a
field of characteristic zero, `K` an `F`-algebra, `a ∈ F` nonzero and `c ∈ F ^ ι`. If

`∑_l d_l ∏ i, Δ(a w_{l i} + c i; τ i) = 0`

for every `τ` with `∑ i, τ i ≤ N`, then also `∑_l d_l ∏ i, Δ(w_{l i}; τ i) = 0` for every such
`τ`: the polynomial `∏ i, Δ((X i - c i) / a; τ i)` has total degree at most `N`, and its value at
`a w_l + c` is `∏ i, Δ(w_{l i}; τ i)`. In Yu's method this passes the vanishing of the auxiliary
system through the refinement `λ = λ* + q λ'` of the exponents, where the arguments
`b_n λ_i - b_i λ_n` become `q (b_n λ'_i - b_i λ'_n) + (b_n λ*_i - b_i λ*_n)`. -/
theorem sum_algebraMap_prod_aeval_multichoose_mul_eq_zero_of_mul_add {s : Finset κ}
    {w : κ → ι → F} {d : κ → K} {N : ℕ} {a : F} (ha : a ≠ 0) (c : ι → F)
    (h : ∀ τ : ι → ℕ, ∑ i, τ i ≤ N → ∑ l ∈ s, algebraMap F K
      (∏ i, aeval (a * w l i + c i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) * d l = 0)
    {τ : ι → ℕ} (hτ : ∑ i, τ i ≤ N) :
    ∑ l ∈ s, algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
      d l = 0 := by
  classical
  let g : ι → MvPolynomial ι F := fun i ↦
    MvPolynomial.C a⁻¹ * (MvPolynomial.X i - MvPolynomial.C (c i))
  have hg (i : ι) : (g i).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X i).le
  have hR := MvPolynomial.restrictTotalDegree_mono ι F hτ <|
    MvPolynomial.aeval_mem_restrictTotalDegree _ (fun i _ ↦ hg i)
      (prod_aeval_X_bakerDeltaSequence_mem_restrictTotalDegree (F := F) one_ne_zero τ)
  have h' := sum_algebraMap_eval_mul_eq_zero (w := fun l i ↦ a * w l i + c i) h hR
  refine (sum_congr rfl fun l _ ↦ ?_).trans h'
  have hw : (fun i ↦ MvPolynomial.eval (fun i ↦ a * w l i + c i) (g i)) = w l := funext fun i ↦ by
    simp [g, inv_mul_cancel_left₀ ha]
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval,
    MvPolynomial.aeval_eq_eval, hw, eval_prod_aeval_X_bakerDeltaSequence]
  simp

/-- **Separating the arguments of Baker's binomial polynomials.** Let `F` be a field of
characteristic zero, `K` an `F`-algebra, and let the points `w_l ∈ F ^ ι` lie in a box
`∏ i, A i` of finite sets with `∑ i, (#(A i) - 1) ≤ N`. If

`∑_l d_l ∏ i, Δ(w_{l i}; τ i) = 0`

for every `τ` with `∑ i, τ i ≤ N`, then for every `l₀` the coefficients `d_l` with
`w_l = w_{l₀}` sum to zero. Indeed the products `∏ i, Δ(X i; τ i)` span the polynomials of total
degree at most `N`, among them `∏ i, ∏_{a ∈ A i, a ≠ w_{l₀ i}} (X i - a)`, which vanishes at every
point of the box except `w_{l₀}`. In Yu's method this separates the exponent classes of the
auxiliary function at the last stage of the main induction. -/
theorem sum_filter_eq_zero_of_forall_sum_algebraMap_prod_aeval_multichoose_mul_eq_zero
    [DecidableEq F] {s : Finset κ} {w : κ → ι → F} {d : κ → K} {A : ι → Finset F}
    (hw : ∀ l ∈ s, ∀ i, w l i ∈ A i) {N : ℕ} (hN : ∑ i, (#(A i) - 1) ≤ N)
    (h : ∀ τ : ι → ℕ, ∑ i, τ i ≤ N → ∑ l ∈ s, algebraMap F K
      (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) * d l = 0)
    (l₀ : κ) : ∑ l ∈ s with w l = w l₀, d l = 0 := by
  classical
  -- an empty class sums to zero; otherwise its members put `w_{l₀}` in the box
  rcases (s.filter fun l ↦ w l = w l₀).eq_empty_or_nonempty with h₀ | ⟨l₁, hl₁⟩
  · rw [h₀, sum_empty]
  have hw₀ : ∀ i, w l₀ i ∈ A i := (mem_filter.1 hl₁).2 ▸ hw l₁ (mem_filter.1 hl₁).1
  -- the polynomial vanishing on the box except at `w_{l₀}`
  set R : MvPolynomial ι F :=
    ∏ i, ∏ a ∈ (A i).erase (w l₀ i), (MvPolynomial.X i - MvPolynomial.C a)
  have hR : R ∈ MvPolynomial.restrictTotalDegree ι F N := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_prod_prod_X_sub_C_le _ _).trans (le_trans ?_ hN)
    exact sum_le_sum fun i _ ↦ (card_erase_of_mem (hw₀ i)).le
  have hev (l : κ) : MvPolynomial.eval (w l) R = ∏ i, ∏ a ∈ (A i).erase (w l₀ i), (w l i - a) := by
    simp [R]
  have hR₀ : MvPolynomial.eval (w l₀) R ≠ 0 := by
    rw [hev]
    exact prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun a ha ↦
      sub_ne_zero.2 (ne_of_mem_erase ha).symm
  have h' := sum_algebraMap_eval_mul_eq_zero h hR
  rw [sum_congr rfl fun l hl ↦ show algebraMap F K (MvPolynomial.eval (w l) R) * d l =
      if w l = w l₀ then algebraMap F K (MvPolynomial.eval (w l₀) R) * d l else 0 by
    split_ifs with hl'
    · rw [hl']
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hl'
      rw [hev, prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨hi, hw l hl i⟩) (sub_self _)),
        map_zero, zero_mul], ← sum_filter, ← mul_sum] at h'
  exact ((isUnit_iff_ne_zero.2 hR₀).map (algebraMap F K)).mul_right_eq_zero.1 h'

end Semiring

section CommRing

variable {K : Type*} [CommRing K] [Algebra F K]

/-- **Transfer of vanishing to the derivative system.** Let `F` be a field of characteristic zero
and `K` an `F`-algebra, and for points `w_l ∈ F ^ ι` and `ℓ ∈ K ^ ι` put
`x_l = ∑ i, w_{l i} ℓ i`. If

`∑_l d_l ∏ i, Δ(w_{l i}; τ i) = 0`

for every `τ` with `∑ i, τ i ≤ N`, where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial
polynomial, then also

`∑_l d_l ∏ i, Δ(w_{l i}; τ i) x_l ^ v = 0`

whenever `∑ i, τ i + v ≤ N`. The powers `x_l ^ v / v!` are the divided derivatives of
`exp (x_l z)`, so this passes vanishing of Baker's and Yu's auxiliary systems to the
`z`-derivatives of the auxiliary functions. -/
theorem sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero {s : Finset κ}
    (w : κ → ι → F) (ℓ : ι → K) (d : κ → K) {N : ℕ}
    (h : ∀ τ : ι → ℕ, ∑ i, τ i ≤ N → ∑ l ∈ s,
      algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) * d l = 0)
    (τ : ι → ℕ) (v : ℕ) (hτv : ∑ i, τ i + v ≤ N) :
    ∑ l ∈ s, algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
      (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l = 0 := by
  classical
  -- the claim for an arbitrary polynomial `R` of total degree at most `N - v`, by induction on `v`
  have hpow (v : ℕ) : ∀ R : MvPolynomial ι F, R.totalDegree + v ≤ N →
      ∑ l ∈ s, algebraMap F K (MvPolynomial.eval (w l) R) *
        (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l = 0 := by
    induction v with
    | zero =>
      intro R hR
      simpa using sum_algebraMap_eval_mul_eq_zero h
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simpa using hR))
    | succ v ih =>
      intro R hR
      have hXR (i : ι) : (MvPolynomial.X i * R).totalDegree + v ≤ N := by
        have := MvPolynomial.totalDegree_mul (MvPolynomial.X i) R
        have := MvPolynomial.totalDegree_X (R := F) i
        omega
      calc ∑ l ∈ s, algebraMap F K (MvPolynomial.eval (w l) R) *
            (∑ i, algebraMap F K (w l i) * ℓ i) ^ (v + 1) * d l
          = ∑ i, ℓ i * ∑ l ∈ s, algebraMap F K (MvPolynomial.eval (w l) (MvPolynomial.X i * R)) *
              (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l := by
            simp only [mul_sum, sum_mul, pow_succ]
            rw [sum_comm]
            refine sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ ?_
            simp only [map_mul, MvPolynomial.eval_X]
            ring
        _ = 0 := sum_eq_zero fun i _ ↦ by rw [ih _ (hXR i), mul_zero]
  have hdeg := (MvPolynomial.mem_restrictTotalDegree _ _ _).1
    (prod_aeval_X_bakerDeltaSequence_mem_restrictTotalDegree (F := F) one_ne_zero τ)
  have h := hpow v _ (by grw [hdeg]; exact hτv)
  simpa only [eval_prod_aeval_X_bakerDeltaSequence, Int.cast_one, one_mul] using h

end CommRing

end Transfer

section ApproximateTransfer

variable {F K : Type*} [CommRing F] [Algebra ℚ F] [SeminormedCommRing K] [NormOneClass K]
  [IsUltrametricDist K] [Algebra F K] {ι κ : Type*} [Fintype ι]

/-- Multiplication by `X` raises the order of Baker's binomial polynomial with an integer factor:
`X Δ(X; k) = (k + 1) (Δ(X; k + 1) - Δ(X; k))`. -/
private theorem X_mul_multichoose_X_add_one (k : ℕ) :
    X * Ring.multichoose (X + 1 : ℚ[X]) k = ((k + 1 : ℕ) : ℚ[X]) *
      (Ring.multichoose (X + 1 : ℚ[X]) (k + 1) - Ring.multichoose (X + 1 : ℚ[X]) k) := by
  have h := TauCeti.Ring.add_one_nsmul_multichoose_add_one (X + 1 : ℚ[X]) k
  rw [nsmul_eq_mul] at h
  push_cast at h ⊢
  linear_combination -h

/-- The identity `X Δ(X; k) = (k + 1) (Δ(X; k + 1) - Δ(X; k))` in the `i`-th factor of a product
`∏ j, Δ(w j; τ j)`. -/
private theorem mul_prod_aeval_multichoose_X_add_one [DecidableEq ι] (w : ι → F) (τ : ι → ℕ)
    (i : ι) :
    w i * ∏ j, aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j)) = ((τ i + 1 : ℕ) : F) *
      (∏ j, aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (Function.update τ i (τ i + 1) j)) -
        ∏ j, aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) := by
  have h := congrArg (aeval (w i)) (X_mul_multichoose_X_add_one (τ i))
  simp only [map_mul, map_sub, aeval_X, map_natCast] at h
  have he : ∏ j ∈ univ.erase i,
      aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (Function.update τ i (τ i + 1) j)) =
        ∏ j ∈ univ.erase i, aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j)) :=
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [← mul_prod_erase univ (fun j ↦ aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j)))
      (mem_univ i), ← mul_prod_erase univ (fun j ↦ aeval (w j)
        (Ring.multichoose (X + 1 : ℚ[X]) (Function.update τ i (τ i + 1) j))) (mem_univ i), he,
    Function.update_self]
  linear_combination
    (∏ j ∈ univ.erase i, aeval (w j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) * h

/-- **Transfer of approximate vanishing to the derivative system.** Let `K` be an ultrametric
seminormed commutative ring with `‖1‖ = 1` which is an algebra over a `ℚ`-algebra `F`, and for
points `w_l ∈ F ^ ι` and `ℓ ∈ K ^ ι` with `‖ℓ i‖ ≤ ϑ` put `x_l = ∑ i, w_{l i} ℓ i`. If

`‖∑_l d_l ∏ i, Δ(w_{l i}; τ i)‖ ≤ ε`

for every `τ` with `∑ i, τ i ≤ N`, where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial
polynomial, then

`‖∑_l d_l ∏ i, Δ(w_{l i}; τ i) x_l ^ v‖ ≤ ϑ ^ v ε`

whenever `∑ i, τ i + v ≤ N`. This is the approximate form of
`TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`. The proof uses
`w Δ(w; k) = (k + 1) (Δ(w; k + 1) - Δ(w; k))`, whose integer factor has norm at most `1`, so each
factor `x_l` costs only `ϑ`. The hypothesis `0 ≤ ϑ` is needed only when `ι` is empty. -/
theorem norm_sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_le {s : Finset κ}
    (w : κ → ι → F) {ℓ : ι → K} {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hℓ : ∀ i, ‖ℓ i‖ ≤ ϑ) (d : κ → K)
    {N : ℕ} {ε : ℝ}
    (h : ∀ τ : ι → ℕ, ∑ i, τ i ≤ N → ‖∑ l ∈ s,
      algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) * d l‖ ≤ ε)
    (τ : ι → ℕ) (v : ℕ) (hτv : ∑ i, τ i + v ≤ N) :
    ‖∑ l ∈ s, algebraMap F K (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
      (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l‖ ≤ ϑ ^ v * ε := by
  classical
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0 (by simp))
  induction v generalizing τ with
  | zero => simpa using h τ (by simpa using hτv)
  | succ v ih =>
    -- multiplying by `w_{l i}` raises the order `τ i` by one, with an integer factor
    set S : (ι → ℕ) → K := fun τ ↦ ∑ l ∈ s, algebraMap F K
      (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l with hS
    have hkey : ∑ l ∈ s, algebraMap F K
        (∏ i, aeval (w l i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
          (∑ i, algebraMap F K (w l i) * ℓ i) ^ (v + 1) * d l =
        ∑ i, ℓ i * (((τ i + 1 : ℕ) : K) * (S (Function.update τ i (τ i + 1)) - S τ)) := by
      simp only [hS, pow_succ, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_sub_distrib, mul_sum, mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      have hw := congrArg (algebraMap F K) (mul_prod_aeval_multichoose_X_add_one (w l) τ i)
      simp only [map_mul, map_sub, map_natCast] at hw
      linear_combination (ℓ i * (∑ i, algebraMap F K (w l i) * ℓ i) ^ v * d l) * hw
    have hτ (i : ι) : ∑ j, Function.update τ i (τ i + 1) j = ∑ j, τ j + 1 := by
      rw [sum_update_of_mem (mem_univ i), ← add_sum_erase univ τ (mem_univ i)]
      simp only [sdiff_singleton_eq_erase]
      ring
    rw [hkey]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    refine (norm_mul_le _ _).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul (hℓ i) ((norm_mul_le _ _).trans ?_) (norm_nonneg _) hϑ
    calc ‖((τ i + 1 : ℕ) : K)‖ * ‖S (Function.update τ i (τ i + 1)) - S τ‖
        ≤ 1 * max ‖S (Function.update τ i (τ i + 1))‖ ‖S τ‖ :=
          mul_le_mul (IsUltrametricDist.norm_natCast_le_one K _)
            (IsUltrametricDist.norm_sub_le_max _ _) (norm_nonneg _) zero_le_one
      _ ≤ ϑ ^ v * ε := by
          rw [one_mul]
          exact max_le (ih _ (by rw [hτ]; omega)) (ih _ (by omega))

end ApproximateTransfer

/-- The coefficient length of the translate `Δ(X + x; k)` is at most `(n + k + 1 choose k)`
whenever `|x| ≤ n`. -/
theorem l1Norm_taylor_multichoose_X_add_one_le {x : ℚ} {n : ℕ} (hx : |x| ≤ n)
    (k : ℕ) :
    (taylor x (Ring.multichoose (X + 1 : ℚ[X]) k)).l1Norm ≤ ((n + k + 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- The new linear factor is `X / (k + 1) + (x / (k + 1) + 1)`.
    have hlin : taylor x (C ((k + 1 : ℚ)⁻¹) * X + 1) =
        C ((k + 1 : ℚ)⁻¹) * X + C ((k + 1 : ℚ)⁻¹ * x + 1) := by
      simp
      ring
    have hlin' : (taylor x (C ((k + 1 : ℚ)⁻¹) * X + 1)).l1Norm ≤ ((n + k + 2 : ℝ)) / (k + 1) := by
      have hx' : ‖x‖ ≤ n := by
        simp only [← Rat.norm_cast_real, Real.norm_eq_abs]
        exact_mod_cast hx
      have hc : ‖(k + 1 : ℚ)⁻¹‖ = ((k : ℝ) + 1)⁻¹ := by
        simp only [← Rat.norm_cast_real, Real.norm_eq_abs]
        push_cast
        exact abs_of_pos (by positivity)
      rw [hlin]
      calc (C ((k + 1 : ℚ)⁻¹) * X + C ((k + 1 : ℚ)⁻¹ * x + 1)).l1Norm
          ≤ ‖(k + 1 : ℚ)⁻¹‖ + (‖(k + 1 : ℚ)⁻¹‖ * ‖x‖ + 1) := by
            refine (l1Norm_C_mul_X_add_C_le _ _).trans ?_
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_mul, norm_one])
        _ ≤ ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1)⁻¹ * n + 1) := by rw [hc]; gcongr
        _ = (n + k + 2) / (k + 1) := by field_simp; ring
    have hchoose : ((n + (k + 1) + 1).choose (k + 1) : ℝ) * (k + 1) =
        ((n + k + 1).choose k : ℝ) * (n + k + 2) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n + k + 1) k)
      rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega]
      push_cast at this ⊢
      linarith
    rw [multichoose_X_add_one_succ, taylor_mul]
    refine (l1Norm_mul_le _ _).trans ?_
    calc (taylor x (Ring.multichoose (X + 1 : ℚ[X]) k)).l1Norm *
          (taylor x (C ((k + 1 : ℚ)⁻¹) * X + 1)).l1Norm
        ≤ ((n + k + 1).choose k : ℝ) * ((n + k + 2 : ℝ) / (k + 1)) :=
          mul_le_mul ih hlin' (l1Norm_nonneg _) (by positivity)
      _ = ((n + (k + 1) + 1).choose (k + 1) : ℝ) := by
          rw [mul_div_assoc', div_eq_iff (by positivity), hchoose]

/-- **The size bound.** If `|x| ≤ n`, then for all `k, l, m`,

`|Δ(x; k, l, m)| = |(1 / m!) (d / dx) ^ m (Δ(x; k) ^ l)| ≤ 2 ^ (l (n + k + 1))`. -/
theorem abs_eval_hasseDeriv_multichoose_X_add_one_pow_le {x : ℚ} {n : ℕ} (hx : |x| ≤ n)
    (k l m : ℕ) :
    |(hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x| ≤ 2 ^ (l * (n + k + 1)) := by
  have h : ‖(hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)).eval x‖ ≤
      2 ^ (l * (n + k + 1)) := by
    rw [← taylor_coeff, taylor_pow]
    refine (norm_coeff_le_l1Norm _ m).trans ((l1Norm_pow_le _ l).trans ?_)
    rw [pow_mul']
    refine pow_le_pow_left₀ (l1Norm_nonneg _) ?_ l
    exact (l1Norm_taylor_multichoose_X_add_one_le hx k).trans
      (by exact_mod_cast Nat.choose_le_two_pow _ _)
  rw [← Rat.cast_le (K := ℝ)]
  simpa [← Rat.norm_cast_real, Real.norm_eq_abs] using h

/-- **The size bound for `Δ(q X; k)`.** If `|q x| ≤ n`, then for all `k, l, m` the `m`-th Hasse
derivative of `Δ(q X; k) ^ l` at `x` is at most `|q| ^ m 2 ^ (l (n + k + 1))` in absolute value:
by the rescaling `Polynomial.eval_hasseDeriv_comp_C_mul_X` it is `q ^ m Δ(q x; k, l, m)`. -/
theorem abs_eval_hasseDeriv_multichoose_X_add_one_pow_comp_C_mul_X_le {q x : ℚ} {n : ℕ}
    (hx : |q * x| ≤ n) (k l m : ℕ) :
    |(hasseDeriv m ((Ring.multichoose (X + 1 : ℚ[X]) k ^ l).comp (C q * X))).eval x| ≤
      |q| ^ m * 2 ^ (l * (n + k + 1)) := by
  rw [eval_hasseDeriv_comp_C_mul_X, abs_mul, abs_pow]
  gcongr
  exact abs_eval_hasseDeriv_multichoose_X_add_one_pow_le hx k l m

/-- **A differential operator applied to `Δ(q X; τ)`.** Let `P` be a polynomial whose Hasse
derivatives at `t` satisfy `|P^{[k]}(t)| ≤ H` for `k ≤ τ`. If `|q x| ≤ N`, then the sum
`∑ₖ P⁽ᵏ⁾(t) (Δ(q X; τ))^{[k]}(x)`, pairing the iterated derivatives of `P` at `t` with the Hasse
derivatives of `Δ(q X; τ)` at `x`, has absolute value at most
`H (1 + τ |q|) ^ τ 2 ^ (N + τ + 1)`. Only the orders `k ≤ τ` contribute, since `Δ(q X; τ)` has
degree at most `τ`. -/
theorem abs_sum_eval_iterate_derivative_mul_eval_hasseDeriv_multichoose_X_add_one_comp_C_mul_X_le
    {q x : ℚ} {N : ℕ}
    (hx : |q * x| ≤ N) {τ : ℕ} {t : ℚ} {P : Polynomial ℚ} {H : ℚ}
    (hP : ∀ k ≤ τ, |(Polynomial.hasseDeriv k P).eval t| ≤ H) :
    |∑ k ∈ Finset.range (P.natDegree + 1), (Polynomial.derivative^[k] P).eval t *
      (Polynomial.hasseDeriv k ((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) τ).comp
        (Polynomial.C q * Polynomial.X))).eval x| ≤
      H * (1 + τ * |q|) ^ τ * 2 ^ (N + τ + 1) := by
  set Q := (Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) τ).comp
    (Polynomial.C q * Polynomial.X)
  set f := fun k ↦ (Polynomial.derivative^[k] P).eval t *
    (Polynomial.hasseDeriv k Q).eval x with hfdef
  have hH : 0 ≤ H := (abs_nonneg _).trans (hP 0 (Nat.zero_le _))
  -- The Hasse derivatives of `Q` of order above `τ` vanish.
  have hf (k : ℕ) (hk : k ∉ Finset.range (τ + 1)) : |f k| = 0 := by
    have hQ : Polynomial.hasseDeriv k Q = 0 := by
      refine Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _
        (lt_of_le_of_lt ?_ (by simpa [Nat.lt_succ_iff] using hk))
      exact (natDegree_comp_C_mul_X_le _ _).trans (natDegree_multichoose_X_add_one τ).le
    simp [f, hQ]
  calc |∑ k ∈ Finset.range (P.natDegree + 1), f k|
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1) ∪ Finset.range (τ + 1), |f k| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg subset_union_left
          fun _ _ _ ↦ abs_nonneg _)
    _ = ∑ k ∈ Finset.range (τ + 1), |f k| :=
        (sum_subset subset_union_right fun k _ hk ↦ hf k hk).symm
    _ ≤ ∑ k ∈ Finset.range (τ + 1), (k.factorial : ℚ) * |q| ^ k * (H * 2 ^ (N + τ + 1)) := by
        refine sum_le_sum fun k hk ↦ ?_
        simp only [hfdef]
        rw [Polynomial.eval_iterate_derivative_eq_factorial_mul, abs_mul, abs_mul, Nat.abs_cast]
        have h₁ := hP k (Nat.lt_succ_iff.1 (mem_range.1 hk))
        have h₂ : |(Polynomial.hasseDeriv k Q).eval x| ≤ |q| ^ k * 2 ^ (N + τ + 1) := by
          simpa only [pow_one, one_mul] using
            abs_eval_hasseDeriv_multichoose_X_add_one_pow_comp_C_mul_X_le hx τ 1 k
        calc (k.factorial : ℚ) * |(Polynomial.hasseDeriv k P).eval t| *
              |(Polynomial.hasseDeriv k Q).eval x|
            ≤ k.factorial * H * (|q| ^ k * 2 ^ (N + τ + 1)) := by gcongr
          _ = _ := by ring
    _ = (∑ k ∈ Finset.range (τ + 1), (k.factorial : ℚ) * |q| ^ k) * (H * 2 ^ (N + τ + 1)) := by
        rw [sum_mul]
    _ ≤ (1 + τ * |q|) ^ τ * (H * 2 ^ (N + τ + 1)) :=
        mul_le_mul_of_nonneg_right (Nat.sum_range_factorial_mul_pow_le _ (abs_nonneg _))
          (by positivity)
    _ = _ := by ring

section YuSize

/-- The Taylor expansion `Δ(z + Y; j) = ∏_{i ≤ j} ((z + i) / i + Y / i)` of Baker's binomial
polynomial at a point `z` of `ℝ` or `ℂ` is majorized coefficientwise by `(Y + a) ^ j / j!` whenever
`|z| + j ≤ a`. -/
private theorem norm_coeff_taylor_map_multichoose_X_add_one_le {𝕂 : Type*} [RCLike 𝕂] (z : 𝕂)
    {a : ℝ} {j : ℕ} (hj : ‖z‖ + j ≤ a) (i : ℕ) :
    ‖(taylor z ((Ring.multichoose (X + 1 : ℚ[X]) j).map (algebraMap ℚ 𝕂))).coeff i‖ ≤
      (C ((j ! : ℝ)⁻¹) * (X + C a) ^ j).coeff i := by
  induction j generalizing i with
  | zero =>
    simp only [Ring.multichoose_zero_right, Polynomial.map_one, taylor_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, C_1, one_mul, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    push_cast at hj
    have hc : ‖((j : 𝕂) + 1)⁻¹‖ = ((j : ℝ) + 1)⁻¹ := by
      rw [norm_inv, ← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
    -- The new linear factor `(z + j + 1) / (j + 1) + Y / (j + 1)` is majorized by
    -- `(Y + a) / (j + 1)`.
    have hlin (i : ℕ) :
        ‖(taylor z ((C ((j + 1 : ℚ)⁻¹) * X + 1).map (algebraMap ℚ 𝕂))).coeff i‖ ≤
          (C (((j : ℝ) + 1)⁻¹) * (X + C a)).coeff i := by
      have hmap : (C ((j + 1 : ℚ)⁻¹) * X + 1 : ℚ[X]).map (algebraMap ℚ 𝕂) =
          C (((j : 𝕂) + 1)⁻¹) * X + C 1 := by
        simp
      rw [hmap, map_add, taylor_mul, taylor_C, taylor_X, taylor_C]
      rcases i with _ | _ | i
      · simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, zero_add]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hc, norm_one]
        calc ((j : ℝ) + 1)⁻¹ * ‖z‖ + 1 = ((j : ℝ) + 1)⁻¹ * (‖z‖ + (j + 1)) := by field_simp
          _ ≤ ((j : ℝ) + 1)⁻¹ * a := by gcongr
      · simp [coeff_one, hc]
      · simp [coeff_X, coeff_one]
    have hfac : C ((((j + 1) ! : ℕ) : ℝ)⁻¹) * (X + C a) ^ (j + 1) =
        C ((j ! : ℝ)⁻¹) * (X + C a) ^ j * (C (((j : ℝ) + 1)⁻¹) * (X + C a)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, C_mul, pow_succ]
      push_cast
      ring
    rw [hfac, multichoose_X_add_one_succ, Polynomial.map_mul, taylor_mul]
    exact norm_coeff_mul_le_coeff_mul (ih (by linarith)) hlin i

/-- **Yu's size bound for Baker's binomial polynomials** (Yu, Lemma 1.6, (1.11)). For every
`z` in `ℝ` or `ℂ` (any `RCLike` field) and all `k, l, m`,

`|Δ(z; k, l, m)| = |(1 / m!) (d / dz) ^ m (Δ(z; k) ^ l)| ≤ (e (|z| + k) / k) ^ (k l)`. -/
theorem norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le {𝕂 : Type*} [RCLike 𝕂] (z : 𝕂)
    (k l m : ℕ) :
    ‖aeval z (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤
      (Real.exp 1 * (‖z‖ + k) / k) ^ (k * l) := by
  -- The `m`-th Taylor coefficient of `Δ(z + Y; k) ^ l` is majorized by that of
  -- `(Y + |z| + k) ^ (k l) / k! ^ l`.
  have hlhs : aeval z (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)) =
      (taylor z ((Ring.multichoose (X + 1 : ℚ[X]) k).map (algebraMap ℚ 𝕂)) ^ l).coeff m := by
    rw [← taylor_pow, taylor_coeff, aeval_def, eval₂_eq_eval_map, ← hasseDeriv_map,
      Polynomial.map_pow]
  have hrhs : ((C ((k ! : ℝ)⁻¹) * (X + C (‖z‖ + k)) ^ k) ^ l).coeff m =
      ((k ! : ℝ)⁻¹) ^ l * ((‖z‖ + k) ^ (k * l - m) * ((k * l).choose m : ℝ)) := by
    rw [mul_pow, ← C_pow, ← pow_mul, coeff_C_mul, coeff_X_add_C_pow]
  rw [hlhs]
  refine (norm_coeff_pow_le_coeff_pow
    (norm_coeff_taylor_map_multichoose_X_add_one_le z le_rfl) l m).trans ?_
  rw [hrhs]
  exact inv_factorial_pow_mul_pow_mul_choose_le (by linarith [norm_nonneg z])

/-- The case `l = 1`, `m = 0` of Yu's size bound, in the form used for products: if `|z| ≤ A`,
then `|Δ(z; k)| ≤ e ^ k (1 + A / k) ^ k`. -/
theorem norm_aeval_multichoose_X_add_one_le {𝕂 : Type*} [RCLike 𝕂] {z : 𝕂} {A : ℝ}
    (hz : ‖z‖ ≤ A) (k : ℕ) :
    ‖aeval z (Ring.multichoose (X + 1 : ℚ[X]) k)‖ ≤ Real.exp k * (1 + A / k) ^ k := by
  have h := norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le z k 1 0
  rw [hasseDeriv_zero, LinearMap.id_apply, pow_one, mul_one] at h
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr hpos
  rw [← Real.exp_one_pow, ← mul_pow, mul_div_assoc]
  gcongr
  rw [add_div, div_self hk.ne', add_comm]
  gcongr

/-- **Yu's product bound for Baker's binomial polynomials** (Yu, Lemma 1.7). Let `z j` be real or
complex numbers (in any `RCLike` field) with `|z j| ≤ A`, indexed by a finite type of cardinality
`n`, and let `τ j` be natural numbers with `∑ j, τ j ≤ T`. Then

`∏ j, |Δ(z j; τ j)| ≤ e ^ T (1 + n A / T) ^ T`.

In Yu's application `z j = b_n λ_j - b_j λ_n` for integers with `|b_j| ≤ B'`, `|b_n| ≤ B_n`,
`0 ≤ λ_j ≤ L'` and `0 ≤ λ_n ≤ L_n`, so that `A = B_n L' + B' L_n`. -/
theorem prod_norm_aeval_multichoose_X_add_one_le {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι]
    (z : ι → 𝕂) (τ : ι → ℕ) {A : ℝ} (hz : ∀ j, ‖z j‖ ≤ A) {T : ℕ} (hT : ∑ j, τ j ≤ T) :
    ∏ j, ‖aeval (z j) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))‖ ≤
      Real.exp T * (1 + Fintype.card ι * A / T) ^ T := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · simp
  have hA : 0 ≤ A := (norm_nonneg _).trans (hz j₀)
  -- Each factor is at most `e ^ τ (1 + A / τ) ^ τ`.
  refine (prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
    norm_aeval_multichoose_X_add_one_le (hz j) (τ j)).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum]
  have hS : ∑ j, (τ j : ℝ) ≤ T := by exact_mod_cast hT
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · have hτ (j : ι) : τ j = 0 := by
      have := (single_le_sum (fun j _ ↦ Nat.zero_le (τ j)) (mem_univ j)).trans hT
      omega
    simp [hτ, hT0]
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  refine mul_le_mul (Real.exp_le_exp.mpr hS) ?_ (prod_nonneg fun j _ ↦ by positivity)
    (Real.exp_pos _).le
  -- Weighted AM-GM with weights `τ j / T` on `1 + A / τ j` and `1 - ∑ j, τ j / T` on `1`.
  let w : Option ι → ℝ := fun o ↦ o.elim ((T - ∑ j, (τ j : ℝ)) / T) fun j ↦ τ j / T
  let v : Option ι → ℝ := fun o ↦ o.elim 1 fun j ↦ 1 + A / τ j
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ w v
    (fun o _ ↦ by cases o <;> simp only [w, Option.elim] <;> positivity)
    (by simp only [w, Fintype.sum_option, Option.elim, ← sum_div]; field_simp; ring)
    (fun o _ ↦ by cases o <;> simp only [v, Option.elim] <;> positivity)
  simp only [w, v, Fintype.prod_option, Fintype.sum_option, Option.elim, Real.one_rpow, one_mul,
    mul_one] at hamgm
  have hsum : (T - ∑ j, (τ j : ℝ)) / T + ∑ j, τ j / T * (1 + A / τ j) ≤
      1 + Fintype.card ι * A / T := by
    have hterm (j : ι) : (τ j : ℝ) / T * (1 + A / τ j) ≤ (τ j + A) / T := by
      rcases Nat.eq_zero_or_pos (τ j) with h0 | hpos
      · simp only [h0, Nat.cast_zero, zero_div, zero_mul, zero_add]
        positivity
      · have hτ : (0 : ℝ) < τ j := Nat.cast_pos.mpr hpos
        rw [div_mul_eq_mul_div, mul_add, mul_one, mul_div_cancel₀ _ hτ.ne']
    calc (T - ∑ j, (τ j : ℝ)) / T + ∑ j, τ j / T * (1 + A / τ j)
        ≤ (T - ∑ j, (τ j : ℝ)) / T + ∑ j, (τ j + A) / T := by gcongr with j; exact hterm j
      _ = 1 + Fintype.card ι * A / T := by
        rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        field_simp
        ring
  have hpow := pow_le_pow_left₀ (prod_nonneg fun j _ ↦ by positivity) (hamgm.trans hsum) T
  rw [← prod_pow] at hpow
  refine le_of_eq_of_le (prod_congr rfl fun j _ ↦ ?_) hpow
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hTr.ne']

end YuSize

end TauCeti
