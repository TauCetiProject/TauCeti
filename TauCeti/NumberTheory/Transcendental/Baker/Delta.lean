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
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.Polynomial.L1Norm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Polynomial.Majorant
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.Polynomial.Taylor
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
  bound `|Δ(z; k, l, m)| ≤ (e (|z| + k) / k) ^ (k l)` holds at every complex `z`: the Taylor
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
* `TauCeti.multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts`: `Δ(a + L X; k)` has integral
  coefficients.
* `TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`: Baker's
  denominator bound, `L ^ m Δ(x; k, l, m) ∈ ℤ` for integral `x`.
* `TauCeti.lcm_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`: its classical
  form, with `L = lcm(1, …, k)`.
* `TauCeti.pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast`: the
  denominator bound for `Δ(q X; k)` over a field of characteristic zero, at points `x` with
  `q x` integral.
* `TauCeti.eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast`: its case `m = 0`,
  `Δ(q x; k) ∈ ℤ`.
* `TauCeti.bakerDeltaSequence`: for `q ≠ 0`, the polynomials `Δ(q X; k)` over a field of
  characteristic zero form a polynomial sequence.
* `TauCeti.l1Norm_taylor_multichoose_X_add_one_le`: the coefficient length of `Δ(X + x; k)` is
  at most `(n + k + 1 choose k)` when `|x| ≤ n`.
* `TauCeti.abs_eval_hasseDeriv_multichoose_X_add_one_pow_le`: the size bound.
* `TauCeti.abs_eval_hasseDeriv_multichoose_X_add_one_pow_comp_C_mul_X_le`: the size bound for
  `Δ(q X; k)`, at points `x` with `|q x| ≤ n`.
* `abs_sum_eval_iterate_derivative_mul_eval_hasseDeriv_multichoose_X_add_one_comp_C_mul_X_le`
  (in `TauCeti`): a bound on a differential operator `P(d/dX)` applied to `Δ(q X; τ)`, with
  rational rescaling and evaluation parameters.
* `TauCeti.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le`: Yu's size bound
  `|Δ(z; k, l, m)| ≤ (e (|z| + k) / k) ^ (k l)` at complex `z` (Yu, Lemma 1.6, (1.11)).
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

/-- The numerical core of Yu's size bound: for `k ≤ a`,
`(k l choose m) a ^ (k l - m) / k! ^ l ≤ (e a / k) ^ (k l)`. -/
private theorem inv_factorial_pow_mul_pow_mul_choose_le {k l m : ℕ} {a : ℝ} (hka : (k : ℝ) ≤ a) :
    ((k ! : ℝ)⁻¹) ^ l * (a ^ (k * l - m) * ((k * l).choose m : ℝ)) ≤
      (Real.exp 1 * a / k) ^ (k * l) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases m with _ | m <;> simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < a := hk'.trans_le hka
  rcases lt_or_ge (k * l) m with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero, mul_zero]
    positivity
  -- `(k l choose m) a ^ (k l - m) ≤ e ^ l a ^ (k l)`, from `(k l) ^ m / m! = k ^ m l ^ m / m!`.
  have hchoose : a ^ (k * l - m) * ((k * l).choose m : ℝ) ≤ Real.exp l * a ^ (k * l) := by
    calc a ^ (k * l - m) * ((k * l).choose m : ℝ)
        ≤ a ^ (k * l - m) * (k ^ m * Real.exp l) := by
          gcongr
          calc ((k * l).choose m : ℝ) ≤ ((k * l : ℕ) : ℝ) ^ m / m ! := Nat.choose_le_pow_div m _
            _ = k ^ m * ((l : ℝ) ^ m / m !) := by push_cast; ring
            _ ≤ k ^ m * Real.exp l := by
              gcongr
              exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg l) m
      _ ≤ a ^ (k * l - m) * a ^ m * Real.exp l := by
          rw [← mul_assoc]
          gcongr
      _ = Real.exp l * a ^ (k * l) := by rw [← pow_add, Nat.sub_add_cancel hm, mul_comm]
  -- Stirling's formula gives `e / k! ≤ (e / k) ^ k`.
  have hstirling : Real.exp 1 / k ! ≤ (Real.exp 1 / k) ^ k := by
    rw [div_le_iff₀ (by positivity)]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp
    have he : Real.exp 1 ≤ √(2 * Real.pi * k) := by
      rw [Real.le_sqrt (Real.exp_pos 1).le (by positivity)]
      have h3 := Real.exp_one_lt_three
      have hπ := Real.pi_gt_three
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith [Real.exp_pos 1]
    calc Real.exp 1 ≤ √(2 * Real.pi * k) := he
      _ = (Real.exp 1 / k) ^ k * (√(2 * Real.pi * k) * (k / Real.exp 1) ^ k) := by
          rw [mul_left_comm, ← mul_pow, div_mul_div_comm, mul_comm (Real.exp 1) (k : ℝ),
            div_self (by positivity), one_pow, mul_one]
      _ ≤ (Real.exp 1 / k) ^ k * k ! := by
          gcongr
          exact Stirling.le_factorial_stirling k
  calc ((k ! : ℝ)⁻¹) ^ l * (a ^ (k * l - m) * ((k * l).choose m : ℝ))
      ≤ ((k ! : ℝ)⁻¹) ^ l * (Real.exp l * a ^ (k * l)) := by gcongr
    _ = (Real.exp 1 / k !) ^ l * a ^ (k * l) := by
        rw [← Real.exp_one_pow, div_eq_mul_inv, mul_pow]
        ring
    _ ≤ ((Real.exp 1 / k) ^ k) ^ l * a ^ (k * l) := by gcongr
    _ = (Real.exp 1 * a / k) ^ (k * l) := by
        rw [← pow_mul, mul_div_right_comm, mul_pow]

/-- The Taylor expansion `Δ(z + Y; j) = ∏_{i ≤ j} ((z + i) / i + Y / i)` of Baker's binomial
polynomial at a complex point `z` is majorized coefficientwise by `(Y + a) ^ j / j!` whenever
`|z| + j ≤ a`. -/
private theorem norm_coeff_taylor_map_multichoose_X_add_one_le (z : ℂ) {a : ℝ} {j : ℕ}
    (hj : ‖z‖ + j ≤ a) (i : ℕ) :
    ‖(taylor z ((Ring.multichoose (X + 1 : ℚ[X]) j).map (algebraMap ℚ ℂ))).coeff i‖ ≤
      (C ((j ! : ℝ)⁻¹) * (X + C a) ^ j).coeff i := by
  induction j generalizing i with
  | zero =>
    simp only [Ring.multichoose_zero_right, Polynomial.map_one, taylor_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, C_1, one_mul, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    push_cast at hj
    have hc : ‖((j : ℂ) + 1)⁻¹‖ = ((j : ℝ) + 1)⁻¹ := by
      rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    -- The new linear factor `(z + j + 1) / (j + 1) + Y / (j + 1)` is majorized by
    -- `(Y + a) / (j + 1)`.
    have hlin (i : ℕ) :
        ‖(taylor z ((C ((j + 1 : ℚ)⁻¹) * X + 1).map (algebraMap ℚ ℂ))).coeff i‖ ≤
          (C (((j : ℝ) + 1)⁻¹) * (X + C a)).coeff i := by
      have hmap : (C ((j + 1 : ℚ)⁻¹) * X + 1 : ℚ[X]).map (algebraMap ℚ ℂ) =
          C (((j : ℂ) + 1)⁻¹) * X + C 1 := by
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
complex number `z` and all `k, l, m`,

`|Δ(z; k, l, m)| = |(1 / m!) (d / dz) ^ m (Δ(z; k) ^ l)| ≤ (e (|z| + k) / k) ^ (k l)`. -/
theorem norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (z : ℂ) (k l m : ℕ) :
    ‖aeval z (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤
      (Real.exp 1 * (‖z‖ + k) / k) ^ (k * l) := by
  -- The `m`-th Taylor coefficient of `Δ(z + Y; k) ^ l` is majorized by that of
  -- `(Y + |z| + k) ^ (k l) / k! ^ l`.
  have hlhs : aeval z (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)) =
      (taylor z ((Ring.multichoose (X + 1 : ℚ[X]) k).map (algebraMap ℚ ℂ)) ^ l).coeff m := by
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
theorem norm_aeval_multichoose_X_add_one_le {z : ℂ} {A : ℝ} (hz : ‖z‖ ≤ A) (k : ℕ) :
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

/-- **Yu's product bound for Baker's binomial polynomials** (Yu, Lemma 1.7). Let `z j` be complex
numbers with `|z j| ≤ A`, indexed by a finite type of cardinality `n`, and let `τ j` be natural
numbers with `∑ j, τ j ≤ T`. Then

`∏ j, |Δ(z j; τ j)| ≤ e ^ T (1 + n A / T) ^ T`.

In Yu's application `z j = b_n λ_j - b_j λ_n` for integers with `|b_j| ≤ B'`, `|b_n| ≤ B_n`,
`0 ≤ λ_j ≤ L'` and `0 ≤ λ_n ≤ L_n`, so that `A = B_n L' + B' L_n`. -/
theorem prod_norm_aeval_multichoose_X_add_one_le {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (τ : ι → ℕ) {A : ℝ} (hz : ∀ j, ‖z j‖ ≤ A) {T : ℕ} (hT : ∑ j, τ j ≤ T) :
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
