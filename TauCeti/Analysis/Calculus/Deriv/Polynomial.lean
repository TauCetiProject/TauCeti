/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Topology.EMetricSpace.Lipschitz
-- Proof-only: the quotient rule.
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Polynomial derivatives and primitives, and Taylor polynomials of rational functions

The `n`-th derivative of the function `x ↦ p.eval x` is the function of the `n`-th formal
derivative of `p`. Where `Q` does not vanish, the derivative of the rational function `P / Q` is
`W(Q, P) / Q²`, for `W(Q, P) = Q P' - Q' P` the Wronskian.

If `Q a ≠ 0`, the rational function `P / Q` is smooth near `a`. Its Taylor polynomial `T` of
order `m` at `a` is characterized algebraically by `T * Q ≡ P` modulo `(X - a) ^ m`. This
congruence is how analytic Taylor coefficients enter polynomial identities, for example the
partial-fraction expansion of a rational function with a pole of order `m` at `a`.

In characteristic zero, `a t q(t²)` has a primitive of the form `p(t²)` with any prescribed
value at zero.

## Main results

* `Polynomial.hasDerivAt_eval_one_sub_div_two` differentiates `z ↦ p.eval ((1 - z) / 2)`.
* `Polynomial.exists_hasDerivAt_eval_sq` constructs this primitive with `deg p < m + 1`
  when `deg q < m`.

* `Polynomial.iteratedDeriv`: the iterated derivative of a polynomial function.
* `Polynomial.iteratedDerivWithin`: the same within a set with unique derivatives.
* `TauCeti.derivWithin_eq_eval_derivative_of_eqOn`: a function agreeing with a polynomial on a
  set with unique derivatives has the polynomial derivative there, including at the endpoints of
  an interval.
* `Polynomial.hasDerivAt_eval_div_eval`: the quotient rule `(P / Q)' = W(Q, P) / Q²`; it holds
  near every point where `Q` does not vanish (`Polynomial.eventually_hasDerivAt_eval_div_eval`), and
  the derivative is continuous there (`Polynomial.continuousAt_eval_wronskian_div_eval_sq`).
* `Polynomial.natDegree_le_of_hasDerivAt_coeff`, `Polynomial.hasDerivAt_eval_of_hasDerivAt_coeff`:
  a family of polynomials of bounded degree
  whose coefficients are differentiable in a parameter has differentiable values, with the
  derivative of the coefficients as derivative.
* `Polynomial.differentiableOn_eval_div_eval`: a polynomial quotient `p / q` is differentiable on
  any set where `q` does not vanish.
* `Polynomial.lipschitzOnWith_eval_of_norm_derivative_le`: a polynomial whose derivative is
  bounded by `K` on a convex set is `K`-Lipschitz there.

* `Polynomial.iteratedDeriv_eval_zero`: its value at `0` is `n !` times the coefficient of
  degree `n`.
* `Polynomial.iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq`: the Taylor coefficients at
  `0` of a function agreeing near `0` with a polynomial are its coefficients.
* `Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul`: `(X - a) ^ m` divides `P - T * Q`,
  where `T` is the order-`m` Taylor polynomial of `P / Q` at `a`.
-/

public section

open Finset Nat
open scoped Topology

namespace Polynomial

/-- The derivative of a polynomial in `(1 - z)/2`, over any nontrivially normed field. -/
theorem hasDerivAt_eval_one_sub_div_two {K : Type*} [NontriviallyNormedField K]
    (q : K[X]) (z : K) :
    HasDerivAt (fun w : K ↦ q.eval ((1 - w) / 2)) (-(derivative q).eval ((1 - z) / 2) / 2) z := by
  have h := HasDerivAt.comp z (q.hasDerivAt ((1 - z) / 2))
    (((hasDerivAt_id z).const_sub 1).div_const 2)
  exact h.congr_deriv (by ring)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A primitive of `a t q(t²)` with prescribed value `L` at zero is a polynomial in `t²`
of degree less than `m + 1` in that variable when `q` has degree less than `m`. -/
theorem exists_hasDerivAt_eval_sq [CharZero 𝕜] {m : ℕ} {q : 𝕜[X]}
    (hq : q ∈ degreeLT 𝕜 m) (a L : 𝕜) :
    ∃ p ∈ degreeLT 𝕜 (m + 1), p.eval 0 = L ∧
      ∀ t : 𝕜, HasDerivAt (fun t ↦ p.eval (t ^ 2)) (a * t * q.eval (t ^ 2)) t := by
  obtain ⟨p, hp, hp', hpL⟩ := exists_mem_degreeLT_derivative_eq
    ((degreeLT 𝕜 m).smul_mem (a / 2) hq) L
  refine ⟨p, hp, hpL, fun t ↦ ?_⟩
  refine ((p.hasDerivAt (t ^ 2)).comp t (hasDerivAt_pow 2 t)).congr_deriv ?_
  rw [hp', eval_smul, smul_eq_mul]
  push_cast
  ring

/-- The `n`-th derivative of a polynomial function is the function of the `n`-th formal
derivative. -/
@[simp]
protected theorem iteratedDeriv (p : 𝕜[X]) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) = fun x ↦ (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    exact congrArg _ (_root_.funext fun x ↦ p.deriv)

/-- On a set with unique derivatives, the `n`-th derivative within the set of a polynomial
function is the function of the `n`-th formal derivative. -/
protected theorem iteratedDerivWithin (p : 𝕜[X]) (n : ℕ) {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s)
    {x : 𝕜} (hx : x ∈ s) :
    iteratedDerivWithin n (fun x ↦ p.eval x) s x = (derivative^[n] p).eval x := by
  have hp : ContDiff 𝕜 n fun x ↦ p.eval x := by simpa using p.contDiff_aeval (𝕜 := 𝕜) n
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hp.contDiffAt hx, Polynomial.iteratedDeriv]

/-- The `n`-th derivative of a polynomial function at `x` is `n !` times the Hasse derivative of
order `n` at `x`. -/
theorem iteratedDeriv_eq_factorial_mul_eval_hasseDeriv (p : 𝕜[X]) (n : ℕ) (x : 𝕜) :
    iteratedDeriv n (fun x ↦ p.eval x) x = n ! * (hasseDeriv n p).eval x := by
  rw [Polynomial.iteratedDeriv, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

/-- **The quotient rule for a rational function**: where `Q a ≠ 0`, the function `P / Q` has
derivative `W(Q, P) / Q²` at `a`, for `W(Q, P) = Q P' - Q' P` the Wronskian. -/
theorem hasDerivAt_eval_div_eval {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0) :
    HasDerivAt (fun x ↦ P.eval x / Q.eval x) ((wronskian Q P).eval a / Q.eval a ^ 2) a := by
  convert (P.hasDerivAt a).div (Q.hasDerivAt a) hQ using 1
  rw [wronskian]
  simp only [eval_sub, eval_mul]
  ring

/-- Near a point `a` where `Q a ≠ 0`, the function `P / Q` has derivative `W(Q, P) / Q²`. -/
theorem eventually_hasDerivAt_eval_div_eval {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0) :
    ∀ᶠ x in 𝓝 a, HasDerivAt (fun x ↦ P.eval x / Q.eval x)
      ((wronskian Q P).eval x / Q.eval x ^ 2) x :=
  (Q.differentiableAt.continuousAt.eventually_ne hQ).mono fun _ hx ↦ hasDerivAt_eval_div_eval hx

/-- Where `Q a ≠ 0`, the derivative `W(Q, P) / Q²` of the rational function `P / Q` is continuous
at `a`. -/
theorem continuousAt_eval_wronskian_div_eval_sq {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0) :
    ContinuousAt (fun x ↦ (wronskian Q P).eval x / Q.eval x ^ 2) a :=
  (wronskian Q P).differentiableAt.continuousAt.div (Q.differentiableAt.continuousAt.pow 2)
    (pow_ne_zero 2 hQ)

/-- If the polynomials `p s` have degree at most `n` for `s` near `t`, and each coefficient
`s ↦ (p s).coeff i` has derivative `p'.coeff i` at `t`, then `p'` has degree at most `n`. -/
theorem natDegree_le_of_hasDerivAt_coeff {p : 𝕜 → 𝕜[X]} {p' : 𝕜[X]} {t : 𝕜} {n : ℕ}
    (hn : ∀ᶠ s in 𝓝 t, (p s).natDegree ≤ n)
    (hp : ∀ i, HasDerivAt (fun s ↦ (p s).coeff i) (p'.coeff i) t) : p'.natDegree ≤ n :=
  -- The coefficients of `p'` above `n` are derivatives of functions vanishing near `t`.
  natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦
    (hp i).unique <| (hasDerivAt_const t (0 : 𝕜)).congr_of_eventuallyEq <|
      hn.mono fun _ hs ↦ coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi)

/-- **Derivative in a parameter of a polynomial family.** If the polynomials `p s` have degree at
most `n` for `s` near `t`, and each coefficient `s ↦ (p s).coeff i` has derivative `p'.coeff i` at
`t`, then for every `z` the value `s ↦ (p s).eval z` has derivative `p'.eval z` at `t`. -/
theorem hasDerivAt_eval_of_hasDerivAt_coeff {p : 𝕜 → 𝕜[X]} {p' : 𝕜[X]} {t : 𝕜} {n : ℕ}
    (hn : ∀ᶠ s in 𝓝 t, (p s).natDegree ≤ n)
    (hp : ∀ i, HasDerivAt (fun s ↦ (p s).coeff i) (p'.coeff i) t) (z : 𝕜) :
    HasDerivAt (fun s ↦ (p s).eval z) (p'.eval z) t := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_hasDerivAt_coeff hn hp))]
  exact (HasDerivAt.fun_sum fun i _ ↦ (hp i).mul_const (z ^ i)).congr_of_eventuallyEq <|
    hn.mono fun s hs ↦ eval_eq_sum_range' (Nat.lt_succ_of_le hs) z

/-- A rational function `p / q` of polynomials is differentiable on any set where `q` does not
vanish. -/
theorem differentiableOn_eval_div_eval {p q : 𝕜[X]} {s : Set 𝕜}
    (hq : ∀ z ∈ s, q.eval z ≠ 0) :
    DifferentiableOn 𝕜 (fun z ↦ p.eval z / q.eval z) s :=
  p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq

/-- The `n`-th derivative of a polynomial function at `0` is `n !` times the coefficient of
degree `n`. -/
theorem iteratedDeriv_eval_zero (p : 𝕜[X]) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) 0 = n ! * p.coeff n := by
  rw [iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

variable [CharZero 𝕜]

/-- If `f` agrees near `0` with the polynomial function of `p`, then the `n`-th Taylor coefficient
`f⁽ⁿ⁾(0) / n!` of `f` at `0` is the coefficient of degree `n` of `p`. -/
theorem iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq {f : 𝕜 → 𝕜} {p : 𝕜[X]}
    (h : f =ᶠ[nhds 0] fun x ↦ p.eval x) (n : ℕ) :
    iteratedDeriv n f 0 / n ! = p.coeff n := by
  rw [h.iteratedDeriv_eq, iteratedDeriv_eval_zero,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Let `Q` not vanish at `a`, and let `T` be the Taylor polynomial of order `m` of the rational
function `P / Q` at `a`. Then `T * Q` agrees with `P` to order `m` at `a`. -/
theorem X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0)
    (m : ℕ) :
    (X - C a) ^ m ∣ P - (∑ j ∈ range m,
      C (iteratedDeriv j (fun x ↦ P.eval x / Q.eval x) a / j !) * (X - C a) ^ j) * Q := by
  set g : 𝕜 → 𝕜 := fun x ↦ P.eval x / Q.eval x
  have hT (i : ℕ) (hi : i < m) :
      (hasseDeriv i (∑ j ∈ range m, C (iteratedDeriv j g a / j !) * (X - C a) ^ j)).eval a =
        iteratedDeriv i g a / i ! := by
    simp [← smul_eq_C_mul, eval_finsetSum, hi]
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro k hk
  rw [taylor_coeff, map_sub, hasseDeriv_mul, eval_sub, eval_finsetSum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_eq_zero]
  -- Leibniz's rule for `g * Q = P` near `a`, divided by `k !`.
  have hgQ : (g * fun x ↦ Q.eval x) =ᶠ[nhds a] fun x ↦ P.eval x := by
    filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne hQ] with x hx
    simp [g, div_mul_cancel₀ _ hx]
  have hP : ContDiff 𝕜 k fun x ↦ P.eval x := by simpa using P.contDiff_aeval (𝕜 := 𝕜) k
  have hQ' : ContDiff 𝕜 k fun x ↦ Q.eval x := by simpa using Q.contDiff_aeval (𝕜 := 𝕜) k
  have hg : ContDiffAt 𝕜 k g a := hP.contDiffAt.div hQ'.contDiffAt hQ
  have hL := hgQ.iteratedDeriv_eq k
  rw [← iteratedDerivWithin_univ, iteratedDerivWithin_mul (Set.mem_univ a) uniqueDiffOn_univ
    hg.contDiffWithinAt hQ'.contDiffAt.contDiffWithinAt,
    iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at hL
  simp only [iteratedDerivWithin_univ, iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at hL
  rw [← mul_right_inj' (Nat.cast_ne_zero.2 k.factorial_ne_zero : (k ! : 𝕜) ≠ 0), ← hL,
    mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [eval_mul, hT i (by omega), ← Nat.choose_mul_factorial_mul_factorial hik]
  have : (i ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  push_cast
  field_simp

end Polynomial

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A polynomial whose derivative is bounded in norm by `K` on a convex set is `K`-Lipschitz
there. -/
theorem lipschitzOnWith_eval_of_norm_derivative_le {q : 𝕜[X]} {s : Set 𝕜} {K : NNReal}
    (hs : Convex ℝ s) (hq : ∀ x ∈ s, ‖q.derivative.eval x‖ ≤ K) :
    LipschitzOnWith K (fun x ↦ q.eval x) s :=
  hs.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ q.differentiableAt)
    (fun x hx ↦ by simpa [← NNReal.coe_le_coe] using hq x hx)

end Polynomial

namespace TauCeti

open Polynomial Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If `g` is differentiable within `t` at `y` and agrees with a polynomial `P` on a set `u ⊆ t`
containing `y` at which `u` has unique derivatives, then its derivative within `t` at `y` is
`P' y`. -/
theorem derivWithin_eq_eval_derivative_of_eqOn {u t : Set 𝕜} {y : 𝕜} {g : 𝕜 → 𝕜} {P : 𝕜[X]}
    (hsub : u ⊆ t) (hu : UniqueDiffWithinAt 𝕜 u y) (hy : y ∈ u)
    (hg : DifferentiableWithinAt 𝕜 g t y) (hgP : EqOn g (fun z => P.eval z) u) :
    derivWithin g t y = P.derivative.eval y := by
  rw [← derivWithin_subset hsub hu hg, derivWithin_congr hgP (hgP hy),
    P.differentiableAt.derivWithin hu, Polynomial.deriv]

end TauCeti
