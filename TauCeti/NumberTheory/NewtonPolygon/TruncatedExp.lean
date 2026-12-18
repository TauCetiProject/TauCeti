/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.Data.Nat.Factorial.Prime
import TauCeti.NumberTheory.NewtonPolygon.Mul
import TauCeti.NumberTheory.Padics.LogGauge

/-!
# Newton polygons of the truncated exponential and Schur's theorem

The truncated exponential `eₙ = 1 + x + x² / 2! + ⋯ + xⁿ / n!` in `ℚ[X]` is
`PowerSeries.trunc (n + 1) (PowerSeries.exp ℚ)`. Fix a prime `p` and let `v` be the `p`-adic
valuation on `ℚ` with real values. The coefficient point of `xʲ`, `j ≤ n`, is `(j, -v_p(j!))`.
Put `N_t = pᵗ ⌊n / pᵗ⌋`. By Legendre's formula `(p - 1) v_p(j!) = j - s_p(j)`, with `s_p` the
base-`p` digit sum, the line through `(N_t, -v_p(N_t!))` of slope
`σ_t = -(pᵗ - 1) / ((p - 1) pᵗ)` lies below every coefficient point and passes through
`(N_{t+1}, -v_p(N_{t+1}!))`. So on `[N_{t+1}, N_t]` the Newton polygon is that line, and every
Newton slope of `eₙ` is some `σ_t`; if `pᵏ ∣ n` then `N_t = n` for `t ≤ k`, so `t ≥ k`
(Coleman's computation).

The rational number `σ_t` has denominator `pᵗ`, and the multiplicity of a rational slope is a
multiple of its denominator (`Polynomial.den_dvd_count_newtonSlopes`). The slopes of a factor `g`
of `eₙ` are among those of `eₙ`, and their number is the degree of `g` since `g(0) ≠ 0`. Hence
`pᵏ ∣ deg g` whenever `pᵏ ∣ n`, so `n ∣ deg g`, and `eₙ` is irreducible over `ℚ` for `n ≥ 1`
(Schur's theorem). For `n = 0` the polynomial `e₀ = 1` is a unit.

## Main results

* `PowerSeries.coeff_trunc_exp`, `PowerSeries.natDegree_trunc_exp`: over a `ℚ`-algebra the
  coefficient of `xʲ` in `eₙ` is `1 / j!` for `j ≤ n` and `0` otherwise, and over a nontrivial
  `ℚ`-algebra `eₙ` has degree `n`.
* `PowerSeries.exists_eq_of_mem_newtonSlopes_trunc_exp`: if `pᵏ ∣ n`, every `p`-adic Newton
  slope of `eₙ` is `-(pᵗ - 1) / ((p - 1) pᵗ)` for some `t ≥ k`.
* `PowerSeries.dvd_natDegree_of_dvd_trunc_exp`: `n` divides the degree of every factor of `eₙ`
  in `ℚ[X]`, and so does every `pᵏ ∣ n` (`PowerSeries.pow_dvd_natDegree_of_dvd_trunc_exp`).
* `PowerSeries.irreducible_trunc_exp`: **Schur's theorem**, `eₙ` is irreducible over `ℚ` for
  `n ≥ 1`.

The proofs are adapted from `POLY/Irreducibility/Coleman.lean` of B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>).

## References

* R. F. Coleman, *On the Galois groups of the exponential Taylor polynomials*, Enseign. Math.
  33 (1987), 183–189.
* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Example 2.1.6, p. 51 (statement).
-/

public section

open Polynomial TauCeti
open scoped Nat

namespace PowerSeries

/-- The coefficients of the truncated exponential `1 + x + ⋯ + xⁿ / n!`: the coefficient of `xʲ`
is `1 / j!` for `j ≤ n` and `0` for `j > n`. -/
theorem coeff_trunc_exp {A : Type*} [Ring A] [Algebra ℚ A] (n j : ℕ) :
    (trunc (n + 1) (exp A)).coeff j = if j ≤ n then algebraMap ℚ A (1 / j !) else 0 := by
  simp [coeff_trunc, coeff_exp]

/-- Over a nontrivial `ℚ`-algebra, the truncated exponential `1 + x + ⋯ + xⁿ / n!` has degree
`n`. -/
theorem natDegree_trunc_exp {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A] (n : ℕ) :
    (trunc (n + 1) (exp A)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_) ?_
  · rw [coeff_trunc_exp, ite_eq_right (by exact_mod_cast hj.not_ge)]
  · rw [coeff_trunc_exp, ite_eq_left le_rfl, _root_.map_ne_zero]
    exact one_div_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)

/-- For `p > 0`, the rational number `-(pᵗ - 1) / ((p - 1) pᵗ)` has a denominator divisible by
`pᵗ`, since `pᵗ - 1` is prime to `pᵗ`. For `p = 1` the number is `0`. -/
private theorem pow_dvd_den_slope {p : ℕ} (hp : 0 < p) (t : ℕ) :
    p ^ t ∣ (-(((p : ℚ) ^ t - 1) / ((p - 1) * p ^ t))).den := by
  rcases (by omega : p = 1 ∨ 1 < p) with rfl | hp1
  · simp
  generalize hq : -(((p : ℚ) ^ t - 1) / ((p - 1) * p ^ t)) = q
  have hD : ((p : ℚ) - 1) * p ^ t ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp1
    positivity
  have hqD : q * (((p : ℚ) - 1) * p ^ t) = -((p : ℚ) ^ t - 1) := by
    rw [← hq, neg_mul, div_mul_cancel₀ _ hD]
  have h : ((p : ℚ) ^ t - 1) * q.den = -q.num * (((p : ℚ) - 1) * p ^ t) := by
    linear_combination (-(((p : ℚ) - 1) * p ^ t)) * Rat.mul_den_eq_num q + (q.den : ℚ) * hqD
  have hZ : ((p : ℤ) ^ t - 1) * q.den = -q.num * (((p : ℤ) - 1) * p ^ t) := by
    exact_mod_cast h
  have hdvd : (p : ℤ) ^ t ∣ ((p : ℤ) ^ t - 1) * q.den := ⟨-q.num * ((p : ℤ) - 1), by rw [hZ]; ring⟩
  have hcop : IsCoprime ((p : ℤ) ^ t) ((p : ℤ) ^ t - 1) := ⟨1, -1, by ring⟩
  exact_mod_cast hcop.dvd_of_dvd_mul_left hdvd

section Slopes

variable {p : ℕ} [Fact p.Prime]

/-- The `p`-adic valuation on `ℚ` is the restriction of `padicRealValuation p`. -/
private theorem comap_padicRealValuation_apply (x : ℚ) :
    (padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) x = padicRealValuation p (x : ℚ_[p]) :=
  -- `AddValuation.comap` is `Valuation.comap`, which evaluates by definition.
  (rfl)

/-- The coefficient of `xʲ`, `j ≤ n`, in the truncated exponential has `p`-adic valuation
`-v_p(j!)`. -/
private theorem addValuation_coeff_trunc_exp {n j : ℕ} (hj : j ≤ n) :
    (padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) ((trunc (n + 1) (exp ℚ)).coeff j) =
      ((-(multiplicity p j ! : ℝ) : ℝ) : WithTop ℝ) := by
  have hc : (trunc (n + 1) (exp ℚ)).coeff j = (j ! : ℚ)⁻¹ := by simp [coeff_trunc_exp, hj]
  rw [comap_padicRealValuation_apply, hc, padicRealValuation_ratCast (by positivity),
    padicValRat.inv, padicValRat.of_nat, Int.cast_neg, Int.cast_natCast]

/-- The line through `(N_t, -v_p(N_t!))`, `N_t = pᵗ ⌊n / pᵗ⌋`, of slope
`-(pᵗ - 1) / ((p - 1) pᵗ)` lies below the `p`-adic Newton polygon of the truncated exponential. -/
private theorem affine_le_newtonPolygon_trunc_exp (n t : ℕ) :
    (fun j : ℕ ↦ (((-(multiplicity p (p ^ t * (n / p ^ t))! : ℝ) +
      ((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t) * (p ^ t * (n / p ^ t) : ℕ)) +
        -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t)) * j : ℝ) : WithTop ℝ)) ≤
      (trunc (n + 1) (exp ℚ)).newtonPolygon
        ((padicRealValuation p).comap (algebraMap ℚ ℚ_[p])) := by
  have hp : p.Prime := Fact.out
  refine Polynomial.le_newtonPolygon (isConvexSeq_affine _ _) fun j ↦ ?_
  rcases le_or_gt j n with hj | hj
  · rw [addValuation_coeff_trunc_exp hj, WithTop.coe_le_coe]
    have hZ := hp.sub_one_mul_pow_mul_multiplicity_factorial_sub_le
      (Nat.div_le_div_right (c := p ^ t) hj)
    have hR : ((p : ℝ) - 1) * p ^ t * ((multiplicity p j ! : ℝ) -
        multiplicity p (p ^ t * (n / p ^ t))!) ≤
        ((p : ℝ) ^ t - 1) * ((j : ℝ) - p ^ t * (n / p ^ t : ℕ)) := by exact_mod_cast hZ
    have hD : (0 : ℝ) < ((p : ℝ) - 1) * p ^ t := by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      positivity
    have : (multiplicity p j ! : ℝ) - multiplicity p (p ^ t * (n / p ^ t))! ≤
        ((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t) * ((j : ℝ) - p ^ t * (n / p ^ t : ℕ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      linarith
    push_cast at this ⊢
    linarith
  · rw [coeff_trunc_exp, ite_eq_right hj.not_ge, AddValuation.map_zero]
    exact le_top

/-- On `[N_{t+1}, N_t]`, with `N_t = pᵗ ⌊n / pᵗ⌋` and `N_{t+1} = p^(t+1) ⌊⌊n / pᵗ⌋ / p⌋`, the
`p`-adic Newton polygon of the truncated exponential is the line of
`affine_le_newtonPolygon_trunc_exp`. -/
private theorem newtonPolygon_trunc_exp_eq {n t j : ℕ}
    (h1 : p ^ (t + 1) * (n / p ^ t / p) ≤ j) (h2 : j ≤ p ^ t * (n / p ^ t)) :
    (trunc (n + 1) (exp ℚ)).newtonPolygon ((padicRealValuation p).comap (algebraMap ℚ ℚ_[p]))
        j =
      (((-(multiplicity p (p ^ t * (n / p ^ t))! : ℝ) +
        ((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t) * (p ^ t * (n / p ^ t) : ℕ)) +
          -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t)) * j : ℝ) : WithTop ℝ) := by
  have hp : p.Prime := Fact.out
  have hle := affine_le_newtonPolygon_trunc_exp (p := p) n t
  have hN : p ^ t * (n / p ^ t) ≤ n := Nat.mul_div_le n _
  refine (Polynomial.isConvexSeq_newtonPolygon _ _).eq_affine_of_affine_le ?_ ?_ h1 h2 (hle j)
  · refine le_antisymm ((Polynomial.newtonPolygon_le _ _ _).trans_eq ?_) (hle _)
    rw [addValuation_coeff_trunc_exp ((h1.trans h2).trans hN), WithTop.coe_eq_coe]
    have hR : ((p : ℝ) - 1) * p ^ t * ((multiplicity p (p ^ t * (n / p ^ t))! : ℝ) -
        multiplicity p (p ^ (t + 1) * (n / p ^ t / p))!) =
        ((p : ℝ) ^ t - 1) *
          ((p : ℝ) ^ t * (n / p ^ t : ℕ) - p ^ (t + 1) * (n / p ^ t / p : ℕ)) := by
      exact_mod_cast hp.sub_one_mul_pow_mul_multiplicity_factorial_sub_eq t (n / p ^ t)
    have hD : ((p : ℝ) - 1) * p ^ t ≠ 0 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      positivity
    have key : (multiplicity p (p ^ t * (n / p ^ t))! : ℝ) -
        multiplicity p (p ^ (t + 1) * (n / p ^ t / p))! = ((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t) *
          (((p ^ t * (n / p ^ t) : ℕ) : ℝ) - (p ^ (t + 1) * (n / p ^ t / p) : ℕ)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hD]
      push_cast
      linear_combination hR
    linear_combination key
  · refine le_antisymm ((Polynomial.newtonPolygon_le _ _ _).trans_eq ?_) (hle _)
    rw [addValuation_coeff_trunc_exp hN, WithTop.coe_eq_coe]
    ring

/-- The unit edges of the `p`-adic Newton polygon of the truncated exponential in
`[N_{t+1}, N_t)` have slope `-(pᵗ - 1) / ((p - 1) pᵗ)`. -/
private theorem unitSlope_newtonPolygon_trunc_exp {n t j : ℕ}
    (h1 : p ^ (t + 1) * (n / p ^ t / p) ≤ j) (h2 : j < p ^ t * (n / p ^ t)) :
    unitSlope ((trunc (n + 1) (exp ℚ)).newtonPolygon
      ((padicRealValuation p).comap (algebraMap ℚ ℚ_[p]))) j =
      -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t)) := by
  rw [unitSlope_def, newtonPolygon_trunc_exp_eq h1 h2.le, newtonPolygon_trunc_exp_eq (by omega) h2,
    WithTop.untop₀_coe, WithTop.untop₀_coe]
  push_cast
  ring

/-- Coleman's description of the slopes of the truncated exponential for a prime `p`. -/
private theorem exists_eq_of_mem_newtonSlopes_trunc_exp_of_prime {n k : ℕ} (hk : p ^ k ∣ n)
    {m : ℝ} (hm : m ∈ (trunc (n + 1) (exp ℚ)).newtonSlopes
      ((padicRealValuation p).comap (algebraMap ℚ ℚ_[p]))) :
    ∃ t, k ≤ t ∧ m = -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj, rfl⟩ := (mem_newtonSlopes _ _).1 hm
  rw [finiteEdges_newtonPolygon _ _ fun _ ↦ (AddValuation.top_iff _).1, natDegree_trunc_exp,
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [coeff_trunc_exp])] at hj
  have hex : ∃ t, p ^ t * (n / p ^ t) ≤ j :=
    ⟨n, by rw [Nat.div_eq_of_lt (Nat.lt_pow_self hp.one_lt), mul_zero]; exact Nat.zero_le _⟩
  classical
  have hspec : p ^ Nat.find hex * (n / p ^ Nat.find hex) ≤ j := Nat.find_spec hex
  have hdvd (t : ℕ) (ht : t ≤ k) : p ^ t * (n / p ^ t) = n :=
    Nat.mul_div_cancel' ((pow_dvd_pow p ht).trans hk)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0, hdvd 0 (Nat.zero_le _)] at hspec
    exact absurd hj.2 (not_lt.2 hspec)
  have hlt : j < p ^ t * (n / p ^ t) := by
    by_contra! h
    exact Nat.find_min hex (by omega : t < Nat.find hex) h
  refine ⟨t, ?_, ?_⟩
  · by_contra! htk
    rw [ht, hdvd (t + 1) htk] at hspec
    exact absurd hj.2 (not_lt.2 hspec)
  · rw [ht, pow_succ, ← Nat.div_div_eq_div_mul, ← pow_succ] at hspec
    exact unitSlope_newtonPolygon_trunc_exp hspec hlt

end Slopes

/-- **The Newton slopes of the truncated exponential** (Coleman): let `v` be a valuation on `ℚ`
with real values that agrees with `padicValRat p` on the nonzero rationals. If `pᵏ` divides `n`,
every Newton slope of `1 + x + ⋯ + xⁿ / n!` is `-(pᵗ - 1) / ((p - 1) pᵗ)` for some `t ≥ k`.
For `n = 0` there are no slopes. Primality of `p` is not assumed: such a `v` exists for `p ≥ 2`
only when `p` is prime (`TauCeti.prime_of_forall_addValuation_eq_padicValRat`), and for `p ≤ 1`
it is trivial, every slope is `0`, and so is the value of the formula at `t = k`
(with `0 / 0 = 0`). -/
theorem exists_eq_of_mem_newtonSlopes_trunc_exp {p : ℕ} {v : AddValuation ℚ (WithTop ℝ)}
    (hv : ∀ x : ℚ, x ≠ 0 → v x = (((padicValRat p x : ℤ) : ℝ) : WithTop ℝ)) {n k : ℕ}
    (hk : p ^ k ∣ n) {m : ℝ} (hm : m ∈ (trunc (n + 1) (exp ℚ)).newtonSlopes v) :
    ∃ t, k ≤ t ∧ m = -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t)) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · have := Fact.mk (prime_of_forall_addValuation_eq_padicValRat hv hp2)
    obtain rfl : v = (padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) :=
      AddValuation.ext fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · rw [hv x hx, comap_padicRealValuation_apply, padicRealValuation_ratCast hx]
    exact exists_eq_of_mem_newtonSlopes_trunc_exp_of_prime hk hm
  -- For `p ≤ 1` the valuation vanishes on nonzero rationals, so the polygon is flat.
  have hv0 (x : ℚ) (hx : x ≠ 0) : v x = 0 := by
    rw [hv x hx]
    interval_cases p <;> simp [padicValRat_def, padicValInt]
  set f := trunc (n + 1) (exp ℚ)
  have hf0 : f ≠ 0 := fun h0 ↦ by
    simpa [f, coeff_trunc_exp] using congrArg (fun g : ℚ[X] ↦ g.coeff 0) h0
  have hflat := (forall_mem_newtonSlopes_eq_iff
    (by rw [hv0 _ (trailingCoeff_ne_zero.2 hf0)]; exact WithTop.zero_ne_top)
    (by rw [hv0 _ (leadingCoeff_ne_zero.2 hf0)]; exact WithTop.zero_ne_top) (m := 0)).2
  rw [hflat ⟨by simp [hv0 _ (trailingCoeff_ne_zero.2 hf0), hv0 _ (leadingCoeff_ne_zero.2 hf0)],
    fun j ↦ ?_⟩ m hm]
  · refine ⟨k, le_rfl, ?_⟩
    interval_cases p <;> rcases k with _ | k <;> simp
  · rcases eq_or_ne (f.coeff j) 0 with h | h
    · simp [h]
    · simp [hv0 _ (trailingCoeff_ne_zero.2 hf0), hv0 _ h]

/-- **Coleman's divisibility**: `n` divides the degree of every factor of
`1 + x + ⋯ + xⁿ / n!` in `ℚ[X]`. -/
theorem dvd_natDegree_of_dvd_trunc_exp {n : ℕ} {g : ℚ[X]} (hg : g ∣ trunc (n + 1) (exp ℚ)) :
    n ∣ g.natDegree := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hk ↦ ?_
  have := Fact.mk hp
  have hv0 : ∀ x, (padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) x = ⊤ → x = 0 :=
    fun _ ↦ (AddValuation.top_iff _).1
  have hf : trunc (n + 1) (exp ℚ) ≠ 0 := fun h0 ↦ by
    simpa [coeff_trunc_exp] using congrArg (fun f : ℚ[X] ↦ f.coeff 0) h0
  have hg0 : g.coeff 0 ≠ 0 := by
    obtain ⟨h, hgh⟩ := hg
    intro h0
    have := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hgh
    simp [coeff_trunc_exp, mul_coeff_zero, h0] at this
  rw [← tsub_zero g.natDegree, ← natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    (by simpa using hg0), ← card_newtonSlopes g _ hv0, ← Multiset.toFinset_sum_count_eq]
  refine Finset.dvd_sum fun σ hσ ↦ ?_
  obtain ⟨t, hkt, rfl⟩ := exists_eq_of_mem_newtonSlopes_trunc_exp_of_prime hk
    (Multiset.mem_of_le (newtonSlopes_le_of_dvd (newtonPolygon_ne_top_of_ne_zero hv0 hf) hg)
      (Multiset.mem_toFinset.1 hσ))
  have hden := den_dvd_count_newtonSlopes (f := g) (fun x hx ↦ by
      rw [comap_padicRealValuation_apply (p := p)]
      exact exists_int_padicRealValuation (by exact_mod_cast hx))
    (-(((p : ℚ) ^ t - 1) / ((p - 1) * p ^ t)))
  push_cast at hden
  exact (pow_dvd_pow p hkt).trans ((pow_dvd_den_slope hp.pos t).trans hden)

/-- **Degrees of factors of the truncated exponential**: if `pᵏ` divides `n`, then `pᵏ` divides
the degree of every factor of `1 + x + ⋯ + xⁿ / n!` in `ℚ[X]`. The number `p` need not be
prime. -/
theorem pow_dvd_natDegree_of_dvd_trunc_exp {p k n : ℕ} (hk : p ^ k ∣ n) {g : ℚ[X]}
    (hg : g ∣ trunc (n + 1) (exp ℚ)) : p ^ k ∣ g.natDegree :=
  hk.trans (dvd_natDegree_of_dvd_trunc_exp hg)

/-- **Schur's theorem on the truncated exponential**: `1 + x + ⋯ + xⁿ / n!` is irreducible over
`ℚ` for `n ≥ 1` (statement: Prasolov, Example 2.1.6, p. 51). At `n = 0` the polynomial is the
unit `1`. -/
theorem irreducible_trunc_exp {n : ℕ} (hn : 0 < n) :
    Irreducible (trunc (n + 1) (exp ℚ)) := by
  have hdeg := natDegree_trunc_exp (A := ℚ) n
  refine (irreducible_iff_lt_natDegree_lt (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega)
    fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hdeg; omega).2 fun g _ hg hgf ↦ ?_
  rw [Finset.mem_Ioc, hdeg] at hg
  have := Nat.le_of_dvd hg.1 (dvd_natDegree_of_dvd_trunc_exp hgf)
  omega

end PowerSeries
