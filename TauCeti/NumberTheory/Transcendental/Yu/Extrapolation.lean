/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Delta
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Delta
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.RingTheory.PowerSeries.GaussNorm.FiniteSum
import TauCeti.RingTheory.PowerSeries.HasseDeriv.GaussNorm
import TauCeti.NumberTheory.Padics.IntegerGrid
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Extrapolation of Yu's auxiliary functions

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function is split, according to the Kummer classes of its exponents, into functions of
the shape

`f(z; τ₀, τ) = ∑_l a_l (D⁽τ₀⁾ P_l)(z) ∏ i, Δ(w_{l i}; τ i) exp (z x_l)`,
`x_l = ∑ i, w_{l i} ℓ i`,

where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial polynomial, `D⁽τ₀⁾` is the
`τ₀`-th Hasse derivative and the `w_{l i}` are `p`-adic integers. Up to the unit factor
`q ^ (J τ₀)`, Yu's function `f_{J,t}(z, τ)` of (2.72) is of this shape: `l` runs over the exponent
vectors `λ` of the class `t`, `a_l = p⁽ᴶ⁾(λ)`, `P_l = Δ(q⁻ᴶ X + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`,
`w_{l i} = b_n λ_i - b_i λ_n` and `ℓ i = log (α_i ^ (p ^ κ) ζ ^ (r i)) / b_n`, so that
`x_l = ∑ i, γ_i log (α_i ^ (p ^ κ) ζ ^ (r i))` with Yu's `γ_i = λ_i - (b_i / b_n) λ_n`. Each step
of Yu's Lemma 2.3 assumes that these functions vanish on a grid of integers for all orders
`τ₀ + ∑ i, τ i ≤ T` and bounds them at every other `p`-adic integer, for the smaller orders, by
the Schwarz lemma; these upper bounds are then compared with Liouville-type lower bounds for
nonzero algebraic values. This file proves the upper bounds.

* **Transfer to the derivatives.** By the Leibniz rule, the `t`-th Hasse derivative of
  `z ↦ f(z; τ₀, τ)` at `b` is a combination of the sums
  `∑_l a_l (D⁽ᵘ⁺τ₀⁾ P_l)(b) ∏ i, Δ(w_{l i}; τ i) x_l ^ v exp (b x_l)` with `u + v = t`. The power
  `x_l ^ v` is a polynomial of degree `v` in `w_l`, and the products `∏ i, Δ(X i; k i)` with
  `∑ i, k i ≤ N` span the polynomials of total degree at most `N`
  (`Polynomial.Sequence.span_prod_aeval_X_eq_restrictTotalDegree` for
  `TauCeti.bakerDeltaSequence`). So the vanishing of `f(b; τ₀', τ')` for `τ₀' + ∑ i, τ' i ≤ T`
  makes these derivatives vanish whenever `t + τ₀ + ∑ i, τ i ≤ T`
  (`TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`).
* **Schwarz lemma.** If `‖x_l‖ c < p ^ (-1 / (p - 1))`, then `z ↦ f(z; τ₀, τ)` is the value of a
  power series restricted at `c` whose Gauss norm is at most `c⁻τ₀ A`, for any bound
  `‖a_l‖ ‖[Xʲ] P_l‖ cʲ ≤ A`, because `‖Δ(w; k)‖ ≤ 1` at `p`-adic integers `w`. The Schwarz lemma
  `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_prod_pow` then gives
  `‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A ∏_{b ∈ g} (‖z - b‖ / c) ^ (T + 1 - τ₀ - ∑ i, τ i)` on the closed disc of
  radius `c`. In Yu's normalization the radius `c` is `p ^ θ`, where the rescaled function
  `F_{J,t}(z, τ)` of (2.81) is normal.

On Yu's grid of the integers `0 ≤ j < N` not divisible by an auxiliary integer `q` prime to `p`,
the interpolation denominator is at most `‖⌊N / q⌋!‖ ^ (q - 1)`
(`PadicInt.norm_prod_filter_not_dvd_sub_le`), which gives the bound in the form of Yu's Lemma 1.2.

## Main results

* `TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`: the transfer of vanishing
  from the system `∑_l d_l ∏ i, Δ(w_{l i}; τ i)` to the system with the extra factors `x_l ^ v`.
* `TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`: the
  extrapolation bound on a closed disc, for an arbitrary finite set of vanishing points.
* `Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow`
  (in `TauCeti`): its explicit form on Yu's grid, at `p`-adic integers.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.4,
  (2.72), Lemma 2.3 and (2.80)–(2.85) in its proof, and Lemma 1.2.
-/

public section

open Finset NormedSpace Polynomial
open scoped Nat

namespace TauCeti

section Transfer

variable {F K : Type*} [Field F] [CharZero F] [CommRing K] [Algebra F K] {ι κ : Type*}
  [Fintype ι]

/-- The value at `w` of the product `∏ i, Δ(X i; τ i)` of Baker's binomial polynomials in separate
variables. -/
private theorem eval_prod_aeval_X_bakerDeltaSequence (w : ι → F) (τ : ι → ℕ) :
    MvPolynomial.eval w (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F)
      (bakerDeltaSequence F (one_ne_zero (α := ℤ)) (τ i))) =
      ∏ i, aeval (w i) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)) := by
  simp only [map_prod, MvPolynomial.eval_polynomial_aeval, MvPolynomial.eval_X,
    bakerDeltaSequence_apply, Int.cast_one, C_1, one_mul, comp_X, eval_map_algebraMap]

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
    simp only [eval_prod_aeval_X_bakerDeltaSequence]
    exact h τ (by simpa [Finsupp.degree_eq_sum] using hτ)
  rw [← hev]
  exact key hR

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
  -- the product `∏ i, Δ(X i; τ i)` has total degree at most `∑ i, τ i`
  have hdeg : (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι F)
      (bakerDeltaSequence F (one_ne_zero (α := ℤ)) (τ i))).totalDegree ≤ ∑ i, τ i := by
    rw [← MvPolynomial.mem_restrictTotalDegree,
      ← (bakerDeltaSequence F one_ne_zero).span_prod_aeval_X_eq_restrictTotalDegree
        fun k _ ↦ isUnit_leadingCoeff_bakerDeltaSequence F one_ne_zero k]
    exact Submodule.subset_span ⟨Finsupp.equivFunOnFinite.symm τ, by simp [Finsupp.degree_eq_sum],
      by simp⟩
  have h := hpow v _ (by grw [hdeg]; exact hτv)
  rwa [sum_congr rfl fun l _ ↦ by rw [eval_prod_aeval_X_bakerDeltaSequence]] at h

end Transfer

namespace Yu

/-- The weighted coefficients at radius `c` of `r b D⁽τ₀⁾ P`, with `‖r‖ ≤ 1`, are at most `c⁻τ₀`
times any common bound for those of `b P`. -/
private theorem norm_coeff_C_mul_hasseDeriv_mul_pow_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {c : ℝ} (hc : 0 < c) {r b : K} (hr : ‖r‖ ≤ 1) {P : K[X]} {A : ℝ}
    (hA : ∀ j, ‖b‖ * ‖P.coeff j‖ * c ^ j ≤ A) (τ₀ j : ℕ) :
    ‖(C (b * r) * hasseDeriv τ₀ P).coeff j‖ * c ^ j ≤ c⁻¹ ^ τ₀ * A := by
  have hD := PowerSeries.norm_coeff_hasseDeriv_mul_pow_le (P : PowerSeries K) hc τ₀ j
  rw [PowerSeries.hasseDeriv_coe, Polynomial.coeff_coe, Polynomial.coeff_coe] at hD
  rw [coeff_C_mul, norm_mul, norm_mul, mul_assoc]
  calc ‖b‖ * ‖r‖ * (‖(hasseDeriv τ₀ P).coeff j‖ * c ^ j)
      ≤ ‖b‖ * 1 * (c⁻¹ ^ τ₀ * (‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀))) := by gcongr
    _ = c⁻¹ ^ τ₀ * (‖b‖ * ‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀)) := by ring
    _ ≤ c⁻¹ ^ τ₀ * A := by gcongr; exact hA _

/-- Points `b` outside the closed disc of radius `c` only weaken the Schwarz bound: at a point `z`
of the disc, their factors `‖z - b‖ / c` are at least `1`. -/
private theorem prod_filter_norm_le_div_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {c : ℝ} (hc : 0 < c) {z : K} (hz : ‖z‖ ≤ c) (g : Finset K) (M : ℕ) :
    ∏ b ∈ g.filter (‖·‖ ≤ c), (‖z - b‖ / c) ^ M ≤ ∏ b ∈ g, (‖z - b‖ / c) ^ M := by
  refine prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ ↦ by positivity)
    fun b hb hbc ↦ one_le_pow₀ ((one_le_div hc).2 ?_)
  have hcb : c < ‖b‖ := lt_of_not_ge fun h ↦ hbc (mem_filter.2 ⟨hb, h⟩)
  have hb := IsUltrametricDist.norm_add_le_max z (b - z)
  rw [add_sub_cancel, norm_sub_rev] at hb
  rcases le_max_iff.1 hb with h | h <;> linarith

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {ι κ : Type*} [Fintype ι]

omit [Algebra ℚ K] [CompleteSpace K] in
/-- If Yu's auxiliary functions `f(b; τ₀, τ)` vanish at a point `b` for `τ₀ + ∑ i, τ i ≤ T`, then
the Leibniz expansion at `b` of the `t`-th Hasse derivative of `z ↦ f(z; τ₀, τ)` vanishes as soon
as `t + τ₀ + ∑ i, τ i ≤ T`. -/
private theorem sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero {s : Finset κ}
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K} {a : κ → K} {P : κ → K[X]} {T : ℕ} {b : K}
    (hzero : ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} {t : ℕ} (ht : t + (τ₀ + ∑ i, τ i) ≤ T) :
    ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (C (a l * algebraMap ℚ_[p] K
        (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))) *
          hasseDeriv τ₀ (P l))).eval b *
        ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) ^ uv.2 / uv.2 !) *
        exp ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) * b) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun uv huv ↦ ?_
  rw [mem_antidiagonal] at huv
  -- the coefficients `d_l` of the order-`(uv.1 + τ₀)` system at `b`
  set d : κ → K := fun l ↦ a l * (hasseDeriv (uv.1 + τ₀) (P l)).eval b *
    exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) with hd_def
  have hd := sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero
    (fun l i ↦ (w l i : ℚ_[p])) ℓ d (N := T - (uv.1 + τ₀)) (fun τ' hτ' ↦ by
      rw [← hzero (uv.1 + τ₀) τ' (by omega)]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [hd_def]
      ring) τ uv.2 (by omega)
  refine Eq.trans ?_ (mul_eq_zero_of_right ((uv.1 + τ₀).choose uv.1 * (uv.2 ! : K)⁻¹) hd)
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  -- `D⁽ᵘ⁾ D⁽τ₀⁾ = (u + τ₀).choose u • D⁽ᵘ⁺τ₀⁾`
  have h := LinearMap.congr_fun (hasseDeriv_comp uv.1 τ₀) (P l)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [← smul_eq_C_mul, map_smul, h, eval_smul, eval_smul, nsmul_eq_mul, smul_eq_mul, hd_def,
    mul_comm _ b]
  ring

/-- **The extrapolation bound for Yu's auxiliary functions.** Consider, for `τ₀ ∈ ℕ` and
`τ ∈ ℕ ^ ι`, the functions

`f(z; τ₀, τ) = ∑_l a_l (D⁽τ₀⁾ P_l)(z) ∏ i, Δ(w_{l i}; τ i) exp (z x_l)`,
`x_l = ∑ i, w_{l i} ℓ i`,

where the `w_{l i}` are `p`-adic integers, `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial
polynomial, `D⁽τ₀⁾` is the `τ₀`-th Hasse derivative and the polynomials `P_l` satisfy
`‖a_l‖ ‖[Xʲ] P_l‖ cʲ ≤ A`. Suppose that `‖x_l‖ c < p ^ (-1 / (p - 1))`, so that the
exponentials converge on the closed disc of radius `c`, and that `f(b; τ₀, τ) = 0` for every
point `b` of a finite set `g` and every `(τ₀, τ)` with `τ₀ + ∑ i, τ i ≤ T`. Then at every point
`z` of the disc,

`‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A ∏_{b ∈ g} (‖z - b‖ / c) ^ (T + 1 - τ₀ - ∑ i, τ i)`.

The exponent is a truncated subtraction. Points of `g` outside the disc contribute factors at
least `1`, so only the vanishing at the points of the disc matters. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le {s : Finset κ}
    {c : ℝ} (hc : 0 < c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A)
    {g : Finset K} {T : ℕ}
    (hzero : ∀ b ∈ g, ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) {z : K} (hz : ‖z‖ ≤ c) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval z *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * ∏ b ∈ g, (‖z - b‖ / c) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  set x : κ → K := fun l ↦ ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i
  set δ : κ → K := fun l ↦
    algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))
    with hδ_def
  -- the function `z ↦ f(z; τ₀, τ)` is the value of the power series `F`, restricted at `c`
  set Q : κ → K[X] := fun l ↦ C (a l * δ l) * hasseDeriv τ₀ (P l) with hQ_def
  set F : PowerSeries K :=
    ∑ l ∈ s, ((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)
    with hF_def
  have hterm (l : κ) (hl : l ∈ s) :
      (((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)).IsRestricted
        c :=
    (PowerSeries.isRestricted_polynomial _).mul
      (PowerSeries.isRestricted_rescale_exp hc.le (hx l hl))
  have hF : F.IsRestricted c := MvPowerSeries.IsRestricted.sum hterm
  -- the values of its Hasse derivatives, by the Leibniz rule
  have heval (t : ℕ) {y : K} (hy : ‖y‖ ≤ c) : (PowerSeries.hasseDeriv t F).evalAt y =
      ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (Q l)).eval y *
        (x l ^ uv.2 / uv.2 !) * exp (x l * y) := by
    rw [hF_def, map_sum, PowerSeries.IsRestricted.evalAt_sum _
      (fun l hl ↦ (hterm l hl).hasseDeriv t) hy]
    exact sum_congr rfl fun l hl ↦ PowerSeries.evalAt_hasseDeriv_coe_mul_rescale_exp (p := p) _
      ((norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
        (hx l hl))) t
  have hFz : F.evalAt z = ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval z * δ l * exp (z * x l) := by
    rw [← LinearMap.id_apply (R := K) F, ← PowerSeries.hasseDeriv_zero, heval 0 hz]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.antidiagonal_zero, sum_singleton, hasseDeriv_zero', hQ_def, eval_mul, eval_C,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_comm (x l) z]
    ring
  -- its Gauss norm is at most `c⁻τ₀ A`, since `‖Δ(w; k)‖ ≤ 1` for `p`-adic integers `w`
  have hδ (l : κ) : ‖δ l‖ ≤ 1 := by
    rw [hδ_def, norm_algebraMap', norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      simpa using (w l i).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (τ i) 1 0
  have hgauss : F.gaussNorm norm c ≤ c⁻¹ ^ τ₀ * A := by
    rw [PowerSeries.gaussNorm_eq]
    exact ciSup_le fun n ↦ PowerSeries.norm_coeff_sum_mul_pow_le s _ n (by positivity)
      fun l hl ↦ PowerSeries.norm_coeff_coe_mul_rescale_exp_mul_pow_le hc.le
        (norm_coeff_C_mul_hasseDeriv_mul_pow_le hc (hδ l) (hA l hl) τ₀) (hx l hl).le n
  -- its Hasse derivatives of order `t ≤ T - τ₀ - ∑ i, τ i` vanish at the points of `g` in the
  -- disc, so the Schwarz lemma applies with multiplicity `T + 1 - τ₀ - ∑ i, τ i` at each of them
  have h := hF.norm_evalAt_le_gaussNorm_mul_prod_pow (L := K) hc (s := g.filter (‖·‖ ≤ c))
    (fun b hb ↦ (mem_filter.1 hb).2) (T := fun _ ↦ T + 1 - (τ₀ + ∑ i, τ i))
    (fun b hb t ht ↦ (heval t (mem_filter.1 hb).2).trans
      (sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero (hzero b (mem_filter.1 hb).1)
        (by omega))) hz
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hFz] at h
  exact h.trans (mul_le_mul hgauss (prod_filter_norm_le_div_pow_le hc hz g _)
    (prod_nonneg fun _ _ ↦ by positivity) (by positivity))

/-- **The extrapolation bound for Yu's auxiliary functions on Yu's grid.** In the setting of
`TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`, let `c ≥ 1` and
let `q` be a positive integer prime to `p`. If `f(j; τ₀, τ) = 0` at every integer `0 ≤ j < N` not
divisible by `q`, a grid of `S` points, and for every `(τ₀, τ)` with `τ₀ + ∑ i, τ i ≤ T`, then at
every `p`-adic integer `z`

`‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ (T + 1 - τ₀ - ∑ i, τ i)`.

The exponents are truncated subtractions. For Yu's grid of the integers in `[1, R]` prime to a
prime `q ≠ p` take `N = R + 1`. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow
    {s : Finset κ} {c : ℝ} (hc : 1 ≤ c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) {q : ℕ} (hq : p.Coprime q)
    {N T : ℕ}
    (hzero : ∀ j < N, ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (j : K) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp ((j : K) * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) (z : ℤ_[p]) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (algebraMap ℚ_[p] K z) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (algebraMap ℚ_[p] K z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * (‖((N / q)! : ℤ_[p])‖ ^ (q - 1) /
        c ^ ((range N).filter (¬q ∣ ·)).card) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hinj : Set.InjOn (Nat.cast : ℕ → K) ((range N).filter (¬q ∣ ·) : Set ℕ) :=
    Nat.cast_injective.injOn
  have hdist (j : ℕ) : ‖algebraMap ℚ_[p] K z - j‖ = ‖z - j‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), ← PadicInt.coe_natCast, ← map_sub,
      ← PadicInt.coe_sub, norm_algebraMap', ← PadicInt.norm_def]
  have h := norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le
    (zero_lt_one.trans_le hc) hx hA₀ hA
    (g := ((range N).filter (¬q ∣ ·)).image (Nat.cast : ℕ → K))
    (fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      rw [mem_filter, mem_range] at hj
      exact hzero j hj.1 hj.2) τ₀ τ ((PadicInt.norm_algebraMap_le_one z).trans hc)
  rw [prod_image hinj] at h
  simp only [hdist] at h
  rw [prod_pow, prod_div_distrib, prod_const, ← norm_prod] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  gcongr
  exact PadicInt.norm_prod_filter_not_dvd_sub_le z hq N

end Yu

end TauCeti
