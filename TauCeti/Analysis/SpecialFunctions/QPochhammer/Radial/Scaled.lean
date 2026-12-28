/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Remainder

/-!
# The radial remainder of the infinite q-Pochhammer product at the scale of a Gaussian

Let `ζ` be a primitive `m`-th root of unity. The remainder `ψ_{w,ζ}(ν, ε)`
(`TauCeti.pochhammerRadialPsi`) of `log (q w exp (-ν ε / m); q)_∞` at `q = ζ exp (-ε / m)` has an
expansion in powers of `ε` whose coefficients are polynomials in the shift `ν`. In Laplace's method
for a `q`-series the shifts have size `ε ^ (-1 / 2)`. With `ε = t ^ 2` and `ν = v / t` the terms
`ε ^ (r - 1) ν ^ j` become `t ^ (2 (r - 1) - j) v ^ j`. Sorting them by the exponent of `t` gives

`ψ_{w,ζ}(v / t, t ^ 2) ∼ ∑_{p ≥ 1} d_p(v) t ^ p`

with polynomials `d_p` of degree at most `p + 2` and of the parity of `p`. There is no term with
`p = 0`, since the quadratic term in `ν` is not part of `ψ`.

The error of the truncation below `t ^ L` is `O((t (1 + ‖v‖) ^ 3) ^ L)`. The third power is the one
of the cubic term of `d_1`. So the expansion can be used for `‖v‖ = O(t ^ (-1 / 3))`.

## Main definitions

* `TauCeti.pochhammerRadialScaledCoeff m ζ w p`: the polynomial `d_p`.

## Main results

* `TauCeti.natDegree_pochhammerRadialScaledCoeff_le`: `d_p` has degree at most `p + 2`.
* `TauCeti.pochhammerRadialScaledCoeff_comp_neg_X`: `d_p(-v) = (-1) ^ p d_p(v)`.
* `IsPrimitiveRoot.exists_norm_pochhammerRadialPsi_div_sub_sum_le`: the expansion.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Proposition 2.2 and §4.2.
* M. Vlasenko and S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), 617–642; arXiv:1104.4008, Theorem 2.3.
-/

public section

open Finset
open scoped Polynomial

namespace TauCeti

variable {m : ℕ} {ζ w : ℂ}

/-- The coefficient `d_p` of `t ^ p` in the expansion of `ψ_{w,ζ}(v / t, t ^ 2)`, as a polynomial in
`v`. It collects the monomials `c ν ^ j` of the coefficients of `ε ^ (r - 1)` in the expansion of
`ψ_{w,ζ}(ν, ε)` with `2 (r - 1) - j = p`. Only `r ≤ p + 2` contributes, since `j ≤ r`. -/
noncomputable def pochhammerRadialScaledCoeff (m : ℕ) (ζ w : ℂ) (p : ℕ) : ℂ[X] :=
  ∑ r ∈ Icc 2 (p + 2), ∑ j ∈ range (r + 1) with p + j = 2 * (r - 1),
    Polynomial.monomial j ((pochhammerRadialCoeff m ζ w r).coeff j)

theorem pochhammerRadialScaledCoeff_def (m : ℕ) (ζ w : ℂ) (p : ℕ) :
    pochhammerRadialScaledCoeff m ζ w p =
      ∑ r ∈ Icc 2 (p + 2), ∑ j ∈ range (r + 1) with p + j = 2 * (r - 1),
        Polynomial.monomial j ((pochhammerRadialCoeff m ζ w r).coeff j) :=
  (rfl)

@[simp]
theorem pochhammerRadialScaledCoeff_zero_right (m : ℕ) (ζ w : ℂ) :
    pochhammerRadialScaledCoeff m ζ w 0 = 0 := by
  rw [pochhammerRadialScaledCoeff_def, zero_add, Icc_self, sum_singleton]
  refine sum_eq_zero fun j hj ↦ ?_
  obtain rfl : j = 2 := by simpa using (Finset.mem_filter.1 hj).2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_pochhammerRadialCoeff_two_le m ζ w).trans_lt one_lt_two), map_zero]

@[simp]
theorem pochhammerRadialScaledCoeff_zero_third (m : ℕ) (ζ : ℂ) (p : ℕ) :
    pochhammerRadialScaledCoeff m ζ 0 p = 0 := by
  simp [pochhammerRadialScaledCoeff_def]

/-- The polynomial `d_p` has degree at most `p + 2`. -/
theorem natDegree_pochhammerRadialScaledCoeff_le (m : ℕ) (ζ w : ℂ) (p : ℕ) :
    (pochhammerRadialScaledCoeff m ζ w p).natDegree ≤ p + 2 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (Polynomial.natDegree_monomial_le _).trans <| by
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hr hj
        omega

/-- The polynomial `d_p` has the parity of `p`. -/
theorem pochhammerRadialScaledCoeff_comp_neg_X (m : ℕ) (ζ w : ℂ) (p : ℕ) :
    (pochhammerRadialScaledCoeff m ζ w p).comp (-Polynomial.X) =
      (-1) ^ p * pochhammerRadialScaledCoeff m ζ w p := by
  simp only [pochhammerRadialScaledCoeff_def, Polynomial.comp, Polynomial.eval₂_finsetSum, mul_sum]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun j hj ↦ ?_
  have h : Even (p + j) := by
    rw [(Finset.mem_filter.1 hj).2]
    exact even_two_mul _
  have h1 : (-1 : ℂ[X]) ^ j = (-1) ^ p := by
    rcases Nat.even_or_odd p with hp | hp
    · rw [hp.neg_one_pow, ((Nat.even_add.1 h).1 hp).neg_one_pow]
    · rw [hp.neg_one_pow, (Nat.not_even_iff_odd.1 fun hj ↦ Nat.not_even_iff_odd.2 hp
        ((Nat.even_add.1 h).2 hj)).neg_one_pow]
  rw [Polynomial.eval₂_monomial, neg_pow, h1, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

/-- A term of the expansion in `ε` and `ν`, in terms of `t` and `v`. -/
private theorem pow_mul_eval_div {t : ℂ} (ht : t ≠ 0) {P : ℂ[X]} {r : ℕ} (hr : 2 ≤ r)
    (hP : P.natDegree ≤ r) (v : ℂ) :
    (t ^ 2) ^ (r - 1) * P.eval (v / t) =
      ∑ j ∈ range (r + 1), P.coeff j * v ^ j * t ^ (2 * (r - 1) - j) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ 2 * (r - 1) := by
    have := Finset.mem_range.1 hj
    omega
  rw [← pow_mul, ← Nat.sub_add_cancel hj, pow_add, div_pow, Nat.add_sub_cancel]
  field_simp

/-- The expansion in `ε` and `ν`, sorted by powers of `t`: the terms below `t ^ L`, and the
others. -/
private theorem sum_Icc_pow_mul_eval_eq {t : ℂ} (ht : t ≠ 0) (v : ℂ) (L : ℕ) :
    ∑ r ∈ Icc 2 (L + 2), (t ^ 2) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval (v / t) =
      ∑ p ∈ range L, (pochhammerRadialScaledCoeff m ζ w p).eval v * t ^ p +
        ∑ r ∈ Icc 2 (L + 2), ∑ j ∈ range (r + 1) with L ≤ 2 * (r - 1) - j,
          (pochhammerRadialCoeff m ζ w r).coeff j * v ^ j * t ^ (2 * (r - 1) - j) := by
  have h1 : ∀ r ∈ Icc 2 (L + 2),
      (t ^ 2) ^ (r - 1) * (pochhammerRadialCoeff m ζ w r).eval (v / t) =
        ∑ j ∈ range (r + 1) with 2 * (r - 1) - j < L,
          (pochhammerRadialCoeff m ζ w r).coeff j * v ^ j * t ^ (2 * (r - 1) - j) +
        ∑ j ∈ range (r + 1) with L ≤ 2 * (r - 1) - j,
          (pochhammerRadialCoeff m ζ w r).coeff j * v ^ j * t ^ (2 * (r - 1) - j) := fun r hr ↦ by
    rw [pow_mul_eval_div ht (Finset.mem_Icc.1 hr).1 (natDegree_pochhammerRadialCoeff_le ..)]
    simpa only [not_lt] using (sum_filter_add_sum_filter_not (range (r + 1))
      (fun j ↦ 2 * (r - 1) - j < L) _).symm
  rw [sum_congr rfl h1, sum_add_distrib]
  congr 1
  have h2 : ∀ p ∈ range L, (pochhammerRadialScaledCoeff m ζ w p).eval v * t ^ p =
      ∑ r ∈ Icc 2 (L + 2), ∑ j ∈ range (r + 1) with p + j = 2 * (r - 1),
        (pochhammerRadialCoeff m ζ w r).coeff j * v ^ j * t ^ (2 * (r - 1) - j) := fun p hp ↦ by
    rw [pochhammerRadialScaledCoeff_def, Polynomial.eval_finsetSum, sum_mul]
    refine (sum_congr rfl fun r _ ↦ ?_).trans (sum_subset
      (Icc_subset_Icc_right (by have := Finset.mem_range.1 hp; omega)) fun r hr hr' ↦ ?_)
    · rw [Polynomial.eval_finsetSum, sum_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.eval_monomial, ← (Finset.mem_filter.1 hj).2, Nat.add_sub_cancel]
    · refine sum_eq_zero fun j hj ↦ absurd hj ?_
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, not_and] at hr hr' ⊢
      omega
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have key (p : ℕ) : p + j = 2 * (r - 1) ↔ 2 * (r - 1) - j = p := by
    have := Finset.mem_range.1 hj
    have := (Finset.mem_Icc.1 hr).1
    omega
  simp only [key, sum_ite_eq, Finset.mem_range]

/-- The bound for a term with an exponent of `t` that is at least `L`. -/
private theorem norm_coeff_mul_pow_mul_pow_le {t R : ℝ} (ht : 0 < t) (hR : 1 ≤ R) {v : ℂ}
    (hX : t * (1 + ‖v‖) ^ 3 ≤ R) {L r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r)
    (hL : L ≤ 2 * (r - 1) - j) :
    ‖(pochhammerRadialCoeff m ζ w r).coeff j * v ^ j * (t : ℂ) ^ (2 * (r - 1) - j)‖ ≤
      ‖(pochhammerRadialCoeff m ζ w r).coeff j‖ * R ^ (2 * (r - 1)) *
        (t * (1 + ‖v‖) ^ 3) ^ L := by
  rcases Nat.eq_zero_or_pos (2 * (r - 1) - j) with h0 | hq
  · -- Only the quadratic term of the coefficient with `r = 2` has degree `0` in `t`.
    obtain ⟨rfl, rfl⟩ : r = 2 ∧ j = 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_pochhammerRadialCoeff_two_le m ζ w).trans_lt one_lt_two)]
    simp
  set q := 2 * (r - 1) - j
  have hy : 1 ≤ 1 + ‖v‖ := by simp
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖v‖ ^ j * t ^ q ≤ (1 + ‖v‖) ^ (3 * q) * t ^ q := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg v) (by simp) j).trans
          (pow_le_pow_right₀ hy (by omega))
    _ = (t * (1 + ‖v‖) ^ 3) ^ (q - L) * (t * (1 + ‖v‖) ^ 3) ^ L := by
        rw [← pow_add, Nat.sub_add_cancel hL, mul_pow, pow_mul]
        ring
    _ ≤ R ^ (2 * (r - 1)) * (t * (1 + ‖v‖) ^ 3) ^ L := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) hX _).trans (pow_le_pow_right₀ hR (by omega))

/-- **The expansion of the radial remainder at the scale of a Gaussian.** Let `ζ` be a primitive
`m`-th root of unity, `m ≠ 0`, and let `‖w‖ < 1`. For `0 < t ≤ 1` and `t (1 + ‖v‖) ^ 3 ≤ R`,
`ψ_{w,ζ}(v / t, t ^ 2)` agrees with `∑_{p < L} d_p(v) t ^ p` up to `C (t (1 + ‖v‖) ^ 3) ^ L`. The
condition `-Re v t / m ≤ -log ‖w‖ / 2` keeps the factors of the product away from `0`. -/
theorem _root_.IsPrimitiveRoot.exists_norm_pochhammerRadialPsi_div_sub_sum_le
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hw : ‖w‖ < 1) (L : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ v : ℂ, -(v.re * t / m) ≤ -Real.log ‖w‖ / 2 →
      t * (1 + ‖v‖) ^ 3 ≤ R →
        ‖pochhammerRadialPsi m ζ w (v / t) (t ^ 2) -
          ∑ p ∈ range L, (pochhammerRadialScaledCoeff m ζ w p).eval v * (t : ℂ) ^ p‖ ≤
            C * (t * (1 + ‖v‖) ^ 3) ^ L := by
  wlog hR : 1 ≤ R generalizing R
  · obtain ⟨C, hC₀, hC⟩ := this 1 le_rfl
    exact ⟨C, hC₀, fun t ht v hv hX ↦ hC t ht v hv (hX.trans (not_le.1 hR).le)⟩
  obtain ⟨C, hC₀, hC⟩ := exists_norm_pochhammerRadialPsi_sub_sum_le_of_norm_le hm hw
    (show 1 ≤ L + 2 by omega)
  refine ⟨C * R + ∑ r ∈ Icc 2 (L + 2), ∑ j ∈ range (r + 1) with L ≤ 2 * (r - 1) - j,
    ‖(pochhammerRadialCoeff m ζ w r).coeff j‖ * R ^ (2 * (r - 1)), by positivity,
    fun t ht v hv hX ↦ ?_⟩
  have ht₀ := ht.1
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₀.ne'
  have hre : (v / t).re * t ^ 2 / m = v.re * t / m := by
    rw [Complex.div_ofReal_re]
    field_simp
  have h := hC ζ hζ (t ^ 2) (by positivity) w (v / t) le_rfl (by rwa [hre])
  rw [Complex.ofReal_pow, sum_Icc_pow_mul_eval_eq ht', ← sub_sub] at h
  -- The error of the Bernoulli expansion in terms of `t (1 + ‖v‖) ^ 3`.
  have hpow : (t ^ 2) ^ (L + 2) * (1 + ‖v / t‖) ^ (L + 2 + 1) ≤
      R * (t * (1 + ‖v‖) ^ 3) ^ L := by
    have h1 : t * (1 + ‖v / t‖) ≤ 1 + ‖v‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht₀.le, mul_add, mul_one,
        mul_div_cancel₀ _ ht₀.ne']
      gcongr
      exact ht.2
    calc _ = t ^ (L + 1) * (t * (1 + ‖v / t‖)) ^ (L + 3) := by
          generalize 1 + ‖v / t‖ = y
          ring
      _ ≤ t ^ (L + 1) * (1 + ‖v‖) ^ (3 * (L + 1)) := by
          gcongr
          exact (pow_le_pow_left₀ (by positivity) h1 _).trans
            (pow_le_pow_right₀ (by simp) (by omega))
      _ = t * (1 + ‖v‖) ^ 3 * (t * (1 + ‖v‖) ^ 3) ^ L := by
          generalize 1 + ‖v‖ = y
          ring
      _ ≤ _ := by gcongr
  have htail := norm_sum_le_of_le (Icc 2 (L + 2)) fun r hr ↦
    norm_sum_le_of_le ((range (r + 1)).filter fun j ↦ L ≤ 2 * (r - 1) - j) fun j hj ↦
      norm_coeff_mul_pow_mul_pow_le (m := m) (ζ := ζ) (w := w) ht₀ hR hX (Finset.mem_Icc.1 hr).1
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
        (Finset.mem_filter.1 hj).2
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add
    (h.trans (?_ : _ ≤ C * R * (t * (1 + ‖v‖) ^ 3) ^ L)) htail).trans_eq ?_)
  swap
  · simp only [add_mul, sum_mul]
  rw [mul_assoc, mul_assoc]
  gcongr

end TauCeti
