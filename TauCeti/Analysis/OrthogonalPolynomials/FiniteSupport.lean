/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence

/-!
# Orthogonal polynomials of a measure with finite support

Let `μ` be a measure on `ℝ` with finite moments whose support has `g` points, for instance the
spectral measure of a Hermitian matrix at a vector, which has finitely many atoms. The
Gram–Schmidt recursion defining the monic orthogonal polynomials `monic μ n` is total, but only
the polynomials of degree at most `g` are orthogonal polynomials in the usual sense: `monic μ g`
vanishes on the support, and past it the recursion produces junk values. This file computes them
and proves that the finite system `monic μ 0, …, monic μ g` still obeys the three-term
recurrence:

* the squared norm `h_n = ⟨p_n, p_n⟩` of `p_n = monic μ n` is positive for `n < g` and `0` for
  `n ≥ g`; hence `α_n = 0`, `β_n = 0` and `orthonormal μ n = 0` for `n ≥ g`, while `β_n > 0` for
  `1 ≤ n < g`;
* `p_{n+1} = (x - α_n) p_n - β_n p_{n-1}` for `n < g`, including the step to `p_g`
  (`monic_succ_of_lt_encard`, the monic case of `IsOrthogonal.X_mul_eq_of_lt_encard`);
* the orthonormal polynomials `q_n` satisfy `x q_n = √β_{n+1} q_{n+1} + α_n q_n + √β_n q_{n-1}`
  for `n + 1 < g`, and at every point of the support for every `n`;
* so `p_n` is the recurrence polynomial `monicThreeTerm α β n` for `n ≤ g`; by
  `charpoly_orthonormalJacobiMatrix_of_le_encard` it is then also the characteristic polynomial of
  the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`.

For an orthogonality measure (infinite support) these hold in every degree, and give
`beta_pos`, `monic_add_two`, `monic_eq_monicThreeTerm` and `X_mul_orthonormal`.

## Main results

* `normSq_monic_eq_zero_iff`, `normSq_monic_pos_iff`: `h_n = 0` iff `g ≤ n`.
* `alpha_eq_zero_of_encard_le`, `beta_eq_zero_of_encard_le`, `orthonormal_eq_zero_of_encard_le`:
  the junk values past the size of the support.
* `beta_pos_of_lt_encard`: `β_{n+1} > 0` for `n + 1 < g`.
* `monic_succ_of_lt_encard`: the finite three-term recurrence.
* `monic_eq_monicThreeTerm_of_le_encard`: `p_n` is the recurrence polynomial for `n ≤ g`.
* `orthonormal_one`: `q_1 = (x - α_0) / √(h_0 β_1)`.
* `X_mul_orthonormal_of_lt_encard`, `eval_X_mul_orthonormal_of_mem_support`: the finite
  orthonormal recurrence, and its values on the support.
* `beta_pos`, `monic_one_eq_X_sub_C_alpha`, `monic_add_two`, `monic_eq_monicThreeTerm`,
  `X_mul_orthonormal`: the case of an orthogonality measure.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.1, p. 18.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.2.1, p. 22.
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (2.4)–(2.5), pp. 480–482.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.1 and Theorems 1.27 and 1.29.
* *NIST Digital Library of Mathematical Functions*, §18.2(iv), 18.2.11_4–18.2.11_8.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

section FiniteMoments

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-! ## The squared norms and the junk values -/

/-- **Vanishing of the squared norms.** For a measure with finite moments, the squared norm
`h_n = ⟨p_n, p_n⟩` of `p_n = monic μ n` vanishes exactly when the support of `μ` has at most `n`
points. -/
theorem normSq_monic_eq_zero_iff {n : ℕ} :
    normSq μ (monic μ) n = 0 ↔ μ.support.encard ≤ n := by
  refine ⟨fun h ↦ not_lt.1 fun hlt ↦
    (pairing_monic_self_pos hint hlt).ne' ((normSq_def ..).symm.trans h), fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, μ.support.encard = N :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h) |>.imp fun _ h ↦
      h.symm
  refine normSq_monic_eq_zero_of_le hint ?_ (by exact_mod_cast hN ▸ h)
  rw [normSq_def]
  exact (pairing_self_eq_zero_iff hint).2 fun x hx ↦ eval_monic_eq_zero_of_mem_support hint hN hx

/-- **Positivity of the squared norms.** For a measure with finite moments, the squared norm `h_n`
of `monic μ n` is positive exactly when the support of `μ` has more than `n` points. -/
theorem normSq_monic_pos_iff {n : ℕ} :
    0 < normSq μ (monic μ) n ↔ (n : ℕ∞) < μ.support.encard := by
  rw [(normSq_nonneg μ (monic μ) n).lt_iff_ne', ne_eq, normSq_monic_eq_zero_iff hint, not_le]

/-- Past the size of the support, the recurrence coefficient `α_n = h'_n / h_n` is the junk
value `0`. -/
theorem alpha_eq_zero_of_encard_le {n : ℕ} (hn : μ.support.encard ≤ n) : alpha μ n = 0 := by
  rw [alpha_def, (normSq_monic_eq_zero_iff hint).2 hn, div_zero]

/-- From the size of the support on, the recurrence coefficient `β_n` is `0`. -/
theorem beta_eq_zero_of_encard_le {n : ℕ} (hn : μ.support.encard ≤ n) : beta μ n = 0 := by
  rw [beta_def, (normSq_monic_eq_zero_iff hint).2 hn, zero_div, ite_self]

/-- **Positivity of `β_{n+1}` below the size of the support.** For a measure with finite moments
whose support has more than `n + 1` points, `β_{n+1} = h_{n+1} / h_n > 0`. -/
theorem beta_pos_of_lt_encard {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    0 < beta μ (n + 1) := by
  rw [beta_succ]
  exact div_pos ((normSq_monic_pos_iff hint).2 hn)
    ((normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 n.le_succ).trans_lt hn))

/-- From the size of the support on, the orthonormal polynomial is the junk value `0`. -/
theorem orthonormal_eq_zero_of_encard_le {n : ℕ} (hn : μ.support.encard ≤ n) :
    orthonormal μ n = 0 := by
  rw [orthonormal_def, (normSq_monic_eq_zero_iff hint).2 hn, Real.sqrt_zero, inv_zero, C_0,
    zero_mul]

/-! ## The finite three-term recurrence -/

/-- **The finite three-term recurrence** (Meurant–Strakoš, (2.4)). For a measure with finite
moments whose support has more than `n` points,
`monic μ (n + 1) = (X - α_n) monic μ n - β_n monic μ (n - 1)`; for `n = 0` the last term is `0`,
as `β_0 = 0`. The step to the polynomial `monic μ g` of the size `g` of a finite support, which
vanishes on the support, is included. This is the monic case of
`IsOrthogonal.X_mul_eq_of_lt_encard`. -/
theorem monic_succ_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ (n + 1) =
      (X - C (alpha μ n)) * monic μ n - C (beta μ n) * monic μ (n - 1) := by
  have h := (isOrthogonal_monic hint).X_mul_eq_of_lt_encard hint hn
  rw [recA_monic, recB_monic, recC_monic, C_1, one_mul] at h
  linear_combination -h

/-- **The monic orthogonal polynomials of a finite support are recurrence polynomials.** For a
measure with finite moments whose support has at least `n` points,
`monic μ n = monicThreeTerm (alpha μ) (beta μ) n`. -/
theorem monic_eq_monicThreeTerm_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    monic μ n = monicThreeTerm (alpha μ) (beta μ) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [monic_zero, monicThreeTerm_zero]
  | one =>
    have h0 : ((0 : ℕ) : ℕ∞) < μ.support.encard := (Nat.cast_lt.2 zero_lt_one).trans_le hn
    rw [monic_succ_of_lt_encard hint h0, beta_zero, monic_zero, monicThreeTerm_one]
    simp
  | more n ih₀ ih₁ =>
    have hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard :=
      (Nat.cast_lt.2 (n + 1).lt_succ_self).trans_le hn
    rw [monic_succ_of_lt_encard hint hlt, Nat.add_sub_cancel, monicThreeTerm_add_two,
      ih₁ hlt.le, ih₀ ((Nat.cast_le.2 n.le_succ).trans hlt.le)]

/-- For a measure with finite moments, the orthonormal polynomial of degree `1` is
`q_1 = (x - α_0) / √(h_0 β_1)`. If the support has at most one point, both sides are `0`. -/
theorem orthonormal_one :
    orthonormal μ 1 =
      C (√(normSq μ (monic μ) 0 * beta μ 1))⁻¹ * (X - C (alpha μ 0)) := by
  rcases le_or_gt μ.support.encard ((1 : ℕ) : ℕ∞) with h | h
  · -- `h_1 = 0`, so both sides vanish
    have h1 := (normSq_monic_eq_zero_iff hint).2 h
    rw [orthonormal_eq_zero_of_encard_le hint h, beta_succ, h1, zero_div, mul_zero,
      Real.sqrt_zero, inv_zero, C_0, zero_mul]
  · have h0 : 0 < normSq μ (monic μ) 0 :=
      (normSq_monic_pos_iff hint).2 ((Nat.cast_lt.2 zero_lt_one).trans h)
    have hm := monic_succ_of_lt_encard hint (n := 0) ((Nat.cast_lt.2 zero_lt_one).trans h)
    rw [beta_zero, C_0, zero_mul, sub_zero, monic_zero, mul_one] at hm
    rw [orthonormal_def, hm, beta_succ, mul_div_cancel₀ _ h0.ne']

/-! ## The finite orthonormal recurrence -/

/-- Below the size of the support, `monic μ n = √h_n q_n`. -/
private theorem monic_eq_C_sqrt_mul_orthonormal {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ n = C √(normSq μ (monic μ) n) * orthonormal μ n := by
  rw [orthonormal_def, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ((normSq_monic_pos_iff hint).2 hn)).ne', C_1, one_mul]

/-- The coefficient of `q_{n-1}` in the orthonormal recurrence: below the size of the support,
`β_n √h_{n-1} / √h_n = √β_n`. -/
private theorem inv_sqrt_mul_beta_mul_sqrt {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (√(normSq μ (monic μ) n))⁻¹ * (beta μ n * √(normSq μ (monic μ) (n - 1))) = √(beta μ n) := by
  rcases n with _ | i
  · simp
  have hpos : 0 < normSq μ (monic μ) i :=
    (normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 i.le_succ).trans_lt hn)
  rw [beta_succ, Nat.add_sub_cancel]
  -- with `h_{i+1} = s²` and `h_i = t²`, this is `s⁻¹ (s²/t²) t = s/t`
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 ≤ s ∧ normSq μ (monic μ) (i + 1) = s ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (normSq_nonneg _ _ _)).symm⟩
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ normSq μ (monic μ) i = t ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, (Real.sq_sqrt hpos.le).symm⟩
  rw [hs, ht, ← div_pow, Real.sqrt_sq hs0, Real.sqrt_sq ht0.le,
    Real.sqrt_sq (div_nonneg hs0 ht0.le)]
  rcases hs0.eq_or_lt with rfl | hs0
  · simp
  field_simp

/-- The orthonormal recurrence below the size of the support, with the top term left as
`monic μ (n + 1) / √h_n`, which also covers the step to the size of a finite support. -/
private theorem X_mul_orthonormal_eq {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    X * orthonormal μ n = C (√(normSq μ (monic μ) n))⁻¹ * monic μ (n + 1) +
      C (alpha μ n) * orthonormal μ n + C √(beta μ n) * orthonormal μ (n - 1) := by
  have hm := monic_succ_of_lt_encard hint hn
  have he := monic_eq_C_sqrt_mul_orthonormal hint
    (n := n - 1) ((Nat.cast_le.2 (n.sub_le 1)).trans_lt hn)
  rw [orthonormal_def μ n, ← inv_sqrt_mul_beta_mul_sqrt hint hn, C_mul, C_mul]
  linear_combination (-C (√(normSq μ (monic μ) n))⁻¹) * hm +
    C (√(normSq μ (monic μ) n))⁻¹ * C (beta μ n) * he

/-- **The finite orthonormal recurrence** (Meurant–Strakoš, (2.5)). For a measure with finite
moments whose support has more than `n + 1` points, the orthonormal polynomials satisfy
`x q_n = √β_{n+1} q_{n+1} + α_n q_n + √β_n q_{n-1}`; for `n = 0` the last term is `0`, as
`β_0 = 0`. -/
theorem X_mul_orthonormal_of_lt_encard {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    X * orthonormal μ n = C √(beta μ (n + 1)) * orthonormal μ (n + 1) +
      C (alpha μ n) * orthonormal μ n + C √(beta μ n) * orthonormal μ (n - 1) := by
  rw [X_mul_orthonormal_eq hint ((Nat.cast_le.2 n.le_succ).trans_lt hn),
    monic_eq_C_sqrt_mul_orthonormal hint hn, ← mul_assoc, ← C_mul, beta_succ,
    Real.sqrt_div (normSq_nonneg _ _ _), inv_mul_eq_div]

/-- **The orthonormal recurrence on the support.** For a measure with finite moments, the values
of the orthonormal polynomials at every point of the support satisfy
`x q_n(x) = √β_{n+1} q_{n+1}(x) + α_n q_n(x) + √β_n q_{n-1}(x)`, for every `n`. At `n + 1 = g`,
the size of a finite support, the polynomial identity fails, as `q_g = 0` while `monic μ g` is
not `0`, but `monic μ g` vanishes on the support; past `g` both sides are `0`. -/
theorem eval_X_mul_orthonormal_of_mem_support (n : ℕ) {x : ℝ} (hx : x ∈ μ.support) :
    (X * orthonormal μ n).eval x =
      (C √(beta μ (n + 1)) * orthonormal μ (n + 1) + C (alpha μ n) * orthonormal μ n +
        C √(beta μ n) * orthonormal μ (n - 1)).eval x := by
  rcases lt_or_ge ((n + 1 : ℕ) : ℕ∞) μ.support.encard with h | h
  · rw [X_mul_orthonormal_of_lt_encard hint h]
  rcases lt_or_ge (n : ℕ∞) μ.support.encard with h' | h'
  · -- `n + 1 = g`: `q_{n+1} = 0`, `β_{n+1} = 0` and `monic μ (n + 1)` vanishes on the support
    have hN : μ.support.encard = (n + 1 : ℕ) :=
      le_antisymm h (by exact_mod_cast Order.add_one_le_of_lt h')
    rw [X_mul_orthonormal_eq hint h', orthonormal_eq_zero_of_encard_le hint h,
      beta_eq_zero_of_encard_le hint h]
    simp [eval_monic_eq_zero_of_mem_support hint hN hx]
  · -- past `g`, `q_n`, `q_{n+1}`, `α_n` and `β_n` vanish
    rw [orthonormal_eq_zero_of_encard_le hint h', orthonormal_eq_zero_of_encard_le hint h,
      alpha_eq_zero_of_encard_le hint h', beta_eq_zero_of_encard_le hint h']
    simp

end FiniteMoments

/-! ## Orthogonality measures

An orthogonality measure has finite moments and infinite support, so the finite-support results
apply in every degree. -/

/-- **Positivity of `β_n`** (DLMF 18.2.11_6). For an orthogonality measure, `β_{n+1} > 0`. -/
theorem beta_pos (hμ : IsOrthogonalityMeasure μ) (n : ℕ) : 0 < beta μ (n + 1) :=
  beta_pos_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])

/-- For an orthogonality measure, `p_1 = x - α_0`. -/
theorem monic_one_eq_X_sub_C_alpha (hμ : IsOrthogonalityMeasure μ) :
    monic μ 1 = X - C (alpha μ 0) := by
  simpa using monic_succ_of_lt_encard hμ.integrable_pow (n := 0) (by simp [hμ.encard_support])

/-- **The monic recurrence** (DLMF 18.2.11_5). For an orthogonality measure,
`p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`. -/
theorem monic_add_two (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    monic μ (n + 2) = (X - C (alpha μ (n + 1))) * monic μ (n + 1) -
      C (beta μ (n + 1)) * monic μ n :=
  monic_succ_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])

/-- **The monic orthogonal polynomials are recurrence polynomials** (Chihara, Ch. I,
Theorem 4.1; Ismail, Theorem 2.2.1; Gautschi, Theorem 1.27; DLMF 18.2.11_4–18.2.11_5). For an
orthogonality measure, `monic μ = monicThreeTerm (alpha μ) (beta μ)`, and `β_n > 0` for `n ≥ 1`
by `beta_pos`. -/
theorem monic_eq_monicThreeTerm (hμ : IsOrthogonalityMeasure μ) :
    monic μ = monicThreeTerm (alpha μ) (beta μ) :=
  funext fun n ↦
    monic_eq_monicThreeTerm_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **The orthonormal recurrence** (Gautschi, Theorem 1.29; DLMF 18.2.11_7–18.2.11_8). For an
orthogonality measure, the orthonormal polynomials `q_n` satisfy
`x q_0 = √β_1 q_1 + α_0 q_0` and `x q_{n+1} = √β_{n+2} q_{n+2} + α_{n+1} q_{n+1} + √β_{n+1} q_n`. -/
theorem X_mul_orthonormal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    X * orthonormal μ 0 = C √(beta μ 1) * orthonormal μ 1 + C (alpha μ 0) * orthonormal μ 0 ∧
      X * orthonormal μ (n + 1) = C √(beta μ (n + 2)) * orthonormal μ (n + 2) +
        C (alpha μ (n + 1)) * orthonormal μ (n + 1) + C √(beta μ (n + 1)) * orthonormal μ n := by
  refine ⟨?_, X_mul_orthonormal_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])⟩
  simpa using X_mul_orthonormal_of_lt_encard hμ.integrable_pow (n := 0)
    (by simp [hμ.encard_support])

end TauCeti.OrthogonalPolynomials
