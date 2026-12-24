/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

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
  (`monic_succ_of_lt_encard`);
* so `p_n` is the recurrence polynomial `monicThreeTerm α β n` for `n ≤ g`; by
  `charpoly_orthonormalJacobiMatrix_of_le_encard` it is then also the characteristic polynomial of
  the symmetric Jacobi matrix `orthonormalJacobiMatrix μ n`.

For an orthogonality measure (infinite support) these hold in every degree, and give
`beta_pos`, `monic_add_two` and `monic_eq_monicThreeTerm`. The three-term recurrence is proved
without the expansion of `x p_n` in the orthogonal basis, which needs a support of more than
`n + 1` points: the right-hand side is monic of degree `n + 1 ≤ g` and orthogonal to every
polynomial of degree at most `n`, so it is `p_{n+1}` by uniqueness (`eq_monic`).

## Main results

* `normSq_monic_eq_zero_iff`, `normSq_monic_pos_iff`: `h_n = 0` iff `g ≤ n`.
* `alpha_eq_zero_of_encard_le`, `beta_eq_zero_of_encard_le`, `orthonormal_eq_zero_of_encard_le`:
  the junk values past the size of the support.
* `beta_pos_of_lt_encard`: `β_{n+1} > 0` for `n + 1 < g`.
* `monic_succ_of_lt_encard`: the finite three-term recurrence.
* `monic_eq_monicThreeTerm_of_le_encard`: `p_n` is the recurrence polynomial for `n ≤ g`.
* `beta_pos`, `monic_one_eq_X_sub_C_alpha`, `monic_add_two`, `monic_eq_monicThreeTerm`,
  `orthonormal_one`: the case of an orthogonality measure.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.1, p. 18.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.2.1, p. 22.
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (2.4)–(2.5), pp. 480–482.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.1 and Theorem 1.27.
* *NIST Digital Library of Mathematical Functions*, §18.2(iv), 18.2.11_4–18.2.11_6.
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
vanishes on the support, is included. -/
theorem monic_succ_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ (n + 1) =
      (X - C (alpha μ n)) * monic μ n - C (beta μ n) * monic μ (n - 1) := by
  have hp := isOrthogonal_monic hint
  have hpos : 0 < normSq μ (monic μ) n := (normSq_monic_pos_iff hint).2 hn
  set R := (X - C (alpha μ n)) * monic μ n - C (beta μ n) * monic μ (n - 1)
  -- `R` is monic of degree `n + 1`
  have hR : IsMonicOfDegree R (n + 1) := by
    refine IsMonicOfDegree.sub ?_ ?_
    · simpa [add_comm] using (isMonicOfDegree_X_sub_one (alpha μ n)).mul
        ⟨natDegree_monic μ n, monic_monic μ n⟩
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_monic]; omega)
  -- `R` is orthogonal to `monic μ k` for every `k ≤ n`
  have horth (k : ℕ) (hk : k < n + 1) : pairing μ R (monic μ k) = 0 := by
    simp only [R, sub_mul, pairing_sub_left hint, pairing_C_mul_left]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hp.pairing_eq_zero_of_natDegree_lt hint (q := monic μ k) (by simpa using hk), mul_zero,
        sub_zero]
      rcases n with _ | m
      · omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · rw [hp.pairing_X_mul_eq_zero hint (by omega), Nat.add_sub_cancel,
          pairing_monic_monic_eq_zero hint hk']
        simp
      · -- `k = n - 1`: `⟨x p_n, p_{n-1}⟩ = h_n = β_n h_{n-1}`
        have hpos' : 0 < normSq μ (monic μ) k :=
          (normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 k.le_succ).trans_lt hn)
        rw [hp.pairing_X_mul_pred hint, recA_monic, one_mul, Nat.add_sub_cancel, ← normSq_def,
          beta_succ, div_mul_cancel₀ _ hpos'.ne', sub_self]
    · -- `k = n`: `⟨x p_n, p_n⟩ = h'_n = α_n h_n`
      have hlow : beta μ k * pairing μ (monic μ (k - 1)) (monic μ k) = 0 := by
        rcases k with _ | m
        · simp
        · rw [Nat.add_sub_cancel, pairing_comm, pairing_monic_monic_eq_zero hint m.lt_succ_self,
            mul_zero]
      rw [hlow, sub_zero, ← normSqX_eq_pairing, ← normSq_def, alpha_def,
        div_mul_cancel₀ _ hpos.ne', sub_self]
  -- so `R` is orthogonal to every polynomial of degree at most `n`, and is `monic μ (n + 1)`
  refine (eq_monic hint (by exact_mod_cast Order.add_one_le_of_lt hn) hR.monic hR.natDegree_eq
    fun q hq ↦ pairing_eq_zero_of_mem_span hint (fun k hk ↦ horth k (Set.mem_Iio.1 hk)) ?_).symm
  rw [hp.span_image_Iio, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)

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

/-- For an orthogonality measure, the orthonormal polynomial of degree `1` is
`q_1 = (x - α_0) / √(h_0 β_1)`. -/
theorem orthonormal_one (hμ : IsOrthogonalityMeasure μ) :
    orthonormal μ 1 =
      C (√(normSq μ (monic μ) 0 * beta μ 1))⁻¹ * (X - C (alpha μ 0)) := by
  rw [orthonormal_def, monic_one_eq_X_sub_C_alpha hμ, beta_succ,
    mul_div_cancel₀ _ (hμ.normSq_pos (monic_ne_zero μ 0)).ne']

end TauCeti.OrthogonalPolynomials
