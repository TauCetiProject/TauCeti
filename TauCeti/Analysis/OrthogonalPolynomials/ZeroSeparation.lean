/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature

/-!
# Zeros of orthogonal polynomials of different degrees

For an orthogonality measure `μ` and `m < n`, every open interval between two zeros of the
orthogonal polynomial `p_m` contains a zero of `p_n` (DLMF §18.2(vi)). For `n = m + 1` this also
follows from the interlacing of the zeros.

For zeros `a < b` of `p_m`, let `r` be the product of the factors of `p_m` at its other zeros.
Then `p_m r = (x - a) (x - b) r²` is nonnegative off `(a, b)`, its integral is `0` since
`deg r < m`, and its degree is less than `2 n`, so that the `n`-point Gauss quadrature rule
integrates it exactly. If no node were in `(a, b)`, every term of the rule would be nonnegative,
hence zero, and `p_m` would vanish at the `n > m` nodes.

## Main results

* `IsOrthogonalityMeasure.exists_zero_between`: the statement for the indexed zeros of the monic
  orthogonal polynomials.
* `IsOrthogonal.exists_eval_eq_zero_of_mem_Ioo`: the statement for the roots of the members of an
  orthogonal system.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.3, p. 253.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 6.2, p. 34.
* NIST Digital Library of Mathematical Functions, §18.2(vi), <https://dlmf.nist.gov/18.2.vi>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/ZeroSeparation.lean`.
-/

public section

open Finset MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- **Separation of zeros** (DLMF §18.2(vi); Andrews–Askey–Roy, Theorem 5.4.3). For an
orthogonality measure `μ` and `m < n`, between any two zeros of `monic μ m` there is a zero of
`monic μ n`. -/
theorem IsOrthogonalityMeasure.exists_zero_between (hμ : IsOrthogonalityMeasure μ) {m n : ℕ}
    (hmn : m < n) {i j : Fin m} (hij : i < j) :
    ∃ k : Fin n, zeros μ m i < zeros μ n k ∧ zeros μ n k < zeros μ m j := by
  by_contra! hnone
  have hij' : zeros μ m i < zeros μ m j := hμ.zeros_strictMono m hij
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.ne', mem_univ j⟩
  set r : ℝ[X] := ∏ l ∈ (univ.erase i).erase j, (X - C (zeros μ m l)) with hr
  have hfac : monic μ m = (X - C (zeros μ m i)) * ((X - C (zeros μ m j)) * r) := by
    rw [hμ.monic_eq_prod_zeros, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj]
  have hrdeg : r.natDegree < m := by
    rw [hr, natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact (card_lt_card ((erase_ssubset hj).trans (erase_ssubset (mem_univ i)))).trans_eq
      (by simp)
  -- `p_m r` is nonnegative at every node of the `n`-point rule
  have hnonneg (k : Fin n) : 0 ≤ (monic μ m * r).eval (zeros μ n k) := by
    have h : 0 ≤ (zeros μ n k - zeros μ m i) * (zeros μ n k - zeros μ m j) := by
      rcases le_or_gt (zeros μ n k) (zeros μ m i) with hk | hk
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hk) (sub_nonpos.2 (hk.trans hij'.le))
      · exact mul_nonneg (sub_nonneg.2 hk.le) (sub_nonneg.2 (hnone k hk))
    have he : (monic μ m * r).eval (zeros μ n k) =
        (zeros μ n k - zeros μ m i) * (zeros μ n k - zeros μ m j) * r.eval (zeros μ n k) ^ 2 := by
      simp only [hfac, eval_mul, eval_sub, eval_X, eval_C]
      ring
    rw [he]
    exact mul_nonneg h (sq_nonneg _)
  have hsum : ∑ k, christoffelNumber μ n k * (monic μ m * r).eval (zeros μ n k) = 0 := by
    rw [← hμ.integral_eq_sum_christoffelNumber]
    · simpa only [eval_mul, pairing_def] using pairing_monic_eq_zero hμ.integrable_pow hrdeg
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_monic]; omega)
  -- so `p_m` vanishes at all `n > m` nodes
  refine monic_ne_zero μ m (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (hμ.zeros_injective n) (fun k => ?_) (by simpa using hmn))
  have hk := (sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hμ.christoffelNumber_pos n k).le (hnonneg k)).1 hsum k (mem_univ k)
  have hk' := (mul_eq_zero.1 hk).resolve_left (hμ.christoffelNumber_pos n k).ne'
  rw [eval_mul] at hk'
  exact (mul_eq_zero.1 hk').elim id fun h => by rw [hfac, eval_mul, eval_mul, h, mul_zero, mul_zero]

/-- **Separation of zeros** for an orthogonal system `p` of an orthogonality measure: for `m < n`,
every open interval between two roots of `p m` contains a root of `p n`. -/
theorem IsOrthogonal.exists_eval_eq_zero_of_mem_Ioo {p : ℕ → ℝ[X]} (hp : IsOrthogonal μ p)
    (hμ : IsOrthogonalityMeasure μ) {m n : ℕ} (hmn : m < n) {a b : ℝ} (hab : a < b)
    (ha : (p m).eval a = 0) (hb : (p m).eval b = 0) : ∃ x ∈ Set.Ioo a b, (p n).eval x = 0 := by
  obtain ⟨c, hc, hpc⟩ := (isOrthogonal_iff hμ p).1 hp m
  obtain ⟨d, -, hpd⟩ := (isOrthogonal_iff hμ p).1 hp n
  have hroot {x : ℝ} (hx : (p m).eval x = 0) : ∃ i, zeros μ m i = x := by
    rw [hpc, eval_mul, eval_C] at hx
    exact hμ.mem_roots_monic_iff.1
      ((mem_roots (monic_ne_zero μ m)).2 ((mul_eq_zero.1 hx).resolve_left hc))
  obtain ⟨i, rfl⟩ := hroot ha
  obtain ⟨j, rfl⟩ := hroot hb
  obtain ⟨k, hk⟩ := hμ.exists_zero_between hmn ((hμ.zeros_strictMono m).lt_iff_lt.1 hab)
  exact ⟨zeros μ n k, hk, by rw [hpd, eval_mul, hμ.eval_monic_zeros, mul_zero]⟩

end TauCeti.OrthogonalPolynomials
