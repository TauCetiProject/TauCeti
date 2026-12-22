/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Basic
-- Proof-only: multiplication by `z` preserves the inner product of `L²(μ)`.
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion

/-!
# Zeros of the orthogonal polynomials on the unit circle

For a nontrivial measure `μ` on the unit circle, every zero of the monic orthogonal polynomial
`Φₙ = monicOP μ n` lies in the open unit disc. If `Φₙ(z₀) = 0`, write `Φₙ = (z - z₀) P` with
`deg P = n - 1`. Then `Φₙ ⊥ P`, so `‖z P‖² = ‖Φₙ + z₀ P‖² = ‖Φₙ‖² + |z₀|² ‖P‖²` in `L²(μ)`, and
`‖z P‖ = ‖P‖` on the circle gives `(1 - |z₀|²) ‖P‖² = ‖Φₙ‖² > 0`. For a measure of infinite mass
`Φₙ = zⁿ`, whose only zero is `0`.

## Main statements

* `MeasureTheory.Measure.norm_lt_one_of_isRoot_monicOP`: for a nontrivial measure `μ` on the
  circle, every zero of `monicOP μ n` lies in the open unit disc.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), Theorem 4.1, §4 of the
  preprint arXiv:math/0502485v1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; p. 200.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions*, Cambridge University Press,
  2008, Lemma 8.30, p. 342.
-/

public section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

/-- **Zeros in the disc** (Simon, Theorem 4.1; Golinskii, p. 200): for a nontrivial measure `μ`
on the unit circle, every zero of the monic orthogonal polynomial `monicOP μ n` lies in the open
unit disc. -/
theorem _root_.MeasureTheory.Measure.norm_lt_one_of_isRoot_monicOP (μ : Measure Circle)
    (hμ : IsNontrivial μ) {n : ℕ} {z : ℂ} (hz : (monicOP μ n).IsRoot z) : ‖z‖ < 1 := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · -- For a measure of infinite mass `monicOP μ n = Xⁿ`, whose only root is `0`.
    rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin, IsRoot.def, eval_pow, eval_X] at hz
    simp [eq_zero_of_pow_eq_zero hz]
  set Φ := monicOP μ n
  set P := Φ /ₘ (X - C z)
  have hΦ : (X - C z) * P = Φ := mul_divByMonic_eq_iff_isRoot.mpr hz
  have hΦ0 : Φ ≠ 0 := (monicOP_monic μ n).ne_zero
  have hP : P.degree < n := degree_monicOP μ n ▸
    degree_divByMonic_lt Φ (X - C z) hΦ0 (by rw [degree_X_sub_C]; exact zero_lt_one)
  -- `Φ ⊥ P`, and `X * P = Φ + z P`.
  have horth : polyInner μ P Φ = 0 := polyInner_monicOP_eq_zero_of_degree_lt hP
  have horth' : polyInner μ Φ P = 0 := by rw [← polyInner_conj_symm, horth, map_zero]
  have hXP : X * P = Φ + C z * P := by rw [← hΦ]; ring
  -- `‖X P‖² = ‖Φ + z P‖² = ‖Φ‖² + |z|² ‖P‖²`: the cross terms vanish by orthogonality.
  have hexp : polyInner μ (X * P) (X * P) =
      polyInner μ Φ Φ + (‖z‖ : ℂ) ^ 2 * polyInner μ P P := by
    simp only [hXP, polyInner_add_left, polyInner_add_right, polyInner_C_mul_left,
      polyInner_C_mul_right, horth, horth', mul_zero, add_zero, zero_add]
    rw [← Complex.conj_mul']
    ring
  have key := hexp.symm.trans (polyInner_X_mul_X_mul μ P P)
  -- Taking real parts: `‖P‖² = ‖Φ‖² + |z|² ‖P‖²` with `‖Φ‖² > 0`.
  have hre := congrArg Complex.re key
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
  have hpos := hμ.re_polyInner_self_pos hΦ0
  have hnn := polyInner_self_nonneg μ P
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith
  nlinarith [norm_nonneg z]

end TauCeti
