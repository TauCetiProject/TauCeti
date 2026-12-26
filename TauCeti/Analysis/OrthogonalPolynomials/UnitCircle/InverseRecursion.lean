/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion

/-!
# The inverse Szegő recursion and Geronimus' uniqueness theorem

Write `Φₙ = monicOP μ n`, `Φₙ* = reversedPoly n Φₙ`, `αₙ = verblunsky μ n` and
`ρₙ² = 1 - |αₙ|²`. For a nontrivial measure on the unit circle `|αₙ| < 1`, and the Szegő recursion
can be run backwards:
`z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)` and `Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)`.
Since `αₙ = -conj (Φₙ₊₁(0))` is read off from `Φₙ₊₁`, the polynomial `Φ_N` determines
`Φ₀, …, Φ_N` and `α₀, …, α_{N-1}` (Geronimus' uniqueness theorem): two nontrivial measures with
the same `Φ_N` have the same `Φₖ` for `k ≤ N` and the same `αⱼ` for `j < N`. Nontriviality is
needed: the point masses at `1` and at `-1` both have `Φ₂ = z² - 1`, but `Φ₁ = z ∓ 1`.

## Main statements

* `TauCeti.monicOP_succ_add_C_mul_reversedPoly` and
  `TauCeti.reversedPoly_monicOP_succ_add_C_mul`: `Φₙ₊₁ + conj αₙ Φₙ₊₁* = ρₙ² z Φₙ` and
  `Φₙ₊₁* + αₙ Φₙ₊₁ = ρₙ² Φₙ*`.
* `TauCeti.X_mul_monicOP`: the inverse Szegő recursion `z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)`.
* `TauCeti.reversedPoly_monicOP`: its reversed form `Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)`.
* `TauCeti.monicOP_eq_of_monicOP_eq` and `TauCeti.verblunsky_eq_of_monicOP_eq`: Geronimus'
  uniqueness theorem.

The identities `Φₙ₊₁ + conj αₙ Φₙ₊₁* = ρₙ² z Φₙ` and `Φₙ₊₁* + αₙ Φₙ₊₁ = ρₙ² Φₙ*` follow the
computation of `inverse_szego_recurrence` and `inverse_reflected_szego_recurrence` in
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/UnitCircle.lean`, adapted to Tau Ceti's `monicOP` and `verblunsky`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1: Theorem 2.4 and (2.30).
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; p. 202.
* NIST Digital Library of Mathematical Functions, (18.33.27) and (18.33.28).
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

variable {μ ν : Measure Circle}

/-- `1 - |αₙ|²` is a nonzero complex number for a nontrivial measure. -/
private theorem one_sub_norm_verblunsky_sq_ne_zero (hμ : IsNontrivial μ) (n : ℕ) :
    ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2
    (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n) two_ne_zero)).ne'

/-- For a nontrivial measure on the unit circle, `Φₙ₊₁ + conj αₙ Φₙ₊₁* = ρₙ² z Φₙ` with
`ρₙ² = 1 - |αₙ|²`. -/
theorem monicOP_succ_add_C_mul_reversedPoly (hμ : IsNontrivial μ) (n : ℕ) :
    monicOP μ (n + 1) + C (conj (verblunsky μ n)) * reversedPoly (n + 1) (monicOP μ (n + 1)) =
      C ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * (X * monicOP μ n) := by
  rw [reversedPoly_monicOP_succ hμ, monicOP_succ hμ, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, ← Complex.mul_conj', C_sub, C_1, C_mul]
  ring

/-- **The inverse Szegő recursion.** For a nontrivial measure on the unit circle,
`z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)` with `ρₙ² = 1 - |αₙ|²`. -/
theorem X_mul_monicOP (hμ : IsNontrivial μ) (n : ℕ) :
    X * monicOP μ n = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (monicOP μ (n + 1) +
        C (conj (verblunsky μ n)) * reversedPoly (n + 1) (monicOP μ (n + 1))) := by
  rw [monicOP_succ_add_C_mul_reversedPoly hμ, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (one_sub_norm_verblunsky_sq_ne_zero hμ n), C_1, one_mul]

/-- For a nontrivial measure on the unit circle, `Φₙ₊₁* + αₙ Φₙ₊₁ = ρₙ² Φₙ*` with
`ρₙ² = 1 - |αₙ|²`. -/
theorem reversedPoly_monicOP_succ_add_C_mul (hμ : IsNontrivial μ) (n : ℕ) :
    reversedPoly (n + 1) (monicOP μ (n + 1)) + C (verblunsky μ n) * monicOP μ (n + 1) =
      C ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * reversedPoly n (monicOP μ n) := by
  rw [reversedPoly_monicOP_succ hμ, monicOP_succ hμ, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, ← Complex.mul_conj', C_sub, C_1, C_mul]
  ring

/-- **The reversed inverse Szegő recursion.** For a nontrivial measure on the unit circle,
`Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)` with `ρₙ² = 1 - |αₙ|²`. -/
theorem reversedPoly_monicOP (hμ : IsNontrivial μ) (n : ℕ) :
    reversedPoly n (monicOP μ n) = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (reversedPoly (n + 1) (monicOP μ (n + 1)) + C (verblunsky μ n) * monicOP μ (n + 1)) := by
  rw [reversedPoly_monicOP_succ_add_C_mul hμ, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (one_sub_norm_verblunsky_sq_ne_zero hμ n), C_1, one_mul]

/-- One step of Geronimus' uniqueness theorem: for nontrivial measures, `Φₙ₊₁` determines
`Φₙ`. -/
private theorem monicOP_eq_of_monicOP_succ_eq (hμ : IsNontrivial μ) (hν : IsNontrivial ν)
    {n : ℕ} (h : monicOP μ (n + 1) = monicOP ν (n + 1)) : monicOP μ n = monicOP ν n := by
  have hα : verblunsky μ n = verblunsky ν n := by rw [verblunsky_def, verblunsky_def, h]
  refine mul_left_cancel₀ X_ne_zero ?_
  rw [X_mul_monicOP hμ, X_mul_monicOP hν, h, hα]

/-- **Geronimus' uniqueness theorem** for the monic orthogonal polynomials: two nontrivial
measures on the unit circle with the same `Φ_N` have the same `Φₖ` for every `k ≤ N`. -/
theorem monicOP_eq_of_monicOP_eq (hμ : IsNontrivial μ) (hν : IsNontrivial ν) {N k : ℕ}
    (h : monicOP μ N = monicOP ν N) (hk : k ≤ N) : monicOP μ k = monicOP ν k := by
  induction N, hk using Nat.le_induction with
  | base => exact h
  | succ N _ ih => exact ih (monicOP_eq_of_monicOP_succ_eq hμ hν h)

/-- **Geronimus' uniqueness theorem** for the Verblunsky coefficients: two nontrivial measures on
the unit circle with the same `Φ_N` have the same `αⱼ` for every `j < N`. -/
theorem verblunsky_eq_of_monicOP_eq (hμ : IsNontrivial μ) (hν : IsNontrivial ν) {N j : ℕ}
    (h : monicOP μ N = monicOP ν N) (hj : j < N) : verblunsky μ j = verblunsky ν j := by
  rw [verblunsky_def, verblunsky_def, monicOP_eq_of_monicOP_eq hμ hν h (Nat.succ_le_of_lt hj)]

end TauCeti
