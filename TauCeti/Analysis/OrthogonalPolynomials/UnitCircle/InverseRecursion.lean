/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion

import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.MeasureTheory.Measure.Real

/-!
# The inverse Szegő recursion and Geronimus' uniqueness theorem

Write `Φₙ = monicOP μ n`, `Φₙ* = reversedPoly n Φₙ`, `αₙ = verblunsky μ n` and
`ρₙ² = 1 - |αₙ|²`. For a nontrivial measure on the unit circle `|αₙ| < 1`, and the Szegő recursion
can be run backwards:
`z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)` and `Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)`.
Since `αₙ = -conj (Φₙ₊₁(0))` is read off from `Φₙ₊₁`, the polynomial `Φ_N` determines
`Φ₀, …, Φ_N` and `α₀, …, α_{N-1}` (Geronimus' uniqueness theorem): it suffices that the first
measure be definite through degree `N` (no nonzero polynomial of degree at most `N` has zero
norm). For a finite measure supported on exactly `m > 0` points the last
step at `n = m - 1` is singular since `|αₙ| = 1`.
Beyond that range uniqueness can fail: the point masses at `1` and `-1` both have
`Φ₂ = z² - 1`, but `Φ₁ = z ∓ 1`. We impose definiteness only for positive finite mass,
since zero or infinite mass gives `Φₙ = zⁿ` by the integral convention.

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

/-- The inverse Szegő recursion before division by `ρₙ² = 1 - |αₙ|²` gives
`Φₙ₊₁ + conj αₙ Φₙ₊₁* = ρₙ² z Φₙ`. For positive finite total mass, we assume that
no nonzero polynomial of degree less than `n` has zero norm. -/
theorem monicOP_succ_add_C_mul_reversedPoly {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) :
    monicOP μ (n + 1) + C (conj (verblunsky μ n)) * reversedPoly (n + 1) (monicOP μ (n + 1)) =
      C ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * (X * monicOP μ n) := by
  have hf : monicOP μ (n + 1) =
      X * monicOP μ n - C (conj (verblunsky μ n)) * reversedPoly n (monicOP μ n) := by
    by_cases hm : μ.real Set.univ = 0
    · simp [verblunsky_def, monicOP_eq_X_pow_of_measureReal_univ_eq_zero hm, pow_succ']
    exact monicOP_succ_of_forall_degree_lt (hμ hm)
  have hn := (natDegree_monicOP μ n).le
  rw [hf, ← one_sub_mul_conj_eq_ofReal]
  simp only [reversedPoly_sub, reversedPoly_succ_X_mul hn, reversedPoly_C_mul,
    Complex.conj_conj, reversedPoly_succ_reversedPoly hn, C_sub, C_1, C_mul]
  ring

/-- The reversed inverse Szegő recursion before division by `ρₙ² = 1 - |αₙ|²` gives
`Φₙ₊₁* + αₙ Φₙ₊₁ = ρₙ² Φₙ*`. For positive finite total mass, we assume that
no nonzero polynomial of degree less than `n` has zero norm. -/
theorem reversedPoly_monicOP_succ_add_C_mul {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) :
    reversedPoly (n + 1) (monicOP μ (n + 1)) + C (verblunsky μ n) * monicOP μ (n + 1) =
      C ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) * reversedPoly n (monicOP μ n) := by
  simpa only [reversedPoly_add, reversedPoly_C_mul, reversedPoly_reversedPoly,
    Complex.conj_conj, Complex.conj_ofReal, reversedPoly_succ_X_mul (natDegree_monicOP μ n).le]
    using congrArg (reversedPoly (n + 1)) (monicOP_succ_add_C_mul_reversedPoly hμ)

/-- The denominator `ρₙ² = 1 - |αₙ|²` of the inverse Szegő recursion is nonzero
if the measure is definite through degree `n + 1` whenever its mass is positive and finite. -/
theorem one_sub_norm_verblunsky_sq_ne_zero {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ ↑(n + 1) → polyInner μ p p = 0 → p = 0) :
    ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  by_cases hm : μ.real Set.univ = 0
  · simp [verblunsky_def, monicOP_eq_X_pow_of_measureReal_univ_eq_zero hm]
  have := isFiniteMeasure_of_measureReal_univ_ne_zero hm
  intro hzero
  -- A singular step makes Φₙ₊₁ orthogonal even to the last monomial.
  have he := monicOP_succ_add_C_mul_reversedPoly (μ := μ) (n := n)
    fun h p hp ↦ hμ h p (hp.le.trans (by exact_mod_cast n.le_succ))
  rw [hzero, C_0, zero_mul] at he
  apply (monicOP_monic μ (n + 1)).ne_zero
  apply hμ hm _ (degree_monicOP μ _).le
  refine polyInner_eq_zero_of_degree_lt (n := n + 2) ?_ ?_
  · intro k hk
    by_cases h : k < n + 1
    · exact (monicOP_monic_and_orthogonal μ _).2.2 k h
    obtain rfl : k = n + 1 := by omega
    have hh := congrArg (polyInner μ (X ^ (n + 1))) he
    simpa only [polyInner_add_right, polyInner_C_mul_right,
      polyInner_X_pow_reversedPoly_monicOP_eq_zero (Nat.succ_pos n) le_rfl,
      mul_zero, add_zero, polyInner_zero_right] using hh
  · rw [degree_monicOP]
    exact_mod_cast Nat.lt_succ_self (n + 1)

/-- The inverse Szegő recursion when `ρₙ² ≠ 0` gives
`z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)`. For positive finite mass, we assume
definiteness below degree `n`. -/
theorem X_mul_monicOP_of_one_sub_norm_verblunsky_sq_ne_zero {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0)
    (hρ : ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) ≠ 0) :
    X * monicOP μ n = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (monicOP μ (n + 1) +
        C (conj (verblunsky μ n)) * reversedPoly (n + 1) (monicOP μ (n + 1))) := by
  rw [monicOP_succ_add_C_mul_reversedPoly hμ]
  simp only [Polynomial.C_mul', inv_smul_smul₀ hρ]

/-- The reversed inverse Szegő recursion when `ρₙ² ≠ 0` gives
`Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)`. For positive finite mass, we assume
definiteness below degree `n`. -/
theorem reversedPoly_monicOP_of_one_sub_norm_verblunsky_sq_ne_zero {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0)
    (hρ : ((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ) ≠ 0) :
    reversedPoly n (monicOP μ n) = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (reversedPoly (n + 1) (monicOP μ (n + 1)) + C (verblunsky μ n) * monicOP μ (n + 1)) := by
  rw [reversedPoly_monicOP_succ_add_C_mul hμ]
  simp only [Polynomial.C_mul', inv_smul_smul₀ hρ]

/-- The inverse Szegő recursion under definiteness through degree `n + 1`:
`z Φₙ = ρₙ⁻² (Φₙ₊₁ + conj αₙ Φₙ₊₁*)`. -/
theorem X_mul_monicOP {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ ↑(n + 1) → polyInner μ p p = 0 → p = 0) :
    X * monicOP μ n = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (monicOP μ (n + 1) +
        C (conj (verblunsky μ n)) * reversedPoly (n + 1) (monicOP μ (n + 1))) := by
  exact X_mul_monicOP_of_one_sub_norm_verblunsky_sq_ne_zero
    (fun h p hp ↦ hμ h p (hp.le.trans (by exact_mod_cast n.le_succ)))
    (one_sub_norm_verblunsky_sq_ne_zero hμ)

/-- The reversed inverse Szegő recursion under definiteness through degree `n + 1`:
`Φₙ* = ρₙ⁻² (Φₙ₊₁* + αₙ Φₙ₊₁)`. -/
theorem reversedPoly_monicOP {n : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ ↑(n + 1) → polyInner μ p p = 0 → p = 0) :
    reversedPoly n (monicOP μ n) = C (((1 - ‖verblunsky μ n‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      (reversedPoly (n + 1) (monicOP μ (n + 1)) + C (verblunsky μ n) * monicOP μ (n + 1)) := by
  exact reversedPoly_monicOP_of_one_sub_norm_verblunsky_sq_ne_zero
    (fun h p hp ↦ hμ h p (hp.le.trans (by exact_mod_cast n.le_succ)))
    (one_sub_norm_verblunsky_sq_ne_zero hμ)

private theorem eval_monicOP_ne_zero {N : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ N → polyInner μ p p = 0 → p = 0)
    (z : Circle) : (monicOP μ N).eval (z : ℂ) ≠ 0 := by
  induction N with
  | zero => simp [monicOP_zero]
  | succ n ih =>
    intro hz
    have he := congrArg (Polynomial.eval (z : ℂ)) (X_mul_monicOP (n := n) hμ)
    have hn := ih (fun h p hp ↦ hμ h p (hp.trans (by exact_mod_cast n.le_succ)))
    simp [eval_reversedPoly (natDegree_monicOP μ (n + 1)).le, hz, Circle.coe_ne_zero, hn] at he

-- A null polynomial would reduce Φ_N modulo it to a lower-degree representative.
private theorem definite_of_eval_monicOP_ne_zero {N : ℕ}
    (h : ∀ z : Circle, (monicOP ν N).eval (z : ℂ) ≠ 0) (hm : ν.real Set.univ ≠ 0)
    (p : ℂ[X]) (hp : p.degree ≤ N) (hp0 : polyInner ν p p = 0) : p = 0 := by
  have := isFiniteMeasure_of_measureReal_univ_ne_zero hm
  have : NeZero ν := ⟨fun e ↦ hm (by simp [e])⟩
  by_contra hne
  set Φ := monicOP ν N
  have horth : polyInner ν (Φ % p) Φ = 0 :=
    polyInner_monicOP_eq_zero_of_degree_lt ((degree_mod_lt Φ hne).trans_le hp)
  have hnull : polyInner ν Φ Φ = 0 := by
    refine Eq.trans ?_ horth
    rw [polyInner_def, polyInner_def]
    apply integral_congr_ae
    filter_upwards [ae_eval_eq_zero_of_polyInner_self_eq_zero hp0] with z hz
    simp only [Polynomial.eval_mod_eq_self_of_root (p := Φ) hz]
  obtain ⟨z, hz⟩ := (ae_eval_eq_zero_of_polyInner_self_eq_zero hnull).exists
  exact h z hz

/-- The monic orthogonal polynomial `Φ_N` has no zeros on the unit circle if and only if
the measure is definite through degree `N` whenever its mass is positive and finite. -/
theorem forall_eval_monicOP_ne_zero_iff {N : ℕ} :
    (∀ z : Circle, (monicOP μ N).eval (z : ℂ) ≠ 0) ↔
      (μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ N → polyInner μ p p = 0 → p = 0) :=
  ⟨definite_of_eval_monicOP_ne_zero, eval_monicOP_ne_zero⟩

/-- **Geronimus' uniqueness theorem** for polynomials. If the first measure is definite
through degree `N`, equality of `Φ_N` implies equality of `Φₖ` for every `k ≤ N`. -/
theorem monicOP_eq_of_monicOP_eq {N k : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ N → polyInner μ p p = 0 → p = 0)
    (h : monicOP μ N = monicOP ν N) (hk : k ≤ N) : monicOP μ k = monicOP ν k := by
  induction N, hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have hν := (forall_eval_monicOP_ne_zero_iff (μ := ν) (N := n + 1)).mp
      (by rw [← h]; exact forall_eval_monicOP_ne_zero_iff.mpr hμ)
    have hα : verblunsky μ n = verblunsky ν n := by rw [verblunsky_def, verblunsky_def, h]
    apply ih (fun hm p hp ↦ hμ hm p (hp.trans (by exact_mod_cast n.le_succ)))
    refine mul_left_cancel₀ X_ne_zero ?_
    rw [X_mul_monicOP hμ, X_mul_monicOP hν, h, hα]

/-- **Geronimus' uniqueness theorem** for coefficients. If the first measure is definite
through degree `N`, equality of `Φ_N` implies equality of `αⱼ` for every `j < N`. -/
theorem verblunsky_eq_of_monicOP_eq {N j : ℕ}
    (hμ : μ.real Set.univ ≠ 0 → ∀ p : ℂ[X], p.degree ≤ N → polyInner μ p p = 0 → p = 0)
    (h : monicOP μ N = monicOP ν N) (hj : j < N) : verblunsky μ j = verblunsky ν j := by
  rw [verblunsky_def, verblunsky_def, monicOP_eq_of_monicOP_eq hμ h (Nat.succ_le_of_lt hj)]

end TauCeti
