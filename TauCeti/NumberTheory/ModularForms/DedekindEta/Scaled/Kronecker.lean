/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Kronecker
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale

/-!
# Kronecker-symbol formulas for scaled eta multipliers

This module evaluates `TauCeti.ModularForm.etaMultiplier` on the scaled matrix
`TauCeti.conjScaleGamma0 hδ γ` of a matrix `γ ∈ Γ₀(N)` (conjugation by `diag(δ, 1)` when
`δ ≠ 0`, and the diagonal part when `δ = 0`) in terms of `TauCeti.kroneckerSym` and
`TauCeti.ModularForm.e24`.
-/

public section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-- For `γ = (a b; c d) ∈ Γ₀(N)` with `c = N t ≥ 0`, odd `d`, and `δ ∣ N`, the eta multiplier
of the scaled matrix `γ_δ = (a, δ b; (N / δ) t, d)` (conjugation by `diag(δ, 1)` when `δ ≠ 0`)
is `((N / δ) t / d) · e24(E)` where `e24(E) = exp(2 π i E / 24)` and
`E = (a + d) (N / δ) t - b δ d (((N / δ) t)² - 1) + 3 d - 3 - 3 (N / δ) t d`. -/
theorem etaMultiplier_conjScaleGamma0_of_c_nonneg_of_odd_d {N δ : ℕ} (hδ : δ ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) {t : ℤ} (ht : γ 1 0 = N * t) (hc : 0 ≤ γ 1 0) (hdo : Odd (γ 1 1)) :
    etaMultiplier (conjScaleGamma0 hδ ⟨γ, hγ⟩) =
      (kroneckerSym ((N / δ : ℕ) * t) (γ 1 1) : ℂ) *
        e24 ((γ 0 0 + γ 1 1) * ((N / δ : ℕ) * t) -
          γ 0 1 * δ * γ 1 1 * (((N / δ : ℕ) * t) ^ 2 - 1) + 3 * γ 1 1 - 3 -
          3 * ((N / δ : ℕ) * t) * γ 1 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := conjScaleGamma0_entries_of_c_eq_mul hδ hγ ht
  have hc' : 0 ≤ ((N / δ : ℕ) : ℤ) * t := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact mul_nonneg (Int.natCast_nonneg _)
        (nonneg_of_mul_nonneg_right (ht ▸ hc) (Int.natCast_pos.mpr hN))
  rw [etaMultiplier_eq_kroneckerSym_mul_of_c_nonneg_of_odd_d _
    (by rw [h10]; exact hc') (by rw [h11]; exact hdo), h00, h01, h10, h11, e24_def]

/-- For `γ = (a b; c d) ∈ Γ₀(N)` with `c = N t > 0` odd and `δ ∣ N`, the eta multiplier of the
scaled matrix `γ_δ = (a, δ b; (N / δ) t, d)` (conjugation by `diag(δ, 1)`) is
`(d / ((N / δ) t)) · e24(O)` where `e24(O) = exp(2 π i O / 24)` and
`O = (a + d) (N / δ) t - b δ d (((N / δ) t)² - 1) - 3 (N / δ) t`. -/
theorem etaMultiplier_conjScaleGamma0_of_c_pos_of_odd_c {N δ : ℕ} (hδ : δ ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) {t : ℤ} (ht : γ 1 0 = N * t) (hc : 0 < γ 1 0) (hco : Odd (γ 1 0)) :
    etaMultiplier (conjScaleGamma0 hδ ⟨γ, hγ⟩) =
      (kroneckerSym (γ 1 1) ((N / δ : ℕ) * t) : ℂ) *
        e24 ((γ 0 0 + γ 1 1) * ((N / δ : ℕ) * t) -
          γ 0 1 * δ * γ 1 1 * (((N / δ : ℕ) * t) ^ 2 - 1) - 3 * ((N / δ : ℕ) * t)) := by
  obtain ⟨h00, h01, h10, h11⟩ := conjScaleGamma0_entries_of_c_eq_mul hδ hγ ht
  have ht_pos : 0 < t := pos_of_mul_pos_right (ht ▸ hc) (Int.natCast_nonneg N)
  have hNo : Odd N := (Int.odd_natCast N).mp (Int.odd_mul.mp (ht ▸ hco)).1
  have hto : Odd t := (Int.odd_mul.mp (ht ▸ hco)).2
  have hm : Odd (N / δ) := hNo.of_dvd_nat (Nat.div_dvd_of_dvd hδ)
  rw [etaMultiplier_eq_kroneckerSym_mul_of_c_pos_of_odd_c _
    (by rw [h10]; exact mul_pos (by exact_mod_cast hm.pos) ht_pos)
    (by rw [h10]; exact Int.odd_mul.mpr ⟨(Int.odd_natCast _).mpr hm, hto⟩), h00, h01, h10, h11,
    e24_def]

end TauCeti.ModularForm
