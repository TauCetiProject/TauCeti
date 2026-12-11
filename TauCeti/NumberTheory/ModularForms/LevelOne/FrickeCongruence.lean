/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.LevelOne
public import TauCeti.NumberTheory.ModularForms.LevelOne.DeligneCongruence

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# A level-`p` form congruent to `1` whose Fricke image is divisible by `p`

Let `p` be a prime and `f` a level-one modular form of weight `k` whose `q`-expansion is the
image of a rational power series `F` having a `p`-integral lift congruent to `1` modulo `p`; the
level-one Eisenstein series `E_k` is such a form whenever its multiplier `-2k / B_k` has positive
`p`-adic valuation, for instance when `p - 1` divides `k`
(`TauCeti/NumberTheory/ModularForms/LevelOne/DeligneCongruence.lean`). The form

`g = V₁ f - p ^ k · V_p f`

of level `Γ₁(p)` has expansion `F - p ^ k · F(q ^ p)`, so it is still congruent to `1` modulo
`p`. By `TauCeti/NumberTheory/ModularForms/Fricke/LevelOne.lean` its Fricke image is
`W_p g = p ^ (k - 1) · (V_p f - V₁ f)`, with expansion `p ^ (k - 1) · (F(q ^ p) - F)`. Since `F` is
congruent to `1`, so is `F(q ^ p)`, and `F(q ^ p) - F` is divisible by `p`: every coefficient of
`W_p g` has `p`-adic valuation at least `k`. For the normalized operator `𝒲_p` in even weight,
`𝒲_p g = p ^ (k / 2) · (V_p f - V₁ f)` has every coefficient of valuation at least `1 + k / 2`.

This is the auxiliary form of Ribet's trace step removing the last factor `Γ₀(ℓ)` from the
level: for a weight-`w` form `F` on `Γ₁(N) ∩ Γ₀(ℓ)`, the trace of `F g ^ i` to level `N` is
congruent to `F` once `i` is large, because the Fricke contribution to the trace is divisible by
a power of `ℓ` growing linearly in `i`. With `a = ℓ - 1` for `ℓ > 3` and `a = 4` for `ℓ = 3`, the
Eisenstein series `E_a` satisfies the hypotheses at `p = ℓ`.

## Main results

* `TauCeti.ModularForm.exists_lift_qExpansion_levelRaise_sub_map_toZMod_eq_one`:
  `g = V₁ f - p ^ k · V_p f` is congruent to `1` modulo `p`.
* `TauCeti.ModularForm.exists_qExpansion_frickeOperator_levelRaise_sub_norm_coeff_le`:
  every coefficient of `W_p g` has `p`-adic norm at most `p ^ (-k)`.
* `TauCeti.ModularForm.exists_qExpansion_normalizedFrickeOperator_levelRaise_sub_norm_coeff_le`:
  in even weight every coefficient of `𝒲_p g` has `p`-adic norm at most `p ^ (-(1 + k / 2))`.
* `TauCeti.ModularForm.exists_lift_qExpansion_E_sub_map_toZMod_eq_one`,
  `TauCeti.ModularForm.exists_qExpansion_normalizedFrickeOperator_E_sub_norm_coeff_le`: the
  congruence and the normalized Fricke bound for the Eisenstein series `f = E_k`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, proof of Theorem 2.1,
  Step 4 (author p. 6).
* J.-P. Serre, *Formes modulaires et fonctions zêta `p`-adiques*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), where the same auxiliary form shows that
  `p`-adic modular forms of level `p` have level one.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane PowerSeries ModularForm

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularForm

variable {p : ℕ} [Fact p.Prime]

/-- **The form `V₁ f - p ^ k · V_p f` is congruent to `1` modulo `p`** when the level-one form `f`
of positive weight `k` is. Here `f` has rational expansion `S` with `p`-integral lift `T`
reducing to `1`; the form has rational expansion `S - p ^ k · S(q ^ p)` with `p`-integral lift
`T - p ^ k · T(q ^ p)`, which again reduces to `1`. -/
theorem exists_lift_qExpansion_levelRaise_sub_map_toZMod_eq_one
    {k : ℕ} (hk : k ≠ 0)
    (h₁ : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hp : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : _root_.ModularForm ((Gamma1 1).map (mapGL ℝ)) k) {S : ℚ⟦X⟧} {T : ℤ_[p]⟦X⟧}
    (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f)
    (hT : S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p]))
    (h1 : T.map PadicInt.toZMod = 1) :
    ∃ (S' : ℚ⟦X⟧) (T' : ℤ_[p]⟦X⟧), S'.map (Rat.castHom ℂ) =
        qExpansion 1 ⇑(levelRaise 1 h₁ f - (p : ℂ) ^ (k : ℤ) • levelRaise p hp f) ∧
      S'.map (Rat.castHom ℚ_[p]) = T'.map (algebraMap ℤ_[p] ℚ_[p]) ∧
      T'.map PadicInt.toZMod = 1 := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  refine ⟨S - C ((p : ℚ) ^ k) * S.expand p hp0, T - C ((p : ℤ_[p]) ^ k) * T.expand p hp0,
    ?_, ?_, ?_⟩
  · rw [qExpansion_levelRaise_one_sub_smul_levelRaise h₁ hp, ← hS]
    simp
  · simp [hT]
  · rw [map_sub, map_mul, map_C, map_pow, map_natCast, ZMod.natCast_self, zero_pow hk, map_zero,
      zero_mul, sub_zero, h1]

/-- **Every coefficient of the Fricke image of `V₁ f - p ^ k · V_p f` has `p`-adic norm at most
`p ^ (-k)`** when the level-one form `f` of weight `k` is congruent to `1` modulo `p`. The
witness is `p ^ (k - 1) · (S(q ^ p) - S)`, where `S` is the rational expansion of `f`: the
difference `S(q ^ p) - S` is divisible by `p`, since `S(q ^ p)` and `S` are both congruent
to `1`. -/
theorem exists_qExpansion_frickeOperator_levelRaise_sub_norm_coeff_le {k : ℤ}
    (h₁ : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hp : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : _root_.ModularForm ((Gamma1 1).map (mapGL ℝ)) k) {S : ℚ⟦X⟧} {T : ℤ_[p]⟦X⟧}
    (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f)
    (hT : S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p]))
    (h1 : T.map PadicInt.toZMod = 1) :
    ∃ S' : ℚ⟦X⟧, S'.map (Rat.castHom ℂ) =
        qExpansion 1 (frickeOperator k (levelRaise 1 h₁ f - (p : ℂ) ^ k • levelRaise p hp f)) ∧
      ∀ n, ‖(S'.coeff n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k) := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  refine ⟨C ((p : ℚ) ^ (k - 1)) * (S.expand p hp0 - S), ?_, fun n ↦ ?_⟩
  · rw [qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hp, ← hS]
    simp
  -- The difference `T(q ^ p) - T` lifts `S(q ^ p) - S` and reduces to `1 - 1 = 0`, so each of
  -- its coefficients is divisible by `p`.
  set D := T.expand p hp0 - T
  have hD : (S.expand p hp0 - S).map (Rat.castHom ℚ_[p]) = D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp [D, hT]
  have hDn : ‖D.coeff n‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have h0 : PadicInt.toZMod (D.coeff n) = 0 := by
      have := congrArg (coeff n) (show D.map PadicInt.toZMod = 0 by simp [D, h1])
      simpa using this
    rw [PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.norm_lt_one_iff_dvd, ← zpow_zero (p : ℝ),
      PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one] at h0
    simpa using h0
  have hc : ((S.expand p hp0 - S).coeff n : ℚ_[p]) = (D.coeff n : ℚ_[p]) := by
    simpa [coeff_expand, apply_ite] using congrArg (coeff n) hD
  have hpk : (p : ℝ) ^ (-k) = (p : ℝ) ^ (-(k - 1)) * (p : ℝ) ^ (-1 : ℤ) := by
    rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hp0)]
    congr 1
    ring
  rw [coeff_C_mul, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, hc, norm_mul,
    Padic.norm_p_zpow, ← PadicInt.norm_def, hpk]
  exact mul_le_mul_of_nonneg_left hDn (by positivity)

/-- **Every coefficient of the normalized Fricke image of `V₁ f - p ^ k · V_p f` has `p`-adic norm
at most `p ^ (-(1 + k / 2))`** when the level-one form `f` of even weight `k` is congruent to `1`
modulo `p`. The witness equals `p ^ (k / 2) · (S(q ^ p) - S)`, where `S` is the rational
expansion of `f`. -/
theorem exists_qExpansion_normalizedFrickeOperator_levelRaise_sub_norm_coeff_le {k : ℤ}
    (hk : Even k)
    (h₁ : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hp : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : _root_.ModularForm ((Gamma1 1).map (mapGL ℝ)) k) {S : ℚ⟦X⟧} {T : ℤ_[p]⟦X⟧}
    (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f)
    (hT : S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p]))
    (h1 : T.map PadicInt.toZMod = 1) :
    ∃ S' : ℚ⟦X⟧, S'.map (Rat.castHom ℂ) = qExpansion 1
        (normalizedFrickeOperator k (levelRaise 1 h₁ f - (p : ℂ) ^ k • levelRaise p hp f)) ∧
      ∀ n, ‖(S'.coeff n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 + k / 2)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨S', hS', hn⟩ :=
    exists_qExpansion_frickeOperator_levelRaise_sub_norm_coeff_le h₁ hp f hS hT h1
  obtain ⟨m, rfl⟩ := hk
  refine ⟨C ((p : ℚ) ^ (1 - m)) * S', ?_, fun n ↦ ?_⟩
  · rw [normalizedFrickeOperator_def, LinearMap.smul_apply, FunLike.coe_smul,
      _root_.ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map p), ← hS',
      ← two_mul, atkinLehnerNormalizer_two_mul]
    simp [smul_eq_C_mul]
  · rw [coeff_C_mul, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, norm_mul, Padic.norm_p_zpow,
      show (m + m) / 2 = m by omega, show -(1 + m) = -(1 - m) + -(m + m) by ring,
      zpow_add₀ hp0]
    exact mul_le_mul_of_nonneg_left (hn n) (by positivity)

/-- **The Eisenstein form `E_k - p ^ k · V_p E_k` is congruent to `1` modulo `p`** when the
Eisenstein multiplier `-2k / B_k` has positive `p`-adic valuation, for instance when `p - 1`
divides `k` (`norm_eisensteinMultiplier_lt_one_of_dvd`). -/
theorem exists_lift_qExpansion_E_sub_map_toZMod_eq_one {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1)
    (h₁ : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hp : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ)) :
    let E₁ : _root_.ModularForm ((Gamma1 1).map (mapGL ℝ)) k :=
      mcast rfl (E hk) Gamma1_one_map_eq_SL
    ∃ (S : ℚ⟦X⟧) (T : ℤ_[p]⟦X⟧), S.map (Rat.castHom ℂ) =
        qExpansion 1 ⇑(levelRaise 1 h₁ E₁ - (p : ℂ) ^ (k : ℤ) • levelRaise p hp E₁) ∧
      S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p]) ∧
      T.map PadicInt.toZMod = 1 :=
  exists_lift_qExpansion_levelRaise_sub_map_toZMod_eq_one (by omega) h₁ hp _
    (map_eisensteinQExpansionRat_eq_qExpansion_E hk he) (map_eisensteinQExpansionPadic h.le).symm
    (map_toZMod_eisensteinQExpansionPadic (by simpa only [Padic.eq_padicNorm] using h))

/-- **Every coefficient of the normalized Fricke image of `E_k - p ^ k · V_p E_k` has `p`-adic
valuation at least `1 + k / 2`** when the Eisenstein multiplier `-2k / B_k` has positive `p`-adic
valuation, for instance when `p - 1` divides `k` (`norm_eisensteinMultiplier_lt_one_of_dvd`). -/
theorem exists_qExpansion_normalizedFrickeOperator_E_sub_norm_coeff_le {k : ℕ} (hk : 3 ≤ k)
    (he : Even k) (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1)
    (h₁ : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hp : (Gamma1 p).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ)) :
    let E₁ : _root_.ModularForm ((Gamma1 1).map (mapGL ℝ)) k :=
      mcast rfl (E hk) Gamma1_one_map_eq_SL
    ∃ S : ℚ⟦X⟧, S.map (Rat.castHom ℂ) = qExpansion 1
        (normalizedFrickeOperator k
          (levelRaise 1 h₁ E₁ - (p : ℂ) ^ (k : ℤ) • levelRaise p hp E₁)) ∧
      ∀ n, ‖(S.coeff n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 + (k : ℤ) / 2)) :=
  exists_qExpansion_normalizedFrickeOperator_levelRaise_sub_norm_coeff_le (by exact_mod_cast he)
    h₁ hp _ (map_eisensteinQExpansionRat_eq_qExpansion_E hk he)
    (map_eisensteinQExpansionPadic h.le).symm
    (map_toZMod_eisensteinQExpansionPadic (by simpa only [Padic.eq_padicNorm] using h))

end TauCeti.ModularForm
