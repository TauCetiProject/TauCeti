/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelOne
public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized

import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# The Fricke operator on level-one forms raised to level `N`

The Fricke operator `W_N` is the Atkin–Lehner operator `W_Q` at `Q = N`
(`atkinLehnerOperatorGamma1_fricke`). The level-one identities of
`TauCeti/NumberTheory/ModularForms/AtkinLehner/LevelOne.lean` at `Q = N` therefore show that
`W_N` exchanges the two level-raises of a level-one form `f` of weight `k`:

```text
W_N (V₁ f) = N ^ (k - 1) · V_N f,        W_N (V_N f) = N⁻¹ · V₁ f.
```

Hence the form `g = V₁ f - N ^ k · V_N f` of level `Γ₁(N)` has Fricke image
`W_N g = N ^ (k - 1) · (V_N f - V₁ f)`, which in even weight `k` reads
`𝒲_N g = N ^ (k / 2) · (V_N f - V₁ f)` for the normalized operator `𝒲_N`. On `q`-expansions,
`g` has expansion `F - N ^ k · F(q ^ N)` and `W_N g` has expansion
`N ^ (k - 1) · (F(q ^ N) - F)`, where `F` is the expansion of `f`. When `f` is a level-one
Eisenstein series congruent to `1` modulo a prime `N = p`, this is the auxiliary form of the
trace argument removing a factor `Γ₀(p)` from the level: `g` is still congruent to `1`, while
its Fricke image is divisible by a large power of `p`
(see `TauCeti/NumberTheory/ModularForms/LevelOne/FrickeCongruence.lean`).

## Main results

* `TauCeti.frickeOperator_levelRaise_one_of_levelOne`,
  `TauCeti.frickeOperator_levelRaise_self_of_levelOne`: `W_N` sends `V₁ f` to `N ^ (k - 1) · V_N f`
  and `V_N f` to `N⁻¹ · V₁ f`.
* `TauCeti.frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  `TauCeti.normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the Fricke image of
  `V₁ f - N ^ k · V_N f`, raw and normalized.
* `TauCeti.qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  `TauCeti.qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the
  `q`-expansions of its Fricke images. The expansions of `V_N f - V₁ f` and of
  `V₁ f - N ^ k · V_N f` themselves are `TauCeti.qExpansion_levelRaise_sub_levelRaise_one` and
  `TauCeti.qExpansion_levelRaise_one_sub_smul_levelRaise` in
  `TauCeti/NumberTheory/ModularForms/Degeneracy.lean`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, proof of Theorem 2.1,
  Step 4 (author p. 6).
* J.-P. Serre, *Formes modulaires et fonctions zêta `p`-adiques*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), where the same auxiliary form shows that
  `p`-adic modular forms of level `p` have level one.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane PowerSeries

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {k : ℤ}

variable {N : ℕ} [NeZero N]

/-- **The Fricke operator sends `V₁ f` to `N ^ (k - 1) · V_N f`** for a level-one form `f`. -/
theorem frickeOperator_levelRaise_one_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise 1 h₁ f) =
      (N : ℂ) ^ (k - 1) • ModularForm.levelRaise N hN f := by
  rw [← atkinLehnerOperatorGamma1_fricke]
  exact atkinLehnerOperatorGamma1_levelRaise_one_of_levelOne dvd_rfl isAtkinLehnerMatrix_fricke h₁
    hN f

/-- **The Fricke operator sends `V_N f` to `N⁻¹ · V₁ f`** for a level-one form `f`. -/
theorem frickeOperator_levelRaise_self_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise N hN f) =
      (N : ℂ)⁻¹ • ModularForm.levelRaise 1 h₁ f := by
  rw [← atkinLehnerOperatorGamma1_fricke]
  exact atkinLehnerOperatorGamma1_levelRaise_self_of_levelOne dvd_rfl isAtkinLehnerMatrix_fricke h₁
    hN f

/-- **The Fricke image of `V₁ f - N ^ k · V_N f`** for a level-one form `f` of weight `k` is
`N ^ (k - 1) · (V_N f - V₁ f)`. -/
theorem frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k - 1) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  rw [← atkinLehnerOperatorGamma1_fricke]
  exact atkinLehnerOperatorGamma1_levelRaise_one_sub_smul_levelRaise dvd_rfl
    isAtkinLehnerMatrix_fricke h₁ hN f

/-- **The normalized Fricke image of `V₁ f - N ^ k · V_N f`** for a level-one form `f` of even
weight `k` is `N ^ (k / 2) · (V_N f - V₁ f)`. -/
theorem normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise (hk : Even k)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k / 2) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  rw [normalizedFrickeOperator_def, LinearMap.smul_apply,
    frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, smul_smul,
    atkinLehnerNormalizer_mul_zpow_sub_one (NeZero.ne N) hk]

/-- **The `q`-expansion of the Fricke image of `V₁ f - N ^ k · V_N f`** is
`N ^ (k - 1) · (F(q ^ N) - F)`, where `F` is the `q`-expansion of the level-one form `f`. -/
theorem qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 (frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f)) =
      C ((N : ℂ) ^ (k - 1)) * ((qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f) := by
  rw [frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    qExpansion_levelRaise_sub_levelRaise_one, smul_eq_C_mul]

/-- **The `q`-expansion of the normalized Fricke image of `V₁ f - N ^ k · V_N f`** is
`N ^ (k / 2) · (F(q ^ N) - F)` in even weight `k`, where `F` is the `q`-expansion of the
level-one form `f`. -/
theorem qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise (hk : Even k)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 (normalizedFrickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f)) =
      C ((N : ℂ) ^ (k / 2)) * ((qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f) := by
  rw [normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise hk h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    qExpansion_levelRaise_sub_levelRaise_one, smul_eq_C_mul]

end TauCeti
