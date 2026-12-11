/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.OldSpace

import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# The Fricke operator on level-one forms raised to level `N`

At level one the Fricke matrix `W₁ = !![0, -1; 1, 0]` is the inversion `S`, which lies in the
modular group, so `W₁` fixes every level-one form. Feeding this into the intertwining relation
`W_N (V_d f) = d⁻¹ · e ^ (k - 1) · V_e (W_M f)` of
`TauCeti/NumberTheory/ModularForms/Fricke/OldSpace.lean` at `M = 1` shows that the Fricke operator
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

* `TauCeti.frickeGL_one`: the Fricke matrix of level one is the image of `S`.
* `TauCeti.frickeOperator_one_apply`: `W₁` fixes every level-one form.
* `TauCeti.frickeOperator_levelRaise_one_of_levelOne`,
  `TauCeti.frickeOperator_levelRaise_self_of_levelOne`: `W_N` sends `V₁ f` to `N ^ (k - 1) · V_N f`
  and `V_N f` to `N⁻¹ · V₁ f`.
* `TauCeti.frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  `TauCeti.normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the Fricke image of
  `V₁ f - N ^ k · V_N f`, raw and normalized.
* `TauCeti.qExpansion_levelRaise_one_sub_smul_levelRaise`,
  `TauCeti.qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  `TauCeti.qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the
  `q`-expansions of this form and of its Fricke images.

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

/-- **The Fricke matrix of level one is the inversion `S`**: `!![0, -1; 1, 0]` is the image of
`S ∈ SL(2, ℤ)` in `GL (Fin 2) ℝ`. -/
theorem frickeGL_one : frickeGL ℝ 1 = mapGL ℝ ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_frickeGL, ModularGroup.S]

/-- **The Fricke operator of level one is the identity**: `W₁ = S` lies in `Γ₁(1) = SL(2, ℤ)`, so
it fixes every level-one form. -/
@[simp]
theorem frickeOperator_one_apply (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator (N := 1) k f = f := by
  have hS : frickeGL ℝ 1 ∈ (Gamma1 1).map (mapGL ℝ) := by
    rw [Gamma1_one_map_eq_SL, frickeGL_one]
    exact ⟨_, rfl⟩
  exact DFunLike.coe_injective <| by
    rw [coe_frickeOperator, SlashInvariantForm.slash_action_eqn f _ hS]

variable {N : ℕ} [NeZero N]

/-- **The Fricke operator sends `V₁ f` to `N ^ (k - 1) · V_N f`** for a level-one form `f`: this
is the intertwining relation of `frickeOperator_levelRaise` at `d = 1`, `e = N`, together with
`W₁ f = f`. -/
theorem frickeOperator_levelRaise_one_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise 1 h₁ f) =
      (N : ℂ) ^ (k - 1) • ModularForm.levelRaise N hN f := by
  rw [frickeOperator_levelRaise (by simp) h₁ hN f, frickeOperator_one_apply]
  simp

/-- **The Fricke operator sends `V_N f` to `N⁻¹ · V₁ f`** for a level-one form `f`: this is the
intertwining relation of `frickeOperator_levelRaise` at `d = N`, `e = 1`, together with
`W₁ f = f`. -/
theorem frickeOperator_levelRaise_self_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise N hN f) =
      (N : ℂ)⁻¹ • ModularForm.levelRaise 1 h₁ f := by
  rw [frickeOperator_levelRaise (by simp) hN h₁ f, frickeOperator_one_apply]
  simp

/-- **The Fricke image of `V₁ f - N ^ k · V_N f`** for a level-one form `f` of weight `k` is
`N ^ (k - 1) · (V_N f - V₁ f)`. -/
theorem frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k - 1) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [map_sub, map_smul, frickeOperator_levelRaise_one_of_levelOne h₁ hN,
    frickeOperator_levelRaise_self_of_levelOne h₁ hN, smul_smul, ← zpow_sub_one₀ hN0, smul_sub]

/-- **The normalized Fricke image of `V₁ f - N ^ k · V_N f`** for a level-one form `f` of even
weight `k` is `N ^ (k / 2) · (V_N f - V₁ f)`. -/
theorem normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise (hk : Even k)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k / 2) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  have hs : atkinLehnerNormalizer N k * (N : ℂ) ^ (k - 1) = (N : ℂ) ^ (k / 2) := by
    obtain ⟨m, rfl⟩ := hk
    rw [← two_mul, atkinLehnerNormalizer_two_mul,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    congr 1
    omega
  rw [normalizedFrickeOperator_def, LinearMap.smul_apply,
    frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, smul_smul, hs]

/-- **The `q`-expansion of `V₁ f - N ^ k · V_N f`** is `F - N ^ k · F(q ^ N)`, where `F` is the
`q`-expansion of the level-one form `f`. -/
theorem qExpansion_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 ⇑(ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      qExpansion 1 f - C ((N : ℂ) ^ k) * (qExpansion 1 f).expand N (NeZero.ne N) := by
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  have hN1 := one_mem_strictPeriods_Gamma1_map N
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hN1, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
    ModularForm.qExpansion_levelRaise h1 hN, expand_one, AlgHom.id_apply, smul_eq_C_mul]

/-- **The `q`-expansion of the Fricke image of `V₁ f - N ^ k · V_N f`** is
`N ^ (k - 1) · (F(q ^ N) - F)`, where `F` is the `q`-expansion of the level-one form `f`. -/
theorem qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 (frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f)) =
      C ((N : ℂ) ^ (k - 1)) * ((qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f) := by
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  have hN1 := one_mem_strictPeriods_Gamma1_map N
  rw [frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hN1, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
    ModularForm.qExpansion_levelRaise h1 hN, expand_one, AlgHom.id_apply, smul_eq_C_mul]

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
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  have hN1 := one_mem_strictPeriods_Gamma1_map N
  rw [normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise hk h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hN1, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
    ModularForm.qExpansion_levelRaise h1 hN, expand_one, AlgHom.id_apply, smul_eq_C_mul]

end TauCeti
