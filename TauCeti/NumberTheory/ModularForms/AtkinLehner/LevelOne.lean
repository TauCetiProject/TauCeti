/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Gamma1
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelRaise
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation

/-!
# Atkin–Lehner operators on level-one forms raised to level `N`

Let `Q` be an exact divisor of `N` and `W` an Atkin–Lehner matrix of level `N` for `Q`. For a
level-one form `f` of weight `k`, the two level-raises `V₁ f = f` and `V_Q f = f(Qτ)`, read at
level `Γ₁(N)`, are exchanged by `W_Q`:

```text
W_Q (V₁ f) = Q ^ (k - 1) · V_Q f,        W_Q (V_Q f) = Q⁻¹ · V₁ f.
```

Both are the level-raise intertwining relation
`diag(d, 1) · W = d₁ · (W' · diag(e, 1))` of
`TauCeti/NumberTheory/ModularForms/AtkinLehner/LevelRaise.lean` read at the lower level `1`, where
the Atkin–Lehner matrix `W'` lies in `SL₂(ℤ)` and fixes `f`. Hence the form
`g = V₁ f - Q ^ k · V_Q f` of level `Γ₁(N)` has Atkin–Lehner image
`W_Q g = Q ^ (k - 1) · (V_Q f - V₁ f)`. At `Q = N` these are the Fricke identities of
`TauCeti/NumberTheory/ModularForms/Fricke/LevelOne.lean`.

In Ribet's trace step removing a factor `Γ₀(ℓ)` from the level `N`, `f` is a level-one Eisenstein
series congruent to `1` modulo `ℓ`. Then `g` is still congruent to `1`, while `W_ℓ g` is divisible
by `ℓ ^ k`, which drives the Atkin–Lehner term of the trace of `F g ^ i` to `0` modulo `ℓ`.

## Main results

* `TauCeti.atkinLehnerOperatorGamma1_levelRaise_one_of_levelOne`,
  `TauCeti.atkinLehnerOperatorGamma1_levelRaise_self_of_levelOne`: `W_Q` sends `V₁ f` to
  `Q ^ (k - 1) · V_Q f` and `V_Q f` to `Q⁻¹ · V₁ f`.
* `TauCeti.atkinLehnerOperatorGamma1_levelRaise_one_sub_smul_levelRaise`: the Atkin–Lehner image of
  `V₁ f - Q ^ k · V_Q f`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 4.
* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {k : ℤ}

/-- An Atkin–Lehner matrix for the divisor `1` has determinant one, so it acts trivially on a
level-one form. -/
private theorem slash_atkinLehnerGL_one_of_levelOne {N₁ : ℕ}
    {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : IsAtkinLehnerMatrix N₁ 1 W)
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    ⇑f ∣[k] atkinLehnerGL one_pos hW = ⇑f := by
  let γ : SL(2, ℤ) := ⟨W, by rw [hW.det_eq, Nat.cast_one]⟩
  have hγ : atkinLehnerGL one_pos hW = mapGL ℝ γ := by
    refine Units.ext ?_
    rw [coe_atkinLehnerGL, mapGL_coe_matrix]
    -- both sides are `W` with its entries cast to `ℝ`
    rfl
  rw [hγ]
  refine SlashInvariantForm.slash_action_eqn f _ ?_
  rw [Gamma1_one_map_eq_SL]
  exact ⟨γ, rfl⟩

variable [NeZero Q]

/-- **The Atkin–Lehner operator sends `V₁ f` to `Q ^ (k - 1) · V_Q f`** for a level-one form `f`:
the level-raise intertwining relation at `d = 1`, `e = Q`, with lower level `1`. -/
theorem atkinLehnerOperatorGamma1_levelRaise_one_of_levelOne (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hQ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL Q)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1 (NeZero.pos Q) hQN h k (ModularForm.levelRaise 1 h₁ f) =
      (Q : ℂ) ^ (k - 1) • ModularForm.levelRaise Q hQ f := by
  obtain ⟨R, hR⟩ := hQN
  obtain ⟨W', hW', hmul⟩ := h.exists_scaleGL_mul_atkinLehnerGL (d₁ := 1) (d₂ := 1) (e₁ := Q)
    (Q₁ := 1) (M' := 1) (e₂ := R) (NeZero.pos Q) one_pos (by ring) (by rw [hR]; ring)
  have := h.smul_slash_scaleGL_slash_atkinLehnerGL (NeZero.pos Q) one_pos hW' hmul (k := k) ⇑f
  simp only [mul_one, Nat.cast_one, one_zpow, one_smul, inv_one, one_mul,
    slash_atkinLehnerGL_one_of_levelOne hW' f] at this
  ext τ
  rw [coe_atkinLehnerOperatorGamma1, ModularForm.coe_levelRaise, FunLike.coe_smul,
    ModularForm.coe_levelRaise, Nat.cast_one, one_zpow, one_smul]
  exact congrFun this τ

/-- **The Atkin–Lehner operator sends `V_Q f` to `Q⁻¹ · V₁ f`** for a level-one form `f`: the
level-raise intertwining relation at `d = Q`, `e = 1`, with lower level `1`. -/
theorem atkinLehnerOperatorGamma1_levelRaise_self_of_levelOne (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hQ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL Q)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1 (NeZero.pos Q) hQN h k (ModularForm.levelRaise Q hQ f) =
      (Q : ℂ)⁻¹ • ModularForm.levelRaise 1 h₁ f := by
  obtain ⟨R, hR⟩ := hQN
  obtain ⟨W', hW', hmul⟩ := h.exists_scaleGL_mul_atkinLehnerGL (d₁ := Q) (d₂ := 1) (e₁ := 1)
    (Q₁ := 1) (M' := 1) (e₂ := R) (NeZero.pos Q) one_pos (by ring) (by rw [hR]; ring)
  have := h.smul_slash_scaleGL_slash_atkinLehnerGL (NeZero.pos Q) one_pos hW' hmul (k := k) ⇑f
  simp only [mul_one, Nat.cast_one, one_zpow, one_smul,
    slash_atkinLehnerGL_one_of_levelOne hW' f] at this
  ext τ
  rw [coe_atkinLehnerOperatorGamma1, ModularForm.coe_levelRaise, FunLike.coe_smul,
    ModularForm.coe_levelRaise, Nat.cast_one, one_zpow, one_smul]
  exact congrFun this τ

/-- **The Atkin–Lehner image of `V₁ f - Q ^ k · V_Q f`** for a level-one form `f` of weight `k`
is `Q ^ (k - 1) · (V_Q f - V₁ f)`. -/
theorem atkinLehnerOperatorGamma1_levelRaise_one_sub_smul_levelRaise (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hQ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL Q)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1 (NeZero.pos Q) hQN h k
        (ModularForm.levelRaise 1 h₁ f - (Q : ℂ) ^ k • ModularForm.levelRaise Q hQ f) =
      (Q : ℂ) ^ (k - 1) • (ModularForm.levelRaise Q hQ f - ModularForm.levelRaise 1 h₁ f) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  rw [map_sub, map_smul, atkinLehnerOperatorGamma1_levelRaise_one_of_levelOne hQN h h₁ hQ,
    atkinLehnerOperatorGamma1_levelRaise_self_of_levelOne hQN h h₁ hQ, smul_smul,
    ← zpow_sub_one₀ hQ0, smul_sub]

end TauCeti
