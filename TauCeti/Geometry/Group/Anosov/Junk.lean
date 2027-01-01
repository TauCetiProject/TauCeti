/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Anosov

/-!
# Degenerate indices for the `k`-Anosov condition

For `k = 0` or `k ≥ d`, the `k`-th singular-value gap is the junk value `0`. The `k`-Anosov
condition then imposes no constraint on the gaps: it says exactly that the word length `|·|_S` is
bounded on `Γ`. In particular, over a finite generating family this means that `Γ` is finite.

This file records the general statement `isKAnosov_iff_bounded_wordLength_of_gap_eq_zero`, its
specialisations to `k = 0` and `Fintype.card n ≤ k`, and the combined degenerate-index criterion.
It closes the "junk value" item of `HigherTeichmullerTheoryDictionary` §4.1.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Group.Generators

variable {𝕜 n Γ ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- If the `k`-th singular-value gap vanishes identically, then `k`-Anosov is equivalent to
bounded word length on `Γ`. -/
theorem isKAnosov_iff_bounded_wordLength_of_gap_eq_zero (S : Group.Generators Γ ι)
    (ρ : Γ →* GL n 𝕜) {k : ℕ} (hgap : ∀ g : GL n 𝕜, singularValueGap k g = 0) :
    S.IsKAnosov k ρ ↔ ∃ C : ℕ, ∀ γ : Γ, S.wordLength γ ≤ C := by
  constructor
  · intro h
    obtain ⟨c, hc, C, _hC, hle⟩ := isKAnosov_iff.1 h
    refine ⟨⌈C / c⌉₊, fun γ ↦ ?_⟩
    have hγ : c * (S.wordLength γ : ℝ) - C ≤ 0 := by
      have h0 := hgap (ρ γ)
      have := hle γ
      linarith
    have hle'' : (S.wordLength γ : ℝ) * c ≤ C := by
      rw [mul_comm]
      linarith
    have hdiv : (S.wordLength γ : ℝ) ≤ C / c := (le_div_iff₀ hc).2 hle''
    have hceil : (S.wordLength γ : ℝ) ≤ (⌈C / c⌉₊ : ℝ) := hdiv.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  · rintro ⟨C, hC⟩
    refine isKAnosov_iff.2 ⟨1, one_pos, (C : ℝ), by positivity, fun γ ↦ ?_⟩
    have hγ : (S.wordLength γ : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC γ
    rw [hgap (ρ γ)]
    simp only [one_mul]
    linarith

/-- For `k = 0`, the `k`-Anosov condition says only that word length is bounded. -/
theorem isKAnosov_zero_iff (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜) :
    S.IsKAnosov 0 ρ ↔ ∃ C : ℕ, ∀ γ : Γ, S.wordLength γ ≤ C :=
  isKAnosov_iff_bounded_wordLength_of_gap_eq_zero S ρ singularValueGap_zero

/-- For `k ≥ Fintype.card n`, the `k`-Anosov condition says only that word length is bounded. -/
theorem isKAnosov_of_card_le_iff (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜) {k : ℕ}
    (hk : Fintype.card n ≤ k) :
    S.IsKAnosov k ρ ↔ ∃ C : ℕ, ∀ γ : Γ, S.wordLength γ ≤ C :=
  isKAnosov_iff_bounded_wordLength_of_gap_eq_zero S ρ (singularValueGap_of_card_le hk)

/-- For every degenerate index `k = 0` or `Fintype.card n ≤ k`, the `k`-Anosov condition is
exactly bounded word length on `Γ`. -/
theorem isKAnosov_iff_bounded_wordLength_of_junk (S : Group.Generators Γ ι) (ρ : Γ →* GL n 𝕜)
    {k : ℕ} (hk : k = 0 ∨ Fintype.card n ≤ k) :
    S.IsKAnosov k ρ ↔ ∃ C : ℕ, ∀ γ : Γ, S.wordLength γ ≤ C := by
  rcases hk with rfl | hk
  · exact isKAnosov_zero_iff S ρ
  · exact isKAnosov_of_card_le_iff S ρ hk

end Group.Generators

end

end
