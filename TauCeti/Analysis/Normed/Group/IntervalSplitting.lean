/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Norm bounds for repeated interval splitting

`TauCeti.norm_le_of_halves` gives a geometric bound with factor `r ^ n` at level `n`.
This factor decays when `r < 1`. For midpoint splits and a power bound of exponent `γ`,
`TauCeti.norm_le_of_midpoint` gives `r = 2 ^ (1 - γ)`.
-/

public section

namespace TauCeti

/-- If each increment splits into two increments of the preceding level and the sum of their
weights is at most `r` times the original weight, the initial norm bound gains a factor `r ^ n`
at level `n`. -/
theorem norm_le_of_halves {ι F : Type*} [Preorder ι] [SeminormedAddGroup F] {a b : ι}
    {G : ℕ → ι → ι → F} {w : ι → ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖G 0 s t‖ ≤ w s t)
    (hsucc : ∀ n s t, a ≤ s → s ≤ t → t ≤ b →
      ∃ u, s ≤ u ∧ u ≤ t ∧ G (n + 1) s t = G n s u + G n u t ∧
        w s u + w u t ≤ w s t * r)
    (n : ℕ) {s t : ι} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖G n s t‖ ≤ w s t * r ^ n := by
  induction n generalizing s t with
  | zero => simpa using h0 s t hs hst ht
  | succ n ih =>
    obtain ⟨u, hsu, hut, hG, hw⟩ := hsucc n s t hs hst ht
    rw [hG, pow_succ', ← mul_assoc]
    refine (norm_add_le _ _).trans ((add_le_add (ih hs hsu (hut.trans ht))
      (ih (hs.trans hsu) hut ht)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hw (pow_nonneg hr _)

/-- For a midpoint recurrence with an initial power bound of exponent `γ`, each dyadic
level contributes a factor `2 ^ (1 - γ)` to the bound. -/
theorem norm_le_of_midpoint {E : Type*} [SeminormedAddGroup E] {a b γ K : ℝ}
    {G : ℕ → ℝ → ℝ → E}
    (h0 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖G 0 s t‖ ≤ K * (t - s) ^ γ)
    (hsucc : ∀ n s t, a ≤ s → s ≤ t → t ≤ b →
      G (n + 1) s t = G n s ((s + t) / 2) + G n ((s + t) / 2) t)
    (n : ℕ) : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
      ‖G n s t‖ ≤ K * (t - s) ^ γ * (2 ^ (1 - γ)) ^ n := by
  intro s t hs hst ht
  refine norm_le_of_halves (w := fun s t ↦ K * (t - s) ^ γ) (by positivity) h0 ?_ n hs hst ht
  intro n s t hs hst ht
  refine ⟨(s + t) / 2, by linarith, by linarith, hsucc n s t hs hst ht, le_of_eq ?_⟩
  rw [show (s + t) / 2 - s = (t - s) / 2 by ring,
    show t - (s + t) / 2 = (t - s) / 2 by ring,
    Real.div_rpow (sub_nonneg.mpr hst) zero_le_two, Real.rpow_sub zero_lt_two, Real.rpow_one]
  ring

end TauCeti
