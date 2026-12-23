/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Ordering character values by the order of their argument

Adapted from `New.IsIwahoriEigen.antitone_norm` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- Suppose a family of characters has non-increasing absolute values at an element of order one,
and a single positive power kills all the characters on the kernel of the order map. Then the
absolute values are non-increasing at every element of nonnegative order. -/
theorem antitone_norm_of_toAdd_eq {G I : Type*} [Group G] [Preorder I]
    (v : G →* Multiplicative ℤ) (χ : I → G →* ℂˣ) {π x : G} {k m : ℕ}
    (hπ : (v π).toAdd = 1) (hx : (v x).toAdd = k) (hm : m ≠ 0)
    (htame : ∀ u, v u = 1 → ∀ i, χ i u ^ m = 1)
    (hanti : Antitone fun i ↦ ‖(χ i π : ℂ)‖) :
    Antitone fun i ↦ ‖(χ i x : ℂ)‖ := by
  have hu : v (x / π ^ k) = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, hx, hπ]
  have hpow (i : I) : (χ i x : ℂ) ^ m = ((χ i π : ℂ) ^ k) ^ m := by
    have heq : χ i x ^ m = ((χ i π) ^ k) ^ m := by
      simpa [map_div, map_pow, div_pow, div_eq_one] using htame (x / π ^ k) hu i
    exact_mod_cast heq
  intro i j hij
  apply le_of_pow_le_pow_left₀ hm (norm_nonneg _)
  rw [← norm_pow, ← norm_pow, hpow i, hpow j]
  simp only [norm_pow]
  exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hanti hij) _) _

end MonoidHom
