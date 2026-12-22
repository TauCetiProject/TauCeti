/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Trace
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

/-!
# Closing strands of a Jones–Wenzl projection

Suppose the quantum integers `[1]` through `[n + 1]` are units. In the diagram algebra,
closing the last strand of the Jones–Wenzl projection on `n + 1` strands gives the projection
on `n` strands scaled by `[n + 2] / [n + 1]`. This holds even when `[n + 2]` vanishes.

For the partial trace over the rational function field see J. Chen, *The Temperley–Lieb
categories and skein modules*, arXiv:1502.06845, p. 16, before Proposition 2.3.6.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- Closing the rightmost strand multiplies the preceding Jones–Wenzl projection by
the ratio of successive quantum dimensions. -/
theorem condExp_toTLAlg_jonesWenzl (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    TLAlg.condExp R δ n (toTLAlg R δ (n + 1) (jonesWenzl δ (n + 1))) =
      (qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1))) •
        toTLAlg R δ n (jonesWenzl δ n) := by
  rw [qInt_add_two_mul_inverse δ n (h _ (by simp))]
  cases n with
  | zero => simp
  | succ m =>
    have hidem := isIdempotentElem_jonesWenzl (n := m + 1) (δ := δ)
      fun k hk ↦ h k (Finset.Icc_subset_Icc le_rfl (Nat.le_succ _) hk)
    rw [jonesWenzl_add_two]
    simp only [map_sub, map_smul, map_mul, toTLAlg_strandIncl, toTLAlg_e,
      TLAlg.condExp_incl, TLAlg.condExp_incl_mul_e_last_mul_incl]
    rw [← map_mul, hidem.eq, sub_smul]

end TauCeti.TemperleyLieb
