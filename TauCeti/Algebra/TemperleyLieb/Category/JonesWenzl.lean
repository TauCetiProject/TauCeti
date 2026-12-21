/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.QuantumDimension

/-!
# Closing strands of a Jones–Wenzl projection

In the diagram algebra, closing the last strand of the projection on `n + 1` strands
gives the projection on `n` strands scaled by `[n + 2] / [n + 1]`. Closing all strands
gives `[n + 2]`. Neither formula requires the numerator to be a unit, so both apply
at the first vanishing quantum integer.

For the partial trace over the rational function field see J. Chen, *The Temperley–Lieb
categories and skein modules*, arXiv:1502.06845, p. 16, before Proposition 2.3.6.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- The diagrammatic trace of the Jones–Wenzl projection is its quantum dimension. -/
theorem trace_toTLAlg_jonesWenzl (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    TLAlg.trace R δ n (toTLAlg R δ n (jonesWenzl δ n)) = qInt R δ (n + 1) := by
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
    isMarkovTrace_trace_comp_toTLAlg.map_jonesWenzl n h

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
