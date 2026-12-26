/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Puncture
public import TauCeti.Analysis.Calculus.FlatMultiplier.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Multipliers of flat functions singular at one point

The derivatives of a punctured symbol (`TauCeti.IsPuncturedSymbol`) are bounded near the origin by
powers of the distance to it, so a punctured symbol which is smooth away from the origin is a
multiplier of the functions flat at the origin (`TauCeti.IsPuncturedSymbol.isFlatMultiplierOn`).
The basic examples are the inverse powers of the variable (`TauCeti.isFlatMultiplierOn_inv_pow`) and
the logarithm of the norm (`TauCeti.isFlatMultiplierOn_log_norm`).
-/

public section

open Metric Set
open scoped ContDiff

namespace TauCeti

/-- A punctured symbol which is smooth on `U` away from the origin is a multiplier of flat functions
along `{0}`. -/
theorem IsPuncturedSymbol.isFlatMultiplierOn {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ℓ : ℝ} {φ : E → G} {U : Set E}
    (hφ : IsPuncturedSymbol ℓ φ) (hs : ∀ x ∈ U \ {0}, ContDiffAt ℝ ∞ φ x) :
    IsFlatMultiplierOn φ {0} U where
  contDiffAt := hs
  exists_isBigO x hx n := by
    obtain rfl : x = 0 := hx.2
    -- `D^n φ` is `O(‖y‖ ^ (ℓ - n))`, and `-N ≤ ℓ - n` for some natural number `N`.
    obtain ⟨N, hN⟩ := exists_nat_ge (n - ℓ)
    refine ⟨N, ?_⟩
    simp only [closure_singleton, infDist_singleton, dist_zero_right]
    refine ((hφ.mono (m := n - N) (by linarith)).isBigO_iteratedFDeriv n).congr_right fun y ↦ ?_
    rw [show (n : ℝ) - N - n = -(N : ℝ) by ring, Real.rpow_neg (norm_nonneg y),
      Real.rpow_natCast, inv_pow]

/-- The inverse of a power of the variable is a multiplier of flat functions along `{0}`. -/
theorem isFlatMultiplierOn_inv_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (n : ℕ) (U : Set 𝕜) : IsFlatMultiplierOn (fun z : 𝕜 ↦ (z ^ n)⁻¹) {0} U := by
  have h := isPuncturedSymbol_zpow (𝕜 := 𝕜) (-n)
  simp only [zpow_neg, zpow_natCast] at h
  refine h.isFlatMultiplierOn fun z hz ↦ ?_
  simpa using (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).zpow (m := -n) (Or.inl hz.2)

/-- The logarithm of the norm is a multiplier of flat functions along `{0}`. -/
theorem isFlatMultiplierOn_log_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) : IsFlatMultiplierOn (fun z : E ↦ Real.log ‖z‖) {0} U :=
  (isPuncturedSymbol_log_norm neg_one_lt_zero).isFlatMultiplierOn fun _ hz ↦
    (contDiffAt_norm ℝ hz.2).log (norm_ne_zero_iff.2 hz.2)

end TauCeti
