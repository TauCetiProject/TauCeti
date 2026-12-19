/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.InnerProduct

/-!
# Exact Hilbert-space type and cotype constants

At moment two the optimal type-two and cotype-two constants of a nonzero inner product
space are one, for any sign-symmetric probability law supported on the scalar unit sphere.
Thus the formulas cover real signs and uniform complex phases with the same normalization.
The fixed-length formulas hold at every positive length. The zero space retains constant zero,
and none of the results needs completeness.

These are the normalization identities for transporting Hilbert geometry along embeddings.
They follow from `MeasureTheory.Measure.lawNorm_two_eq_norm_toLp` and the ratio definitions
of the optimal constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]

/-- At moment two every fixed-length Hilbert-space type-two constant is at most one,
including at length zero and on the zero space. -/
theorem typeAt_two_two_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (n : ℕ) :
    typeAt E ν 2 2 n ≤ 1 := by
  rw [typeAt_le_iff]
  intro x
  simp [lawNorm_two_eq_norm_toLp ν hν x]

/-- At moment two every fixed-length Hilbert-space cotype-two constant is at most one,
including at length zero and on the zero space. -/
theorem cotypeAt_two_two_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (n : ℕ) :
    cotypeAt E ν 2 2 n ≤ 1 := by
  rw [cotypeAt_def]
  exact iSup_le fun x ↦ by simp [lawNorm_two_eq_norm_toLp ν hν x]

variable [Nontrivial E]

/-- At each positive length, a nonzero inner product space has optimal type-two
constant one at moment two. -/
@[simp]
theorem typeAt_two_two_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {n : ℕ} (hn : 0 < n) :
    typeAt E ν 2 2 n = 1 := by
  classical
  apply le_antisymm (typeAt_two_two_le_one hν n)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : Fin n → E := Pi.single ⟨0, hn⟩ v
  have hx : ENNReal.ofReal ‖WithLp.toLp 2 x‖ ≠ 0 := by
    simpa [x] using hv
  have h := div_le_typeAt (ν := ν) (p := 2) (s := 2) x
  rw [lawNorm_two_eq_norm_toLp ν hν x, ENNReal.div_self hx ENNReal.ofReal_ne_top] at h
  exact h

/-- At each positive length, a nonzero inner product space has optimal cotype-two
constant one at moment two. -/
@[simp]
theorem cotypeAt_two_two_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {n : ℕ} (hn : 0 < n) :
    cotypeAt E ν 2 2 n = 1 := by
  simpa only [typeAt_def, cotypeAt_def, lawNorm_two_eq_norm_toLp ν hν] using
    typeAt_two_two_eq_one (E := E) hν hn

/-- A nonzero inner product space has optimal type-two constant one at moment two. -/
@[simp]
theorem tau_two_two_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : tau E ν 2 2 = 1 := by
  apply le_antisymm
  · rw [tau_def]
    exact iSup_le (typeAt_two_two_le_one hν)
  simpa [typeAt_two_two_eq_one hν Nat.zero_lt_one] using
    typeAt_le_tau (E := E) (ν := ν) (p := 2) (s := 2) 1

/-- A nonzero inner product space has optimal cotype-two constant one at moment two. -/
@[simp]
theorem cot_two_two_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : cot E ν 2 2 = 1 := by
  apply le_antisymm
  · rw [cot_def]
    exact iSup_le (cotypeAt_two_two_le_one hν)
  simpa [cotypeAt_two_two_eq_one hν Nat.zero_lt_one] using
    cotypeAt_le_cot (E := E) (ν := ν) (q := 2) (s := 2) 1

end TauCeti.TypeCotype
