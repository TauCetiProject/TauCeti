/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger
public import TauCeti.Analysis.Fourier.STFT.ChangeOfWindow

/-!
# Changing the window in Feichtinger's algebra

Moyal orthogonality bounds the modulus of a short-time Fourier transform by a convolution.
This gives equivalent norms for all nonzero windows in Feichtinger's algebra.
Conversely, an integrable coefficient with both inputs nonzero forces both to belong
to the algebra.

See Faulhuber, *Time-Frequency Analysis*, (8.4) and Lemma 8.19, and Jakobsen,
*On a (no longer) new Segal algebra*, Propositions 4.5 and 4.10.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "S₀" => FeichtingerAlgebra E
local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

variable {g f : Lp ℂ 2 (volume : Measure E)}

/-- The two comparison inequalities between the Gaussian and a second window in
Feichtinger's algebra. They hold even for the zero window, for which the lower bound is zero. -/
theorem window_bounds (hf : Integrable (stft γ f)) (hg : Integrable (stft γ g)) :
    Integrable (stft g f) ∧
    (∫ z, ‖stft g f z‖) ≤ (∫ z, ‖stft γ g z‖) * (∫ z, ‖stft γ f z‖) ∧
    ‖g‖ ^ 2 * (∫ z, ‖stft γ f z‖) ≤ (∫ z, ‖stft γ g z‖) * (∫ z, ‖stft g f z‖) := by
  have hgf := integrable_stft_of_common_window (u := γ)
    (ne_zero_of_norm_ne_zero (by simp)) hf hg
  refine ⟨hgf, ?_, ?_⟩
  · rw [mul_comm, integral_norm_stft_comm γ g]
    simpa [inner_self_eq_norm_sq_to_K] using
      norm_inner_mul_integral_norm_stft_le hf (integrable_stft_comm.mp hg)
  · rw [mul_comm (∫ z, ‖stft γ g z‖)]
    simpa [inner_self_eq_norm_sq_to_K] using norm_inner_mul_integral_norm_stft_le hgf hg

namespace FeichtingerAlgebra

/-- Two elements of Feichtinger's algebra have an integrable cross-coefficient. -/
theorem integrable_stft_toL2 (g f : S₀) : Integrable (stft g.toL2 f.toL2) :=
  (window_bounds f.integrable_stft g.integrable_stft).1

/-- The L¹ norm of a cross-coefficient is at most the product of the two algebra norms. -/
theorem integral_norm_stft_le (g f : S₀) :
    (∫ z, ‖stft g.toL2 f.toL2 z‖) ≤ ‖g‖ * ‖f‖ := by
  rw [norm_eq_integral_norm_stft, norm_eq_integral_norm_stft]
  exact (window_bounds f.integrable_stft g.integrable_stft).2.1

/-- The STFT with window `g` controls the algebra norm with a factor `‖g‖₂²`. -/
theorem norm_toL2_sq_mul_norm_le (g f : S₀) :
    ‖g.toL2‖ ^ 2 * ‖f‖ ≤ ‖g‖ * (∫ z, ‖stft g.toL2 f.toL2 z‖) := by
  rw [norm_eq_integral_norm_stft, norm_eq_integral_norm_stft]
  exact (window_bounds f.integrable_stft g.integrable_stft).2.2

end FeichtingerAlgebra

/-- Two nonzero signals have an integrable cross-coefficient exactly when both lie
in Feichtinger's algebra. -/
theorem integrable_stft_iff_mem_feichtingerSubmodule (hf : f ≠ 0) (hg : g ≠ 0) :
    Integrable (stft g f) ↔ f ∈ feichtingerSubmodule E ∧ g ∈ feichtingerSubmodule E := by
  rw [mem_feichtingerSubmodule_iff, mem_feichtingerSubmodule_iff]
  exact integrable_stft_iff hf hg (ne_zero_of_norm_ne_zero (by simp))
    integrable_stft_unitGaussian

/-- Integrability of the self-coefficient tests membership, including the zero signal. -/
theorem integrable_stft_self_iff (f : H) :
    Integrable (stft f f) ↔ f ∈ feichtingerSubmodule E := by
  by_cases hf : f = 0
  · simp [hf]
  rw [integrable_stft_iff_mem_feichtingerSubmodule hf hf, and_self]

/-- Every nonzero Feichtinger window detects membership of arbitrary signals. -/
theorem FeichtingerAlgebra.integrable_stft_iff_mem (g : S₀) (hg : g ≠ 0) (f : H) :
    Integrable (stft g.toL2 f) ↔ f ∈ feichtingerSubmodule E := by
  have hg' : g.toL2 ≠ 0 := mt toL2_eq_zero.mp hg
  rw [mem_feichtingerSubmodule_iff]
  exact ⟨fun h ↦ integrable_stft_of_integrable_stft_self hg' h integrable_stft_unitGaussian,
    fun h ↦ (window_bounds h g.integrable_stft).1⟩

end TauCeti.TimeFrequencyAnalysis
