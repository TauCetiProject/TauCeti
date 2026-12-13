/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts

/-!
# The parts of the spectrum of the zero operator on `ℂ`

For the zero operator `A = 0` on `ℂ`, defined everywhere, the shift `z • I - A` is multiplication
by `z`. It is not injective exactly at `z = 0`, and it is bijective at every `z ≠ 0`. So the point
spectrum is `{0}` (`pointSpectrum_zero`) and the continuous and residual spectra are empty
(`continuousSpectrum_zero`, `residualSpectrum_zero`).
-/

public section

open Set

namespace TauCeti.Examples.SpectrumParts

/-- The zero operator on `ℂ`, defined on all of `ℂ`. -/
abbrev zeroOp : ℂ →ₗ.[ℂ] ℂ := ⟨⊤, 0⟩

/-- The shift `z • I - 0` of the zero operator is multiplication by `z`. -/
theorem shift_zeroOp (z : ℂ) (x : zeroOp.domain) : z • (x : ℂ) - zeroOp x = z * x := by
  simp [zeroOp]

/-- At `z ≠ 0` the shift of the zero operator is surjective. -/
theorem surjective_shift_zeroOp {z : ℂ} (hz : z ≠ 0) :
    Function.Surjective fun x : zeroOp.domain ↦ z • (x : ℂ) - zeroOp x := fun y ↦
  ⟨⟨z⁻¹ * y, by simp⟩, (shift_zeroOp z _).trans (mul_inv_cancel_left₀ hz y)⟩

/-- **Check.** The point spectrum of the zero operator on `ℂ` is `{0}`. -/
theorem pointSpectrum_zero : zeroOp.pointSpectrum = {0} := by
  ext z
  rw [mem_singleton_iff, LinearPMap.mem_pointSpectrum_iff_exists]
  constructor
  · rintro ⟨x, hx, hAx⟩
    have h := shift_zeroOp z x
    rw [hAx, sub_self] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hx
  · rintro rfl
    refine ⟨⟨1, by simp⟩, one_ne_zero, ?_⟩
    simp [zeroOp]

/-- **Check.** The continuous spectrum of the zero operator on `ℂ` is empty. -/
theorem continuousSpectrum_zero : zeroOp.continuousSpectrum = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rw [LinearPMap.mem_continuousSpectrum_iff] at hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact LinearPMap.mem_pointSpectrum_iff.1 (by rw [pointSpectrum_zero]; rfl) hz.1
  · exact hz.2.2 (surjective_shift_zeroOp h0)

/-- **Check.** The residual spectrum of the zero operator on `ℂ` is empty. -/
theorem residualSpectrum_zero : zeroOp.residualSpectrum = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rw [LinearPMap.mem_residualSpectrum_iff] at hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact LinearPMap.mem_pointSpectrum_iff.1 (by rw [pointSpectrum_zero]; rfl) hz.1
  · exact hz.2 (surjective_shift_zeroOp h0).denseRange

end TauCeti.Examples.SpectrumParts
