/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Schwartz
public import TauCeti.Analysis.Fourier.STFT.Symplectic

/-!
# Symplectic Fourier duality of Wigner and ambiguity distributions

Partial Fourier inversion gives the identity pointwise for Schwartz functions.
Separate continuity in the two L² signals then yields the identity of phase-space
L² classes. We use the same order of signal and window on both sides.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

open SchwartzMap

/-- The symplectic Fourier transform of a cross-Wigner distribution is the
cross-ambiguity function, pointwise on Schwartz space. -/
theorem symplecticFourierSchwartz_wignerSchwartz (f g : 𝓢(E, ℂ)) :
    symplecticFourierSchwartz (wignerSchwartz f g) = ambiguitySchwartz f g := by
  ext1 z
  obtain ⟨⟨x, ω⟩⟩ := z
  rw [symplecticFourierSchwartz_apply, phaseRotation_apply]
  exact fourier_wignerSchwartz f g x ω

/-- The inverse identity, also pointwise on Schwartz space. -/
theorem symplecticFourierSchwartz_ambiguitySchwartz (f g : 𝓢(E, ℂ)) :
    symplecticFourierSchwartz (ambiguitySchwartz f g) = wignerSchwartz f g := by
  rw [← symplecticFourierSchwartz_wignerSchwartz,
    symplecticFourierSchwartz_symplecticFourierSchwartz]

/-- The Schwartz ambiguity function represents its L² class in product coordinates. -/
theorem toLp_ambiguitySchwartz (f g : 𝓢(E, ℂ)) :
    phaseEuclidean.symm ((ambiguitySchwartz f g).toLp 2 volume) =
      ambiguityL2 (f.toLp 2 volume) (g.toLp 2 volume) := by
  apply Lp.ext
  refine (coeFn_phaseEuclidean_symm_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (coeFn_ambiguityL2 _ _).symm
  exact Filter.Eventually.of_forall fun z ↦ ambiguitySchwartz_apply f g z.1 z.2

/-- The Schwartz Wigner distribution represents its L² class in product coordinates. -/
theorem toLp_wignerSchwartz (f g : 𝓢(E, ℂ)) :
    phaseEuclidean.symm ((wignerSchwartz f g).toLp 2 volume) =
      wignerL2 (f.toLp 2 volume) (g.toLp 2 volume) := by
  apply Lp.ext
  refine (coeFn_phaseEuclidean_symm_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (coeFn_wignerL2 _ _).symm
  exact Filter.Eventually.of_forall fun z ↦ wignerSchwartz_apply f g z.1 z.2

/-- Symplectic Fourier duality for arbitrary L² signals and windows. -/
theorem symplecticFourier_wignerL2 (f g : H) :
    symplecticFourier (wignerL2 f g) = ambiguityL2 f g := by
  have hd : DenseRange (toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    denseRange_toLpCLM (by simp)
  refine hd.induction_on f (isClosed_eq
    (symplecticFourier.continuous.comp (continuous_wignerL2_left g))
    (continuous_ambiguityL2_left g)) fun φ ↦ ?_
  refine hd.induction_on g (isClosed_eq
    (symplecticFourier.continuous.comp (continuous_wignerL2_right _))
    (continuous_ambiguityL2_right _)) fun ψ ↦ ?_
  simp only [toLpCLM_apply, ← toLp_wignerSchwartz, symplecticFourier_toLp,
    symplecticFourierSchwartz_wignerSchwartz, toLp_ambiguitySchwartz]

/-- Inverse symplectic Fourier duality on L². -/
theorem symplecticFourier_ambiguityL2 (f g : H) :
    symplecticFourier (ambiguityL2 f g) = wignerL2 f g := by
  rw [← symplecticFourier_wignerL2, symplecticFourier_symplecticFourier]

end TauCeti.TimeFrequencyAnalysis
