/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Spectrogram
public import TauCeti.Analysis.Complex.Circle.Orbit
public import TauCeti.Analysis.Fourier.STFT.Gaussian
import TauCeti.Analysis.Fourier.STFT.Weyl.Basic
import TauCeti.Analysis.Fourier.STFT.Duality
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Phase retrieval from STFT magnitudes

Two STFT magnitudes agree if and only if the auto-ambiguities of the signals
agree where the window's auto-ambiguity is nonzero. If this set is dense,
continuity and the rank-one Weyl correspondence determine the signal up to
a constant phase. This applies to the unit Gaussian.

Equality up to phase is the equivalence relation `MulAction.orbitRel Circle`.
By `Circle.orbitRel_iff`, two vectors are equivalent precisely when one is a
scalar multiple of the other by a scalar of norm one.

Compare Bartusel, *Injectivity conditions for STFT phase retrieval on ℤ, ℤ_d
and ℝᵈ*, Lemma 2.2.2 and Theorem 2.2.4, pp. 6–9. We use centered coefficients,
which have the same zero sets as their uncentered counterparts.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Equal auto-ambiguities characterize equality up to a phase.
No nonvanishing hypothesis on either signal is needed. -/
theorem ambiguity_self_eq_iff (f h : H) :
    ambiguity f f = ambiguity h h ↔ MulAction.orbitRel Circle H h f := by
  rw [Circle.orbitRel_iff]
  constructor
  · intro he
    have ha : ambiguityL2 h h = ambiguityL2 f f := by
      apply Lp.ext
      exact (coeFn_ambiguityL2 h h).trans (he ▸ (coeFn_ambiguityL2 f f).symm)
    apply InnerProductSpace.rankOne_self_eq_rankOne_self_iff.mp
    rw [← weyl_wignerL2, ← weyl_wignerL2, ← symplecticFourier_ambiguityL2,
      ← symplecticFourier_ambiguityL2, ha]
  · rintro ⟨c, hc, rfl⟩
    funext z
    rw [ambiguity_apply, ambiguity_apply, map_smul, inner_smul_smul_of_norm_eq_one hc]

/-- Knowing the magnitude almost everywhere is equivalent to knowing it at every point. -/
theorem norm_stft_eq_ae_iff_forall (g f h : H) :
    (∀ᵐ z ∂volume, ‖stft g f z‖ = ‖stft g h z‖) ↔ ∀ z, ‖stft g f z‖ = ‖stft g h z‖ :=
  ((continuous_stft g f).norm.ae_eq_iff_eq volume (continuous_stft g h).norm).trans
    funext_iff

/-- Two signals have the same STFT magnitude exactly when their auto-ambiguities
agree wherever the window's auto-ambiguity is nonzero. -/
theorem norm_stft_eq_ae_iff (g f h : H) :
    (∀ᵐ z ∂volume, ‖stft g f z‖ = ‖stft g h z‖) ↔
      Set.EqOn (ambiguity f f) (ambiguity h h) {z | ambiguity g g z ≠ 0} := by
  constructor
  · intro he z hz
    apply mul_right_cancel₀ (map_ne_zero (f := conj) |>.mpr hz)
    rw [← symplecticFourierIntegral_norm_stft_sq, ← symplecticFourierIntegral_norm_stft_sq]
    simp_rw [(norm_stft_eq_ae_iff_forall g f h).mp he]
  · intro he
    have hs : (memLp_stft_mul_conj_stft f f g g).toLp _ =
        (memLp_stft_mul_conj_stft h h g g).toLp _ := by
      apply symplecticFourier.injective
      apply Lp.ext
      refine (coeFn_symplecticFourier_mul_stft_conj_stft f f g g).trans ?_
      refine Filter.EventuallyEq.trans ?_
        (coeFn_symplecticFourier_mul_stft_conj_stft h h g g).symm
      exact .of_forall fun z ↦ by
        by_cases hz : ambiguity g g z = 0
        · simp [hz]
        · simp only [he hz]
    filter_upwards [(MemLp.toLp_eq_toLp_iff _ _).mp hs] with z hz
    simpa only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_inj,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hz

/-- A dense nonvanishing set for the window suffices for phase retrieval. -/
theorem phaseRetrieval_of_dense (g f h : H) (hg : Dense {z | ambiguity g g z ≠ 0})
    (he : ∀ᵐ z ∂volume, ‖stft g f z‖ = ‖stft g h z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ h = c • f := by
  apply Circle.orbitRel_iff.mp
  apply (ambiguity_self_eq_iff f h).mp
  exact Continuous.ext_on hg (continuous_ambiguity f f) (continuous_ambiguity h h)
    ((norm_stft_eq_ae_iff g f h).mp he)

local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

/-- The unit Gaussian has nowhere vanishing auto-ambiguity. -/
theorem ambiguity_unitGaussian_ne_zero (z : E × E) : ambiguity γ γ z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_ambiguity, norm_stft_unitGaussian]
  exact (Real.exp_pos _).ne'

/-- The magnitude of the Gaussian STFT determines the signal up to a phase. -/
theorem phaseRetrieval_unitGaussian (f h : H)
    (he : ∀ᵐ z ∂volume, ‖stft γ f z‖ = ‖stft γ h z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ h = c • f :=
  phaseRetrieval_of_dense γ f h
    (dense_univ.mono fun z _ ↦ ambiguity_unitGaussian_ne_zero z) he

end TauCeti.TimeFrequencyAnalysis
