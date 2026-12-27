/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Ambiguity
public import TauCeti.Analysis.Fourier.STFT.Feichtinger
public import Mathlib.Analysis.Convolution
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Change of window for the short-time Fourier transform

Testing the mixed-window reconstruction `A_u* A_g f = ⟪g, u⟫ f` against a shifted window
`π(z) h` gives the change-of-window identity

  `⟪g, u⟫ V_h f(z) = ∫ conj (V_u (π(z) h)(w)) V_g f(w) dw`.

By covariance and the reflection `|V_g f(z)| = |V_f g(-z)|`, the modulus of the integrand is
`|V_g f(w)| |V_h u(z - w)|`, so

  `|⟪g, u⟫| |V_h f(z)| ≤ (|V_g f| ∗ |V_h u|)(z)`,

where the convolution converges at every point by the `L²` Cauchy–Schwarz inequality. Integrating
gives `|⟪g, u⟫| ‖V_h f‖₁ ≤ ‖V_g f‖₁ ‖V_h u‖₁`.

For Feichtinger's algebra `S₀(E)` this has the following consequences.

* For `g, f ∈ S₀(E)` the coefficient `V_g f` is integrable and `‖V_g f‖₁ ≤ ‖g‖₀ ‖f‖₀`.
* For `g, f ∈ S₀(E)` also `‖g‖₂² ‖f‖₀ ≤ ‖g‖₀ ‖V_g f‖₁`. Together with the previous bound, every
  nonzero window `g ∈ S₀(E)` defines an equivalent norm `f ↦ ‖V_g f‖₁` on `S₀(E)`.
* For nonzero `f, g ∈ L²(E)`, the coefficient `V_g f` is integrable if and only if both `f` and
  `g` lie in `S₀(E)`. In particular `f ∈ S₀(E)` if and only if `V_f f` is integrable, and the
  Gaussian may be replaced by any nonzero reference window with integrable self-coefficient.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.norm_inner_mul_norm_stft_le`: the pointwise convolution bound.
* `TauCeti.TimeFrequencyAnalysis.norm_inner_mul_integral_norm_stft_le`: its integrated form.
* `TauCeti.TimeFrequencyAnalysis.integrable_stft_iff`: `V_g f` is integrable if and only if
  `V_φ f` and `V_φ g` are, for nonzero `f`, `g` and a nonzero reference window `φ` with integrable
  `V_φ φ`.
* `TauCeti.TimeFrequencyAnalysis.integrable_stft_iff_mem_feichtingerSubmodule`: the case of the
  unit Gaussian window.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.integral_norm_stft_toL2_le` and
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.sq_norm_toL2_mul_norm_le`: the two window
  bounds.

## References

* Markus Faulhuber, *Time-Frequency Analysis*, lecture notes, (8.4), p. 111, Lemma 8.19 and
  Definition 8.20, p. 114.
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018),
  Propositions 4.5 and 4.10.
-/

public section

noncomputable section

open MeasureTheory TauCeti ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate Convolution

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-! ### Symmetries of the modulus -/

/-- Exchanging the window and the signal reflects the modulus of the coefficient:
`|V_g f(-z)| = |V_f g(z)|`. -/
theorem norm_stft_neg (g f : H) (z : E × E) : ‖stft g f (-z)‖ = ‖stft f g z‖ := by
  rw [← norm_ambiguity, ← conj_ambiguity, Complex.norm_conj, norm_ambiguity]

/-- A time-frequency shift of the signal translates the modulus of the coefficient. -/
@[simp] theorem norm_stft_shift (g f : H) (z w : E × E) :
    ‖stft g (shift z f) w‖ = ‖stft g f (w - z)‖ := by
  simp [stft_shift]

/-- The coefficient `V_g f` is integrable if and only if `V_f g` is. -/
theorem integrable_stft_comm {g f : H} : Integrable (stft g f) ↔ Integrable (stft f g) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  -- One direction suffices, by symmetry.
  have key (g f : H) (h : Integrable (stft g f)) : Integrable (stft f g) :=
    h.norm.comp_neg.mono' (continuous_stft f g).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_stft_neg g f z).ge)
  exact ⟨key g f, key f g⟩

/-- The coefficients `V_g f` and `V_f g` have the same `L¹` norm. -/
theorem integral_norm_stft_comm (g f : H) : ∫ z, ‖stft g f z‖ = ∫ z, ‖stft f g z‖ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  rw [← integral_neg_eq_self (fun z ↦ ‖stft g f z‖) volume]
  simp only [norm_stft_neg]

/-- The coefficient vanishes identically only when the window or the signal is zero. -/
theorem stft_eq_zero_iff {g f : H} : stft g f = 0 ↔ g = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq := integral_norm_stft_sq g f
    simp only [h, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero] at hsq
    simpa [eq_comm (a := (0 : ℝ)), mul_eq_zero] using hsq
  · rintro (rfl | rfl) <;> ext z <;> simp

/-! ### Change of window -/

/-- **Change of window.** Testing mixed-window reconstruction against a shifted window `π(z) h`
expresses `⟪g, u⟫ V_h f(z)` through the coefficient `V_g f`. -/
theorem inner_mul_stft_eq_integral (g u h f : H) (z : E × E) :
    ⟪g, u⟫_ℂ * stft h f z = ∫ w, conj (stft u (shift z h) w) * stft g f w := by
  rw [mul_comm, stft_apply, ← integral_inner_stft u (shift z h) g f]
  exact integral_congr_ae (.of_forall fun w ↦ by simp [RCLike.inner_apply, mul_comm])

/-- The convolution of the moduli of two coefficients converges at every point, by the `L²`
Cauchy–Schwarz inequality. -/
theorem convolutionExists_norm_stft (g f h u : H) :
    ConvolutionExists (fun w ↦ ‖stft g f w‖) (fun w ↦ ‖stft h u w‖) (mul ℝ ℝ) volume := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact ConvolutionExists.of_memLp_memLp (p := 2) (q := 2) _ (memLp_stft g f).norm
    (memLp_stft h u).norm

/-- **The pointwise change-of-window inequality**
`|⟪g, u⟫| |V_h f(z)| ≤ (|V_g f| ∗ |V_h u|)(z)`. The convolution on the right converges at every
point (`TauCeti.TimeFrequencyAnalysis.convolutionExists_norm_stft`). -/
theorem norm_inner_mul_norm_stft_le (g u h f : H) (z : E × E) :
    ‖⟪g, u⟫_ℂ‖ * ‖stft h f z‖ ≤
      ((fun w ↦ ‖stft g f w‖) ⋆[mul ℝ ℝ, volume] fun w ↦ ‖stft h u w‖) z := by
  rw [← norm_mul, inner_mul_stft_eq_integral, convolution_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun w ↦ ?_))
  simp only [norm_mul, Complex.norm_conj, norm_stft_shift, mul_apply']
  rw [← norm_stft_neg u h (z - w), neg_sub, mul_comm]

/-- **The integrated change-of-window inequality**
`|⟪g, u⟫| ‖V_h f‖₁ ≤ ‖V_g f‖₁ ‖V_h u‖₁`. -/
theorem norm_inner_mul_integral_norm_stft_le {g u h f : H} (hgf : Integrable (stft g f))
    (hhu : Integrable (stft h u)) :
    ‖⟪g, u⟫_ℂ‖ * ∫ z, ‖stft h f z‖ ≤ (∫ z, ‖stft g f z‖) * ∫ z, ‖stft h u z‖ := by
  have hconv := integral_convolution (L := mul ℝ ℝ) (μ := volume) hgf.norm hhu.norm
  rw [mul_apply'] at hconv
  rw [← integral_const_mul, ← hconv]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    (hgf.norm.integrable_convolution _ hhu.norm) (.of_forall (norm_inner_mul_norm_stft_le g u h f))

/-- If `⟪g, u⟫ ≠ 0` and the coefficients `V_g f` and `V_h u` are integrable, so is `V_h f`. -/
theorem integrable_stft_of_inner_ne_zero {g u h f : H} (hgu : ⟪g, u⟫_ℂ ≠ 0)
    (hgf : Integrable (stft g f)) (hhu : Integrable (stft h u)) : Integrable (stft h f) := by
  refine Integrable.mono' ((hgf.norm.integrable_convolution (mul ℝ ℝ) hhu.norm).const_mul
    ‖⟪g, u⟫_ℂ‖⁻¹) (continuous_stft h f).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [le_inv_mul_iff₀ (norm_pos_iff.2 hgu)]
  exact norm_inner_mul_norm_stft_le g u h f z

/-- Let `φ` be a window with integrable self-coefficient `V_φ φ`. If a nonzero window `g` gives
an integrable coefficient `V_g f`, then so does `φ`.

Some shift `π(w) φ` pairs nontrivially with `g`, and the coefficient of this shift against `φ` is
a translate of `V_φ φ` in modulus. -/
theorem integrable_stft_of_integrable_stft_self {φ g f : H} (hφ : Integrable (stft φ φ))
    (hg : g ≠ 0) (hgf : Integrable (stft g f)) : Integrable (stft φ f) := by
  rcases eq_or_ne φ 0 with rfl | hφ0
  · rw [show stft 0 f = 0 from funext (stft_zero_left f)]
    exact integrable_zero _ _ _
  obtain ⟨w, hw⟩ : ∃ w, stft φ g w ≠ 0 := by
    by_contra! h
    exact (not_or.2 ⟨hφ0, hg⟩) (stft_eq_zero_iff.1 (funext h))
  refine integrable_stft_of_inner_ne_zero (u := shift w φ) ?_ hgf ?_
  · rwa [← inner_conj_symm, ← stft_apply, map_ne_zero]
  · exact (hφ.norm.comp_sub_right w).mono' (continuous_stft φ _).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_stft_shift φ φ w z).le)

/-- **Intrinsic characterization of integrable coefficients.** Let `φ` be a nonzero window with
integrable self-coefficient. For nonzero `f` and `g`, the coefficient `V_g f` is integrable if and
only if both `V_φ f` and `V_φ g` are. -/
theorem integrable_stft_iff {φ g f : H} (hφ : Integrable (stft φ φ)) (hφ0 : φ ≠ 0) (hg : g ≠ 0)
    (hf : f ≠ 0) : Integrable (stft g f) ↔ Integrable (stft φ f) ∧ Integrable (stft φ g) := by
  refine ⟨fun h ↦ ⟨integrable_stft_of_integrable_stft_self hφ hg h,
    integrable_stft_of_integrable_stft_self hφ hf (integrable_stft_comm.1 h)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine integrable_stft_of_inner_ne_zero (u := φ) ?_ h₁ (integrable_stft_comm.1 h₂)
  rwa [inner_self_ne_zero]

/-! ### Feichtinger's algebra -/

local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

private theorem inner_unitGaussian_self : ⟪γ, γ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_toLp_unitGaussian]
  simp

/-- If `g` and `f` lie in Feichtinger's algebra, the coefficient `V_g f` is integrable. -/
theorem integrable_stft_of_mem_feichtingerSubmodule {g f : H} (hg : g ∈ feichtingerSubmodule E)
    (hf : f ∈ feichtingerSubmodule E) : Integrable (stft g f) :=
  integrable_stft_of_inner_ne_zero (g := γ) (u := γ)
    (by rw [inner_unitGaussian_self]; exact one_ne_zero)
    ((mem_feichtingerSubmodule_iff f).1 hf)
    (integrable_stft_comm.1 ((mem_feichtingerSubmodule_iff g).1 hg))

/-- **Membership in Feichtinger's algebra through a nonzero window of the algebra.** For a nonzero
window `g ∈ S₀(E)`, a signal `f` lies in `S₀(E)` if and only if `V_g f` is integrable. -/
theorem integrable_stft_iff_of_mem_feichtingerSubmodule {g : H}
    (hg : g ∈ feichtingerSubmodule E) (hg0 : g ≠ 0) (f : H) :
    Integrable (stft g f) ↔ f ∈ feichtingerSubmodule E :=
  ⟨fun h ↦ (mem_feichtingerSubmodule_iff f).2
      (integrable_stft_of_integrable_stft_self integrable_stft_unitGaussian hg0 h),
    integrable_stft_of_mem_feichtingerSubmodule hg⟩

/-- For nonzero `f` and `g`, the coefficient `V_g f` is integrable if and only if both `f` and `g`
lie in Feichtinger's algebra. -/
theorem integrable_stft_iff_mem_feichtingerSubmodule {g f : H} (hg : g ≠ 0) (hf : f ≠ 0) :
    Integrable (stft g f) ↔ f ∈ feichtingerSubmodule E ∧ g ∈ feichtingerSubmodule E := by
  have hγ : γ ≠ 0 := by
    intro h
    have h1 := norm_toLp_unitGaussian (E := E)
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  simpa only [mem_feichtingerSubmodule_iff] using
    integrable_stft_iff integrable_stft_unitGaussian hγ hg hf

/-- A signal lies in Feichtinger's algebra if and only if its coefficient against itself is
integrable. -/
theorem mem_feichtingerSubmodule_iff_integrable_stft_self (f : H) :
    f ∈ feichtingerSubmodule E ↔ Integrable (stft f f) := by
  refine ⟨fun hf ↦ integrable_stft_of_mem_feichtingerSubmodule hf hf, fun h ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  · exact (mem_feichtingerSubmodule_iff f).2
      (integrable_stft_of_integrable_stft_self integrable_stft_unitGaussian hf0 h)

namespace FeichtingerAlgebra

/-- For `g, f ∈ S₀(E)` the coefficient `V_g f` is integrable. -/
theorem integrable_stft_toL2 (g f : FeichtingerAlgebra E) : Integrable (stft g.toL2 f.toL2) :=
  integrable_stft_of_mem_feichtingerSubmodule g.toL2_mem f.toL2_mem

/-- **First window bound.** For `g, f ∈ S₀(E)`, `‖V_g f‖₁ ≤ ‖g‖₀ ‖f‖₀`. -/
theorem integral_norm_stft_toL2_le (g f : FeichtingerAlgebra E) :
    ∫ z, ‖stft g.toL2 f.toL2 z‖ ≤ ‖g‖ * ‖f‖ := by
  have h := norm_inner_mul_integral_norm_stft_le (u := γ) f.integrable_stft
    (integrable_stft_comm.1 g.integrable_stft)
  rwa [inner_unitGaussian_self, norm_one, one_mul, integral_norm_stft_comm g.toL2 γ,
    ← norm_eq_integral_norm_stft, ← norm_eq_integral_norm_stft, mul_comm] at h

/-- **Second window bound.** For `g, f ∈ S₀(E)`, `‖g‖₂² ‖f‖₀ ≤ ‖g‖₀ ‖V_g f‖₁`. For nonzero `g`
this and `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.integral_norm_stft_toL2_le` show that
`f ↦ ‖V_g f‖₁` is a norm on `S₀(E)` equivalent to `‖·‖₀`. -/
theorem sq_norm_toL2_mul_norm_le (g f : FeichtingerAlgebra E) :
    ‖g.toL2‖ ^ 2 * ‖f‖ ≤ ‖g‖ * ∫ z, ‖stft g.toL2 f.toL2 z‖ := by
  have h := norm_inner_mul_integral_norm_stft_le (u := g.toL2) (integrable_stft_toL2 g f)
    g.integrable_stft
  rwa [inner_self_eq_norm_sq_to_K, ← norm_eq_integral_norm_stft, ← norm_eq_integral_norm_stft,
    mul_comm (∫ z, _), norm_pow, RCLike.norm_ofReal, abs_norm] at h

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
