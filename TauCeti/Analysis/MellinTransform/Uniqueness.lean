/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Analytic
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Uniqueness of the Mellin transform

An absolutely convergent Mellin transform on a single vertical line determines its input almost
everywhere on the positive ray, whether or not the transform is integrable along the line.
On a strip of absolute convergence `a < Re s < b` much less is needed: the transform is
holomorphic there, so by the identity theorem it is determined by its values on any set with an
accumulation point in the strip (`TauCeti.mellin_eqOn_of_accPt`), and hence so is its input
(`TauCeti.ae_eq_of_mellin_eqOn_of_accPt`). Without the accumulation point this fails: `e^{-x}`
and `2 e^{-2x}` have transforms `Γ(s)` and `2^{1-s} Γ(s)`, which agree exactly at the isolated
points `1 + 2πik / log 2`, `k ∈ ℤ`.
In particular, if the Mellin transform of a continuous function on the ray converges absolutely
at one real exponent, a single nonzero value of the function on the ray implies that the
transform is nonzero (`ContinuousOn.mellin_ne_zero`).
For continuous upper-tail kernels, this identifies both functions on the closed ray, including the
cutoff. In a smoothed explicit formula one can thus identify a continuous prime sum with a
continuous sum of zero contributions by comparing their Mellin transforms.

The reduction uses Mathlib's `mellin_eq_fourier` and the multiplicative Haar measure `dt / t`,
which has the same null sets as Lebesgue measure on the positive ray.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory,
  and Applications*, Birkhäuser, 2025, Theorem 6.77, p. 176, Remark 6.78 and Theorem 6.79, p. 177.
-/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Two functions with absolutely convergent Mellin transforms on a common vertical line agree
almost everywhere on `(0, ∞)` if their transforms agree on that line. -/
theorem MellinConvergent.ae_eq_of_mellin_eq_on_verticalLine {f g : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) (hg : MellinConvergent g c)
    (h : EqOn (mellin f) (mellin g) {s : ℂ | s.re = c}) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  let damp (k : ℝ → E) (u : ℝ) := Real.exp (-c * u) • k (Real.exp (-u))
  have hi {k : ℝ → E} (hk : MellinConvergent k c) : Integrable (damp k) :=
    (TauCeti.mellinConvergent_ofReal_iff_integrable_exp_smul k c).mp hk
  have hF : 𝓕 (damp f) = 𝓕 (damp g) := by
    ext t
    have hs := h (x := (c : ℂ) + (↑(2 * Real.pi * t) : ℂ) * I) (by simp)
    have hp : 2 * Real.pi ≠ 0 := by positivity
    simpa only [mellin_eq_fourier, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add, mul_div_cancel_left₀ _ hp, damp] using hs
  have hneg : (fun u : ℝ ↦ f (Real.exp (-u))) =ᵐ[volume] fun u ↦ g (Real.exp (-u)) := by
    filter_upwards [(hi hf).ae_eq_of_fourier_eq (hi hg) hF] with u hu
    exact smul_right_injective E (Real.exp_ne_zero _) hu
  have he : MeasurableEmbedding Real.exp :=
    Real.continuous_exp.measurableEmbedding Real.exp_injective
  have hae : ∀ᵐ u : ℝ ∂volume, f (Real.exp u) = g (Real.exp u) := by
    have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hneg
    simpa only [neg_neg] using hn
  rw [← TauCeti.ae_multHaar_eq_ae_volume_Ioi, ← TauCeti.map_volume_exp]
  exact he.ae_map_iff.mpr hae

/-- A continuous function on the positive ray with values in a complex Banach space, whose Mellin
transform converges absolutely at one real exponent, has a nonzero Mellin transform if it is
nonzero somewhere on the ray. -/
theorem ContinuousOn.mellin_ne_zero {g : ℝ → E} {c : ℝ} (hg : ContinuousOn g (Ioi 0))
    (hi : MellinConvergent g c) (hne : ∃ x ∈ Ioi (0 : ℝ), g x ≠ 0) :
    mellin g ≠ 0 := by
  intro h
  obtain ⟨x, hx, hxg⟩ := hne
  refine hxg (Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ ↦ (0 : E)) ?_ isOpen_Ioi
    hg continuousOn_const hx)
  refine hi.ae_eq_of_mellin_eq_on_verticalLine (by simp [MellinConvergent]) ?_
  exact fun s _ ↦ by simp [h]

namespace TauCeti

/-- A continuous kernel on `[a, ∞)` is determined there by its upper-tail Mellin integral
`∫ x in Ioi a, x ^ (-s - 1) • f x` on any vertical line of absolute convergence. -/
theorem eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine {f g : ℝ → E} {a c : ℝ}
    (ha : 0 ≤ a) (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hfi : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(c : ℂ) - 1) • f x) (Ioi a))
    (hgi : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(c : ℂ) - 1) • g x) (Ioi a))
    (h : ∀ s : ℂ, s.re = c →
      (∫ x in Ioi a, (x : ℂ) ^ (-s - 1) • f x) = ∫ x in Ioi a, (x : ℂ) ^ (-s - 1) • g x) :
    EqOn f g (Ici a) := by
  have hfi' : MellinConvergent ((Ioi a).indicator f) ((-c : ℝ) : ℂ) :=
    (mellinConvergent_indicator_Ioi_iff ha).mpr (by simpa only [ofReal_neg] using hfi)
  have hgi' : MellinConvergent ((Ioi a).indicator g) ((-c : ℝ) : ℂ) :=
    (mellinConvergent_indicator_Ioi_iff ha).mpr (by simpa only [ofReal_neg] using hgi)
  have hae := hfi'.ae_eq_of_mellin_eq_on_verticalLine hgi' (fun s hs ↦ by
    rw [mellin_indicator_Ioi _ ha, mellin_indicator_Ioi _ ha]
    simpa only [neg_neg] using h (-s) (by simpa using congrArg Neg.neg hs))
  have htail : f =ᵐ[volume.restrict (Ioi a)] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ha) hae,
      ae_restrict_mem measurableSet_Ioi] with x hx hxa
    simpa only [indicator_of_mem hxa] using hx
  rw [restrict_Ioi_eq_restrict_Ici] at htail
  exact Measure.eqOn_of_ae_eq htail hf hg (by simp)

omit [CompleteSpace E] in
/-- **Identity theorem for Mellin transforms.** If `f, g ∈ X_(a,b)` and `𝓜f = 𝓜g` on a set `S`
with an accumulation point `s₀` in the strip `a < Re s < b`, then `𝓜f = 𝓜g` on the whole strip.
The set `S` need not lie in the strip. -/
theorem mellin_eqOn_of_accPt {f g : ℝ → E} {a b : ℝ} {S : Set ℂ} {s₀ : ℂ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hg : ∀ σ ∈ Ioo a b, MellinConvergent g σ)
    (hs₀ : s₀.re ∈ Ioo a b) (hacc : AccPt s₀ (𝓟 S)) (h : EqOn (mellin f) (mellin g) S) :
    EqOn (mellin f) (mellin g) {s | s.re ∈ Ioo a b} := by
  by_cases hE : CompleteSpace E
  · have hU : IsOpen {s : ℂ | s.re ∈ Ioo a b} := isOpen_Ioo.preimage continuous_re
    have hconn : IsPreconnected {s : ℂ | s.re ∈ Ioo a b} :=
      ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_mellin hf).analyticOnNhd hU)
      ((differentiableOn_mellin hg).analyticOnNhd hU) hconn hs₀ ?_
    exact (accPt_iff_frequently_nhdsNE.mp hacc).mono fun s hs ↦ h hs
  · intro s _
    simp only [mellin, integral_of_not_completeSpace hE]

/-- **Uniqueness from a set with an accumulation point.** If `f, g ∈ X_(a,b)` and `𝓜f = 𝓜g` on
a set `S` with an accumulation point `s₀` in the strip `a < Re s < b`, then `f = g` almost
everywhere on `(0, ∞)`. -/
theorem ae_eq_of_mellin_eqOn_of_accPt {f g : ℝ → E} {a b : ℝ} {S : Set ℂ} {s₀ : ℂ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hg : ∀ σ ∈ Ioo a b, MellinConvergent g σ)
    (hs₀ : s₀.re ∈ Ioo a b) (hacc : AccPt s₀ (𝓟 S)) (h : EqOn (mellin f) (mellin g) S) :
    f =ᵐ[volume.restrict (Ioi 0)] g :=
  (hf _ hs₀).ae_eq_of_mellin_eq_on_verticalLine (hg _ hs₀) fun s hs ↦
    mellin_eqOn_of_accPt hf hg hs₀ hacc h (by rwa [mem_ofPred_eq, hs])

end TauCeti
