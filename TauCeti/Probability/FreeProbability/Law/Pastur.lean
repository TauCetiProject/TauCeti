/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.Pastur
public import TauCeti.Probability.FreeProbability.Law.RTransform
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.Support.Bounded

/-!
# Free convolution with a semicircle law and the Pastur equation

Let `ν` be a compactly supported probability measure on `ℝ`, let `σ = semicircleReal c t` be the
semicircle law of centre `c` and variance `t`, and write `m_ρ` for the resolvent transform
`MeasureTheory.resolventTransform ρ`. The free convolution `ν ⊞ σ` is **subordinate** to `ν`:
for every nonreal `z`,

`m_{ν ⊞ σ}(z) = m_ν(z - c + t m_{ν ⊞ σ}(z))`.

For `c = 0`, writing `σ₀ = semicircleReal 0 t`, this says that `m_{ν ⊞ σ₀}(z)` solves the
Pastur equation `m = m_ν(z + t m)` (`TauCeti.Probability.IsPasturSolution`). Since that equation
has exactly one solution in the upper half-plane, its solution is the resolvent transform of
`ν ⊞ σ₀`, and a finite measure whose resolvent transform solves the Pastur equation at every point
of the upper half-plane is `ν ⊞ σ₀`. This is what identifies the limit in Pastur's theorem on
deformed Wigner matrices: for deterministic Hermitian matrices `Dₙ` with limiting spectral law `ν`
and Wigner matrices `Hₙ`, once the resolvent transforms of the spectral measures of `Dₙ + √t Hₙ`
are shown to tend to the solution of the Pastur equation, their limiting spectral law is `ν ⊞ σ₀`.

The proof compares R-transforms. Near infinity the Cauchy transform `G = -m_{ν ⊞ σ}` is inverted
by `w ↦ w⁻¹ + R_{ν ⊞ σ}(w)`, and `R_{ν ⊞ σ}(w) = R_ν(w) + c + t w` near `0`, so
`G(z)⁻¹ + R_ν(G(z)) = z - c - t G(z)`. Applying the Cauchy transform of `ν`, which inverts
`w ↦ w⁻¹ + R_ν(w)` near `0`, gives the identity for `|z|` large. Both sides are analytic on the
upper half-plane, so the identity theorem extends it to the whole half-plane, and conjugation
carries it to the lower half-plane.

## Main results

* `MeasureTheory.Measure.resolventTransform_freeConv_semicircleReal`: the subordination identity
  `m_{ν ⊞ σ}(z) = m_ν(z - c + t m_{ν ⊞ σ}(z))` for `Im z ≠ 0`.
* `TauCeti.Probability.isPasturSolution_resolventTransform_freeConv_semicircleReal`: the
  resolvent transform of `ν ⊞ semicircleReal 0 t` solves the Pastur equation.
* `TauCeti.Probability.isPasturSolution_iff_eq_resolventTransform_freeConv_semicircleReal`: it
  is the only solution.
* `TauCeti.Probability.eq_freeConv_semicircleReal_of_isPasturSolution`: a finite measure whose
  resolvent transform solves the Pastur equation on the upper half-plane is
  `ν ⊞ semicircleReal 0 t`.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* P. Biane, *On the free convolution with a semi-circular distribution*, Indiana Univ. Math. J.
  46 (1997), 705–718.
* D. Voiculescu, *Addition of certain noncommuting random variables*, J. Funct. Anal. 66 (1986),
  323–346.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.3 and §5.4.
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti.Probability
open scoped ComplexConjugate NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The subordination identity near infinity: for a compactly supported probability measure `ν`
and every `ζ` of large enough modulus, `m_{ν ⊞ σ}(ζ) = m_ν(ζ - c + t m_{ν ⊞ σ}(ζ))`, where
`σ = semicircleReal c t`. -/
private theorem eventually_resolventTransform_freeConv_semicircleReal
    (hν : IsCompact ν.support) (c : ℝ) (t : ℝ≥0) :
    ∀ᶠ ζ : ℂ in Bornology.cobounded ℂ,
      resolventTransform (ν.freeConv (semicircleReal c t)) ζ =
        resolventTransform ν
          (ζ - c + t * resolventTransform (ν.freeConv (semicircleReal c t)) ζ) := by
  have hσ := isCompact_support_semicircleReal c t
  have hμ := isCompact_support_freeConv ν (semicircleReal c t)
  have := isProbabilityMeasure_freeConv hν hσ
  obtain ⟨r, hr⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  simp only [Real.norm_eq_abs] at hr
  have hG := tendsto_neg_resolventTransform_cobounded_nhdsNE hμ
  filter_upwards [hG.eventually (eventually_neg_resolventTransform_inv_add_rTransform hν),
    hG.eventually ((rTransform_freeConv_eventuallyEq hν hσ).filter_mono nhdsWithin_le_nhds),
    tendsto_norm_cobounded_atTop.eventually_gt_atTop (17 * r)] with ζ hK hR hζ
  -- `G(ζ)⁻¹ + R_{ν ⊞ σ}(G(ζ)) = ζ` and `R_{ν ⊞ σ}(G(ζ)) = R_ν(G(ζ)) + c + t G(ζ)`.
  have hspec := inv_neg_resolventTransform_add_rTransform hr hζ
  rw [hR, Pi.add_apply, rTransform_semicircleReal] at hspec
  rw [show (-resolventTransform (ν.freeConv (semicircleReal c t)) ζ)⁻¹ +
      ν.rTransform (-resolventTransform (ν.freeConv (semicircleReal c t)) ζ) =
        ζ - c + t * resolventTransform (ν.freeConv (semicircleReal c t)) ζ by
    linear_combination hspec] at hK
  exact (neg_inj.1 hK).symm

/-- The subordination identity `m_{ν ⊞ σ}(z) = m_ν(z - c + t m_{ν ⊞ σ}(z))` in the upper
half-plane, extended from a neighbourhood of infinity by the identity theorem. -/
private theorem resolventTransform_freeConv_semicircleReal_of_im_pos (hν : IsCompact ν.support)
    (c : ℝ) (t : ℝ≥0) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (ν.freeConv (semicircleReal c t)) z =
      resolventTransform ν
        (z - c + t * resolventTransform (ν.freeConv (semicircleReal c t)) z) := by
  have := isProbabilityMeasure_freeConv hν (isCompact_support_semicircleReal c t)
  set μ := ν.freeConv (semicircleReal c t)
  set U : Set ℂ := {z | 0 < z.im}
  -- The argument `ζ - c + t m_μ(ζ)` stays in the upper half-plane.
  have hmaps : Set.MapsTo (fun ζ : ℂ ↦ ζ - c + t * resolventTransform μ ζ) U U := fun ζ hζ ↦ by
    have := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero μ) hζ
    simp only [U, Set.mem_ofPred_eq] at hζ ⊢
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.im_ofReal_mul]
    positivity
  have hg : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ resolventTransform ν (ζ - c + t * resolventTransform μ ζ))
      U :=
    analyticOnNhd_resolventTransform_setOf_im_pos.comp
      ((analyticOnNhd_id.sub analyticOnNhd_const).add
        (analyticOnNhd_const.mul analyticOnNhd_resolventTransform_setOf_im_pos)) hmaps
  -- The identity holds outside a closed ball, which contains points of the upper half-plane.
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (eventually_resolventTransform_freeConv_semicircleReal hν c t)
  have hR₀ : ((|R| + 1 : ℝ) : ℂ) * Complex.I ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.mul_I_im, Complex.ofReal_re]
    positivity
  have hnhds : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (((|R| + 1 : ℝ) : ℂ) * Complex.I) := by
    refine Metric.isClosed_closedBall.isOpen_compl.mem_nhds ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_resolventTransform_setOf_im_pos hg
    (convex_halfSpace_im_gt 0).isPreconnected hR₀ (Filter.mem_of_superset hnhds hR) hz

/-- **Subordination for free convolution with a semicircle law.** For a compactly supported
probability measure `ν` on `ℝ`, the semicircle law `σ = semicircleReal c t` and every nonreal `z`,
the resolvent transforms satisfy `m_{ν ⊞ σ}(z) = m_ν(z - c + t m_{ν ⊞ σ}(z))`. -/
theorem resolventTransform_freeConv_semicircleReal (hν : IsCompact ν.support) (c : ℝ)
    (t : ℝ≥0) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (ν.freeConv (semicircleReal c t)) z =
      resolventTransform ν
        (z - c + t * resolventTransform (ν.freeConv (semicircleReal c t)) z) := by
  rcases hz.lt_or_gt with hz | hz
  · -- Below the real axis, conjugate the identity at `conj z`.
    have h := resolventTransform_freeConv_semicircleReal_of_im_pos hν c t (z := conj z)
      (by simpa using hz)
    rw [resolventTransform_conj, show conj z - c +
        t * conj (resolventTransform (ν.freeConv (semicircleReal c t)) z) =
          conj (z - c + t * resolventTransform (ν.freeConv (semicircleReal c t)) z) by simp,
      resolventTransform_conj] at h
    exact (starRingEnd ℂ).injective h
  · exact resolventTransform_freeConv_semicircleReal_of_im_pos hν c t hz

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {t : ℝ≥0} {z m : ℂ}

/-- **Pastur's equation for free convolution with a semicircle law.** For a compactly supported
probability measure `ν` and `z` in the upper half-plane, the resolvent transform of
`ν ⊞ semicircleReal 0 t` at `z` solves the Pastur equation `m = m_ν(z + t m)`. -/
theorem isPasturSolution_resolventTransform_freeConv_semicircleReal (hν : IsCompact ν.support)
    (t : ℝ≥0) (hz : 0 < z.im) :
    IsPasturSolution ν t z (resolventTransform (ν.freeConv (semicircleReal 0 t)) z) where
  im_pos := by
    have := Measure.isProbabilityMeasure_freeConv hν (isCompact_support_semicircleReal 0 t)
    exact im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  eq_resolventTransform := by
    simpa using Measure.resolventTransform_freeConv_semicircleReal hν 0 t hz.ne'

/-- For a compactly supported probability measure `ν` and `z` in the upper half-plane, the unique
solution of the Pastur equation `m = m_ν(z + t m)` is the resolvent transform of
`ν ⊞ semicircleReal 0 t` at `z`. -/
theorem isPasturSolution_iff_eq_resolventTransform_freeConv_semicircleReal
    (hν : IsCompact ν.support) (hz : 0 < z.im) :
    IsPasturSolution ν t z m ↔ m = resolventTransform (ν.freeConv (semicircleReal 0 t)) z :=
  ⟨fun h ↦ h.unique (isPasturSolution_resolventTransform_freeConv_semicircleReal hν t hz) hz,
    fun h ↦ h ▸ isPasturSolution_resolventTransform_freeConv_semicircleReal hν t hz⟩

/-- **The Pastur equation determines free convolution with a semicircle law.** If the resolvent
transform of a finite measure `μ` solves the Pastur equation for `ν` and `t` at every point of the
upper half-plane, then `μ = ν ⊞ semicircleReal 0 t`. -/
theorem eq_freeConv_semicircleReal_of_isPasturSolution {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hν : IsCompact ν.support)
    (h : ∀ z : ℂ, 0 < z.im → IsPasturSolution ν t z (resolventTransform μ z)) :
    μ = ν.freeConv (semicircleReal 0 t) :=
  haveI := Measure.isProbabilityMeasure_freeConv hν (isCompact_support_semicircleReal 0 t)
  Measure.ext_of_resolventTransform fun z hz ↦
    (isPasturSolution_iff_eq_resolventTransform_freeConv_semicircleReal hν hz).1 (h z hz)

end TauCeti.Probability
