/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.Pastur
public import TauCeti.Probability.FreeProbability.Law.RTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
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

For an arbitrary probability measure `ν` the Pastur equation still has exactly one solution at each
point of the upper half-plane, and these solutions still form the resolvent transform of a
probability measure. The proof approximates `ν` by its images `νₖ` under truncations, which have
compact support. By the stability of the Pastur equation
(`TauCeti.Probability.IsPasturSolution.tendsto_of_tendsto_sub`) the resolvent transforms of
`νₖ ⊞ σ₀` tend to the solutions for `ν`. These satisfy `iy m(iy) → -1` as `y → ∞`, so no mass
escapes to infinity and the measures `νₖ ⊞ σ₀` converge weakly to the required measure.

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
* `TauCeti.Probability.existsUnique_forall_isPasturSolution_resolventTransform`: for every
  probability measure `ν`, without assumption on its support, there is exactly one probability
  measure whose resolvent transform solves the Pastur equation on the upper half-plane.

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

/-! ### The solution as a resolvent transform -/

/-- Every probability measure on `ℝ` is a weak limit of compactly supported ones, for instance of
its images under the truncations `x ↦ max (-k) (min k x)`. -/
private theorem exists_tendsto_isCompact_support (ν : ProbabilityMeasure ℝ) :
    ∃ νs : ℕ → ProbabilityMeasure ℝ,
      (∀ k, IsCompact (νs k : Measure ℝ).support) ∧ Tendsto νs atTop (𝓝 ν) := by
  let X (k : ℕ) (x : ℝ) : ℝ := max (-k) (min k x)
  have hX (k : ℕ) : Measurable (X k) := by fun_prop
  have hlim : TendstoInDistribution X atTop id (fun _ ↦ (ν : Measure ℝ)) (ν : Measure ℝ) := by
    refine tendstoInDistribution_of_ae_tendsto (fun k ↦ (hX k).aemeasurable) aemeasurable_id
      (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with k hk
    have hxk := abs_le.1 (Nat.ceil_le.1 hk)
    simp only [X, id_eq, min_eq_right hxk.2, max_eq_right hxk.1]
  refine ⟨fun k ↦ ((ν : Measure ℝ).map (X k)).toProbabilityMeasure, fun k ↦ ?_, ?_⟩
  · refine Measure.isCompact_support_of_ae_norm_le (r := k) ?_
    refine (ae_map_iff (hX k).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (.of_forall fun x ↦ abs_le.2 ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩)
    exact neg_le_self k.cast_nonneg
  · have hid : ((ν : Measure ℝ).map id).toProbabilityMeasure = ν := Subtype.ext Measure.map_id
    have h : Tendsto _ atTop (𝓝 ((ν : Measure ℝ).map id).toProbabilityMeasure) := hlim.tendsto
    rwa [hid] at h

/-- Solutions `f` of the Pastur equation of a probability measure have the asymptotics
`iy f(iy) → -1` as `y → ∞` of the resolvent transform of a probability measure. -/
private theorem tendsto_mul_I_mul_of_isPasturSolution {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → IsPasturSolution ν t z (f z)) :
    Tendsto (fun y : ℝ ↦ y * Complex.I * f (y * Complex.I)) atTop (𝓝 (-1)) := by
  have hν : Tendsto (fun y : ℝ ↦ y * Complex.I * resolventTransform ν (y * Complex.I)) atTop
      (𝓝 (-1)) := by
    simpa using tendsto_mul_I_mul_resolventTransform (μ := ν)
  -- The two functions differ by at most `t / y`, since `f (iy)` and `iy` are `1 / y`-close.
  have hdiff : Tendsto (fun y : ℝ ↦ y * Complex.I * f (y * Complex.I) -
      y * Complex.I * resolventTransform ν (y * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y ↦ (t : ℝ) * y⁻¹ * y⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y hy
      have hiy : (y * Complex.I).im = y := by simp
      have hsol := hf (y * Complex.I) (hiy.symm ▸ hy)
      have hw : y ≤ (y * Complex.I + t * f (y * Complex.I)).im :=
        hiy.symm.trans_le hsol.im_le_im_add_mul
      have hnorm := hsol.norm_le (hiy.symm ▸ hy)
      rw [probReal_univ, hiy, one_div] at hnorm
      have hsub := norm_resolventTransform_sub_le (μ := ν) (hy.trans_le hw).ne'
        (hiy.symm ▸ hy.ne' : (y * Complex.I).im ≠ 0)
      rw [← hsol.eq_resolventTransform, add_sub_cancel_left, probReal_univ, mul_one, hiy,
        abs_of_pos (hy.trans_le hw), abs_of_pos hy, norm_mul,
        Complex.norm_of_nonneg t.coe_nonneg] at hsub
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hy.le]
      calc y * ‖f (y * Complex.I) - resolventTransform ν (y * Complex.I)‖
          ≤ y * (t * y⁻¹ / (y * y)) := by
            gcongr
            exact hsub.trans (by gcongr)
        _ = t * y⁻¹ * y⁻¹ := by field_simp
    · simpa using (tendsto_inv_atTop_zero.const_mul (t : ℝ)).mul tendsto_inv_atTop_zero
  simpa using hdiff.add hν

/-- **Existence for the Pastur equation in the Stieltjes class.** For every probability measure `ν`
on `ℝ` and every `t ≥ 0` there is exactly one probability measure `μ` whose resolvent transform
solves the Pastur equation `m = m_ν(z + t m)` at every point of the upper half-plane. For compactly
supported `ν` it is `ν ⊞ semicircleReal 0 t`
(`TauCeti.Probability.eq_freeConv_semicircleReal_of_isPasturSolution`). -/
theorem existsUnique_forall_isPasturSolution_resolventTransform (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (t : ℝ≥0) :
    ∃! μ : ProbabilityMeasure ℝ,
      ∀ z : ℂ, 0 < z.im → IsPasturSolution ν t z (resolventTransform (μ : Measure ℝ) z) := by
  choose! f hf using fun (z : ℂ) (hz : 0 < z.im) ↦
    exists_isPasturSolution (t := t) (IsProbabilityMeasure.ne_zero ν) hz
  suffices h : ∃ μ : ProbabilityMeasure ℝ,
      ∀ z : ℂ, 0 < z.im → resolventTransform (μ : Measure ℝ) z = f z by
    obtain ⟨μ, hμ⟩ := h
    refine ⟨μ, fun z hz ↦ hμ z hz ▸ hf z hz, fun μ' hμ' ↦
      ProbabilityMeasure.toMeasure_injective ?_⟩
    exact Measure.ext_of_resolventTransform fun z hz ↦
      ((hμ' z hz).unique (hf z hz) hz).trans (hμ z hz).symm
  -- Approximate `ν` by compactly supported `νs k` and take a limit of the laws `νs k ⊞ σ₀`.
  obtain ⟨νs, hνs, hνlim⟩ := exists_tendsto_isCompact_support ⟨ν, inferInstance⟩
  let μs (k : ℕ) : ProbabilityMeasure ℝ := ⟨(νs k : Measure ℝ).freeConv (semicircleReal 0 t),
    Measure.isProbabilityMeasure_freeConv (hνs k) (isCompact_support_semicircleReal 0 t)⟩
  have hμs (z : ℂ) (hz : 0 < z.im) :
      Tendsto (fun k ↦ resolventTransform (μs k : Measure ℝ) z) atTop (𝓝 (f z)) := by
    have hsol (k : ℕ) := isPasturSolution_resolventTransform_freeConv_semicircleReal (hνs k) t hz
    refine IsPasturSolution.tendsto_of_tendsto_sub (ν := ⟨ν, inferInstance⟩) (hf z hz) hz hνlim
      (.of_forall fun k ↦ (hsol k).im_pos.le) (tendsto_const_nhds.congr fun k ↦ ?_)
    exact (sub_eq_zero.2 (hsol k).eq_resolventTransform).symm
  have htight : IsTightMeasureSet (Set.range fun k ↦ (μs k : Measure ℝ)) :=
    isTightMeasureSet_range_of_tendsto_resolventTransform
      (tendsto_mul_I_mul_of_isPasturSolution hf) fun y hy ↦ hμs _ (by simpa using hy)
  have hacc : Complex.I ∈ closure ({z : ℂ | 0 < z.im} \ {Complex.I}) :=
    mem_closure_ne_iff_frequently_within.2 (eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp))).frequently
  obtain ⟨μ, hμ, -⟩ :=
    ProbabilityMeasure.existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
      htight (by simp) hacc hμs
  exact ⟨μ, fun z hz ↦ tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hμ hz.ne') (hμs z hz)⟩

end TauCeti.Probability
