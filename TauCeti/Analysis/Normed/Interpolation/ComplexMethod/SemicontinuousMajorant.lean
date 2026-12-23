/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.HarmonicMajorant
public import TauCeti.Analysis.Complex.VerticalStrip.CircleTransport
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Complex.Poisson.Approximation
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.CircleAverage
import TauCeti.MeasureTheory.Integral.GeometricMean
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Semicontinuous harmonic majorants and the logarithmic and `Lᵖ` boundary bounds

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, and let `F` be a
bounded-boundary strip function with boundary traces `g = (g₀, g₁)` and `F θ = u`. The harmonic
majorant bound `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage` estimates
`‖u‖_θ` by `exp (⨍ φ)` for a *continuous* function `φ` on the unit circle with
`‖gⱼ t‖ ≤ exp (φ (stripToDisk θ (j + t i)))`. The boundary data of a strip function are given on
the two lines, and transported to the circle they need not extend continuously across the two
points where the lines meet at infinity. This file allows *upper semicontinuous* majorants.

* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage_of_upperSemicontinuousOn`:
  `‖u‖_θ ≤ exp (⨍ ψ)` for every `ψ` upper semicontinuous on the unit circle with
  `‖gⱼ t‖ ≤ exp (ψ (stripToDisk θ (j + t i)))`. No integrability of `ψ` is assumed: if `u ≠ 0`,
  the bound itself forces it.
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage_stripBoundaryToDisk`:
  the same bound for functions `h₀`, `h₁` on the two lines, upper semicontinuous and bounded above,
  with `‖gⱼ t‖ ≤ exp (hⱼ t)`, transported to the circle by
  `TauCeti.Complex.HadamardThreeLines.stripBoundaryToDisk`.
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage_log_add`: the case
  `hⱼ t = log (‖gⱼ t‖ + ε)`, `ε ≥ 0`, of the regularized logarithms of the boundary norms (with
  Lean's convention `log 0 = 0` when `ε = 0`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_stripPoisson`: for `ε > 0`, the same
  bound written on the strip,
  `‖u‖_θ ≤ exp (∫ P(θ, t) log (‖g₀ t‖ + ε) dt + ∫ P(1 - θ, t) log (‖g₁ t‖ + ε) dt)`, with the
  Poisson kernel `P` of the strip
  (`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_stripPoisson_lp`: for traces `gⱼ` in
  `L^{qⱼ}(ℝ)` and conjugate exponents `rⱼ`,
  `‖u‖_θ ≤ ‖P(θ, ·)‖_{r₀} ‖g₀‖_{q₀} + ‖P(1 - θ, ·)‖_{r₁} ‖g₁‖_{q₁}`.

Since the average over the circle is the harmonic measure of the strip seen from `θ`, the
logarithmic bound is the estimate `‖u‖_θ ≤ exp ∫ log (‖gⱼ‖ + ε) dω_θ` against the harmonic
measure `ω_θ` of the two boundary lines, which for `u ≠ 0` is the logarithmic estimate
`log ‖u‖_θ ≤ ∫ log (‖gⱼ‖ + ε) dω_θ`. This is the input for comparing the complex
interpolation space of a couple of finite `ℓ^q` sums with the `ℓ^q` sum of the interpolation
spaces, and for bounding the interpolation norm by `L^q` norms of the boundary traces.

## The argument

On the compact circle, an upper semicontinuous function bounded above is the pointwise limit of a
decreasing sequence of continuous majorants `φ n`
(`UpperSemicontinuousOn.exists_continuousOn_antitone_tendsto`), and each satisfies
`‖u‖_θ ≤ exp (⨍ φ n)`. If `u ≠ 0`, the averages `⨍ φ n` are bounded below by `log ‖u‖_θ`, so the
limit of the averages is the average of the limit
(`TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto`, at the centre of the disc). For
`ε > 0` the transported logarithms are bounded, hence integrable on the circle, and the change of
variables `TauCeti.Complex.HadamardThreeLines.circleAverage_eq_stripPoisson_integrals` turns
their average into the two Poisson integrals along the boundary lines. The two Poisson kernels
are probability densities on the line split into masses `1 - θ` and `θ`, so Jensen's inequality,
the weighted arithmetic–geometric mean inequality and Hölder's inequality
(`TauCeti.le_sum_lpNorm_mul_lpNorm_of_forall_le_exp`) turn the logarithmic bound into the
boundary `L^q` bound.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Lemma 4.3.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.10 and Corollary C.2.11.
-/

public section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

open TauCeti.Complex.HadamardThreeLines

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ}

/-- **Semicontinuous harmonic majorant bound.** Let `0 < θ < 1` and let `F` be a bounded-boundary
strip function with traces `g` and `F θ = u`. Let `ψ` be upper semicontinuous on the unit circle
with `‖g₀ t‖ ≤ exp (ψ (stripToDisk θ (t i)))` and `‖g₁ t‖ ≤ exp (ψ (stripToDisk θ (1 + t i)))` for
all real `t`. Then `‖u‖_θ ≤ exp (⨍ ψ)`, where `⨍ ψ` is the average of `ψ` over the unit circle. -/
theorem norm_le_exp_circleAverage_of_upperSemicontinuousOn (hθ : θ ∈ Ioo 0 1)
    {u : C.ComplexMethodSpace θ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (hu : toSum u = F θ) {ψ : ℂ → ℝ}
    (hψ : UpperSemicontinuousOn ψ (sphere 0 1))
    (h₀ : ∀ t : ℝ, ‖g.1 t‖ ≤ Real.exp (ψ (stripToDisk θ (t * I))))
    (h₁ : ∀ t : ℝ, ‖g.2 t‖ ≤ Real.exp (ψ (stripToDisk θ (1 + t * I)))) :
    ‖u‖ ≤ Real.exp (Real.circleAverage ψ 0 1) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa using (Real.exp_pos _).le
  -- Continuous majorants `φ n` of `ψ` on the circle, decreasing to `ψ`.
  obtain ⟨φ, hφc, hψφ, hanti, hφψ⟩ := hψ.exists_continuousOn_antitone_tendsto
    (hψ.bddAbove_of_isCompact (isCompact_sphere 0 1))
  -- Each majorant bounds the interpolation norm.
  have hbound (n : ℕ) : ‖u‖ ≤ Real.exp (Real.circleAverage (φ n) 0 1) :=
    norm_le_exp_circleAverage hθ hF hu (hφc n)
      (fun t ↦ (h₀ t).trans (Real.exp_le_exp.2 (hψφ n _ (by simp [hθ]))))
      (fun t ↦ (h₁ t).trans (Real.exp_le_exp.2 (hψφ n _ (by simp [hθ]))))
  -- The averages of the majorants are bounded below by `log ‖u‖`, so they converge to `⨍ ψ`.
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image (hφc 0)
  have hlim := TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto (c := 0) (R := 1) (x₀ := 0)
    (g := fun z ↦ ((ψ z : ℝ) : EReal)) (w := φ) (M := M) (C := Real.log ‖u‖)
    (Eventually.of_forall fun n ↦ (hφc n).circleIntegrable zero_le_one)
    (Eventually.of_forall fun n z hz ↦
      EReal.coe_le_coe_iff.2 (hψφ n z (by rwa [abs_one] at hz)))
    (Eventually.of_forall fun n z hz ↦ by
      rw [abs_one] at hz
      exact (hanti z hz (Nat.zero_le n)).trans (hM ⟨z, hz, rfl⟩))
    (fun z hz ↦ (continuous_coe_real_ereal.tendsto _).comp (hφψ z (by rwa [abs_one] at hz)))
    (by simp)
    (Eventually.of_forall fun n ↦ by
      rw [TauCeti.planarPoissonIntegral_self _ _ one_ne_zero,
        Real.log_le_iff_le_exp (norm_pos_iff.2 hu0)]
      exact hbound n).frequently
    (x := 0) (by simp)
  simp only [TauCeti.planarPoissonIntegral_self _ _ one_ne_zero, EReal.toReal_coe] at hlim
  exact ge_of_tendsto' ((Real.continuous_exp.tendsto _).comp hlim) hbound

/-- **Harmonic majorant bound for boundary data on the lines.** Let `0 < θ < 1` and let `F` be a
bounded-boundary strip function with traces `g` and `F θ = u`. Let `h₀` and `h₁` be upper
semicontinuous and bounded above, with `‖g₀ t‖ ≤ exp (h₀ t)` and `‖g₁ t‖ ≤ exp (h₁ t)` for all real
`t`. Then `‖u‖_θ ≤ exp (⨍ stripBoundaryToDisk θ h₀ h₁)`, the average being over the unit circle,
to which `stripBoundaryToDisk θ` transports `h₀` and `h₁` along `stripToDisk θ`. -/
theorem norm_le_exp_circleAverage_stripBoundaryToDisk (hθ : θ ∈ Ioo 0 1)
    {u : C.ComplexMethodSpace θ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (hu : toSum u = F θ) {h₀ h₁ : ℝ → ℝ}
    (hc₀ : UpperSemicontinuous h₀) (hc₁ : UpperSemicontinuous h₁)
    (hb₀ : BddAbove (range h₀)) (hb₁ : BddAbove (range h₁))
    (hg₀ : ∀ t : ℝ, ‖g.1 t‖ ≤ Real.exp (h₀ t)) (hg₁ : ∀ t : ℝ, ‖g.2 t‖ ≤ Real.exp (h₁ t)) :
    ‖u‖ ≤ Real.exp (Real.circleAverage (stripBoundaryToDisk θ h₀ h₁) 0 1) :=
  norm_le_exp_circleAverage_of_upperSemicontinuousOn hθ hF hu
    ((upperSemicontinuous_stripBoundaryToDisk hc₀ hc₁ hb₀ hb₁).upperSemicontinuousOn _)
    (fun t ↦ by rw [stripBoundaryToDisk_stripToDisk_mul_I hθ]; exact hg₀ t)
    (fun t ↦ by rw [stripBoundaryToDisk_stripToDisk_one_add_mul_I hθ]; exact hg₁ t)

/-- **Logarithmic boundary bound.** Let `0 < θ < 1` and let `F` be a bounded-boundary strip
function with traces `g` and `F θ = u`. For `ε ≥ 0`, `‖u‖_θ` is at most `exp` of the average over
the unit circle of the regularized logarithms `log (‖g₀ t‖ + ε)` and `log (‖g₁ t‖ + ε)` of the
boundary norms, transported to the circle along `stripToDisk θ`; for `u ≠ 0` this says that
`log ‖u‖_θ` is at most that average. At `ε = 0` a zero of a boundary trace contributes
`log 0 = 0`. -/
theorem norm_le_exp_circleAverage_log_add (hθ : θ ∈ Ioo 0 1)
    {u : C.ComplexMethodSpace θ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (hu : toSum u = F θ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖u‖ ≤ Real.exp (Real.circleAverage (stripBoundaryToDisk θ
      (fun t ↦ Real.log (‖g.1 t‖ + ε)) (fun t ↦ Real.log (‖g.2 t‖ + ε))) 0 1) := by
  -- The regularized logarithm of a bounded continuous nonnegative function is upper
  -- semicontinuous, bounded above and a logarithmic majorant of the function. Where
  -- `f t + ε = 0`, which needs `ε = 0`, it takes the value `log 0 = 0`, at least its values
  -- `log (f s + ε) ≤ 0` nearby.
  have key {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {b : ℝ} (hb : ∀ t, f t ≤ b) :
      UpperSemicontinuous (fun t ↦ Real.log (f t + ε)) ∧
        BddAbove (range fun t ↦ Real.log (f t + ε)) ∧
        ∀ t, f t ≤ Real.exp (Real.log (f t + ε)) := by
    have hnn (t : ℝ) : 0 ≤ f t + ε := add_nonneg (hf0 t) hε
    have hfc : Continuous fun t ↦ f t + ε := hf.add continuous_const
    refine ⟨fun t y hy ↦ ?_, ⟨max 0 (Real.log (b + ε)), ?_⟩,
      fun t ↦ (le_add_of_nonneg_right hε).trans (Real.le_exp_log _)⟩
    · rcases (hnn t).eq_or_lt with h | h
      · dsimp only at hy
        rw [← h, Real.log_zero] at hy
        filter_upwards [hfc.continuousAt.eventually (gt_mem_nhds (h ▸ zero_lt_one))] with s hs
        exact (Real.log_nonpos (hnn s) hs.le).trans_lt hy
      · exact (hfc.continuousAt.log h.ne').upperSemicontinuousAt y hy
    · rintro _ ⟨t, rfl⟩
      dsimp only
      rcases (hnn t).eq_or_lt with h | h
      · rw [← h, Real.log_zero]
        exact le_max_left _ _
      · exact (Real.log_le_log h (by linarith [hb t])).trans (le_max_right _ _)
  obtain ⟨hc₀, hb₀, hg₀⟩ := key g.1.continuous.norm (fun _ ↦ norm_nonneg _) g.1.norm_coe_le_norm
  obtain ⟨hc₁, hb₁, hg₁⟩ := key g.2.continuous.norm (fun _ ↦ norm_nonneg _) g.2.norm_coe_le_norm
  exact norm_le_exp_circleAverage_stripBoundaryToDisk hθ hF hu hc₀ hc₁ hb₀ hb₁ hg₀ hg₁

/-- **Logarithmic boundary bound, Poisson form.** Let `0 < θ < 1` and let `F` be a
bounded-boundary strip function with traces `g` and `F θ = u`. For `ε > 0`,
`‖u‖_θ ≤ exp (∫ P(θ, t) log (‖g₀ t‖ + ε) dt + ∫ P(1 - θ, t) log (‖g₁ t‖ + ε) dt)`, where `P` is
the Poisson kernel `stripPoissonKernel` of the strip; for `u ≠ 0` this says that `log ‖u‖_θ` is
at most the sum of the integrals of the regularized logarithms of the boundary norms against the
harmonic measure of the strip seen from `θ`. -/
theorem norm_le_exp_stripPoisson (hθ : θ ∈ Ioo 0 1)
    {u : C.ComplexMethodSpace θ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (hu : toSum u = F θ) {ε : ℝ} (hε : 0 < ε) :
    ‖u‖ ≤ Real.exp ((∫ t : ℝ, stripPoissonKernel θ t * Real.log (‖g.1 t‖ + ε)) +
      ∫ t : ℝ, stripPoissonKernel (1 - θ) t * Real.log (‖g.2 t‖ + ε)) := by
  -- For `ε > 0` the regularized logarithm of a bounded nonnegative continuous function is
  -- continuous and lies between `log ε` and `log (b + ε)`, `b` a bound of the function.
  have key {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {b : ℝ} (hb : ∀ t, f t ≤ b) :
      Continuous (fun t ↦ Real.log (f t + ε)) ∧ (∀ t, Real.log ε ≤ Real.log (f t + ε)) ∧
        ∀ t, Real.log (f t + ε) ≤ Real.log (b + ε) :=
    ⟨(hf.add continuous_const).log fun t ↦ (add_pos_of_nonneg_of_pos (hf0 t) hε).ne',
      fun t ↦ Real.log_le_log hε (by linarith [hf0 t]),
      fun t ↦ Real.log_le_log (by linarith [hf0 t]) (by linarith [hb t])⟩
  obtain ⟨hc₀, hl₀, hu₀⟩ := key g.1.continuous.norm (fun _ ↦ norm_nonneg _) g.1.norm_coe_le_norm
  obtain ⟨hc₁, hl₁, hu₁⟩ := key g.2.continuous.norm (fun _ ↦ norm_nonneg _) g.2.norm_coe_le_norm
  have hb₀ : BddAbove (range fun t ↦ Real.log (‖g.1 t‖ + ε)) := ⟨_, forall_mem_range.2 hu₀⟩
  have hb₁ : BddAbove (range fun t ↦ Real.log (‖g.2 t‖ + ε)) := ⟨_, forall_mem_range.2 hu₁⟩
  -- The transported logarithms are bounded and measurable, so integrable on the circle.
  have hint : CircleIntegrable (stripBoundaryToDisk θ
      (fun t ↦ Real.log (‖g.1 t‖ + ε)) (fun t ↦ Real.log (‖g.2 t‖ + ε))) 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2 <|
      MeasureTheory.Measure.integrableOn_of_bounded (M := max |Real.log ε|
        |max (⨆ t, Real.log (‖g.1 t‖ + ε)) (⨆ t, Real.log (‖g.2 t‖ + ε))|) measure_Ioc_lt_top.ne
        ((upperSemicontinuous_stripBoundaryToDisk hc₀.upperSemicontinuous
          hc₁.upperSemicontinuous hb₀ hb₁).measurable.comp
            (continuous_circleMap 0 1).measurable).aestronglyMeasurable
        (.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (le_stripBoundaryToDisk hb₀ hl₀ hl₁ _)
      (stripBoundaryToDisk_le hb₀ hb₁ _)
  simpa only [circleAverage_eq_stripPoisson_integrals hθ hint, smul_eq_mul,
    stripBoundaryToDisk_stripToDisk_mul_I hθ, stripBoundaryToDisk_stripToDisk_one_add_mul_I hθ]
    using norm_le_exp_circleAverage_log_add hθ hF hu hε.le

/-- **Boundary `Lᵖ` bound for the complex method.** Let `0 < θ < 1` and let `F` be a
bounded-boundary strip function with traces `g` and `F θ = u`. If the trace `gⱼ` lies in
`L^{qⱼ}(ℝ)` and `rⱼ` is the conjugate exponent of `qⱼ` (`1 ≤ qⱼ ≤ ∞`), then
`‖u‖_θ ≤ ‖P(θ, ·)‖_{r₀} ‖g₀‖_{q₀} + ‖P(1 - θ, ·)‖_{r₁} ‖g₁‖_{q₁}`,
where `P` is the Poisson kernel `stripPoissonKernel` of the strip. -/
theorem norm_le_stripPoisson_lp (hθ : θ ∈ Ioo 0 1)
    {u : C.ComplexMethodSpace θ} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hF : C.IsBoundedStripFunction F g) (hu : toSum u = F θ) {q₀ q₁ r₀ r₁ : ℝ≥0∞}
    (h₀ : q₀.HolderConjugate r₀) (h₁ : q₁.HolderConjugate r₁)
    (hg₀ : MemLp (fun t ↦ g.1 t) q₀) (hg₁ : MemLp (fun t ↦ g.2 t) q₁) :
    ‖u‖ ≤ lpNorm (stripPoissonKernel θ) r₀ volume * lpNorm (fun t ↦ g.1 t) q₀ volume +
      lpNorm (stripPoissonKernel (1 - θ)) r₁ volume * lpNorm (fun t ↦ g.2 t) q₁ volume := by
  -- The two Poisson kernels are probability densities split into masses `1 - θ` and `θ`, and
  -- the logarithmic bound `norm_le_exp_stripPoisson` holds for every `ε > 0`.
  have hθ' : 1 - θ ∈ Ioo 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hr₀ : r₀ ≠ 0 := (one_pos.trans_le (ENNReal.HolderConjugate.one_le r₀ q₀)).ne'
  have hr₁ : r₁ ≠ 0 := (one_pos.trans_le (ENNReal.HolderConjugate.one_le r₁ q₁)).ne'
  have h := le_sum_lpNorm_mul_lpNorm_of_forall_le_exp (s := Finset.univ) (a := ‖u‖)
    (K := ![stripPoissonKernel θ, stripPoissonKernel (1 - θ)])
    (b := ![fun t ↦ ‖g.1 t‖, fun t ↦ ‖g.2 t‖]) (q := ![q₀, q₁]) (r := ![r₀, r₁]) (μ := volume)
    (fun i _ ↦ by fin_cases i <;> assumption)
    (fun i _ ↦ by
      fin_cases i
      exacts [.of_forall fun t ↦ (stripPoissonKernel_pos hθ t).le,
        .of_forall fun t ↦ (stripPoissonKernel_pos hθ' t).le])
    (fun i _ ↦ by fin_cases i <;> exact integrable_stripPoissonKernel _)
    (fun i _ ↦ by fin_cases i; exacts [memLp_stripPoissonKernel _ hr₀,
      memLp_stripPoissonKernel _ hr₁])
    (by
      simp [Fin.sum_univ_two, integral_stripPoissonKernel ⟨hθ.1, by linarith [hθ.2]⟩,
        integral_stripPoissonKernel ⟨hθ'.1, by linarith [hθ'.2]⟩])
    (fun i _ ↦ by fin_cases i <;> exact .of_forall fun _ ↦ norm_nonneg _)
    (fun i _ ↦ by fin_cases i; exacts [hg₀.norm, hg₁.norm])
    (fun ε hε ↦ by simpa [Fin.sum_univ_two] using norm_le_exp_stripPoisson hθ hF hu hε)
  simpa [Fin.sum_univ_two, lpNorm_norm g.1.continuous.aestronglyMeasurable,
    lpNorm_norm g.2.continuous.aestronglyMeasurable] using h

end TauCeti.CompatibleCouple.ComplexMethodSpace
