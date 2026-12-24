/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The `L²` Fourier transform as a limit of Fourier integrals

Let `V` be a finite-dimensional real inner product space and `H` a complex Hilbert space. The
Fourier integral of `f ∈ L²(V; H)` need not converge, but the `L²` Fourier transform of `f` is the
limit in `L²` of the Fourier integrals of regularizations of `f` which are integrable. For the
Fourier integral `𝓕 g` of `g ∈ L¹`, Plancherel's theorem gives `‖𝓕 g − 𝓕 f‖₂ = ‖g − f‖₂`
(`MeasureTheory.Integrable.eLpNorm_fourier_sub_fourier_toLp`).
So if bounded multipliers `c i ∈ L²` tend to `1` almost everywhere, the Fourier integrals of
`c i • f` converge to `𝓕 f` in `L²`. The truncations to the balls `B(0, N)`, as `N → ∞`, and the
damping by `e^{−ε‖x‖}`, as `ε → 0⁺`, are the two classical cases.

## Main results

* `MeasureTheory.MemLp.tendsto_eLpNorm_fourier_smul_sub`: convergence for bounded multipliers in
  `L²` which tend to `1` almost everywhere.
* `MeasureTheory.MemLp.tendsto_eLpNorm_fourier_indicator_ball_sub`: convergence of the Fourier
  integrals of the truncations to balls.
* `MeasureTheory.MemLp.tendsto_eLpNorm_fourier_exp_neg_mul_norm_sub`: convergence of the Fourier
  integrals under the damping `e^{−ε‖x‖}`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §2.2.4,
  pp. 113–114, (2.2.17).
* V. Serov, *Fourier Series, Fourier Transform and Their Applications to Mathematical Physics*,
  Springer, 2017, Exercise 17.3, p. 146.
* B. Braams, `lean-SFIT`, file `SFIT/Fourier/L2.lean`, <https://github.com/bjbraams/lean-SFIT>:
  the argument for the truncations to balls (`eLpNorm_fourier_sub_indicator`,
  `tendsto_eLpNorm_fourier_indicator_ball_sub`) is adapted from there.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {f : V → H}

namespace MeasureTheory

/-- **The `L²` Fourier transform through multipliers.** Let `f ∈ L²(V; H)`, and let the scalar
functions `c i ∈ L²` be bounded by a constant `C` and tend to `1` almost everywhere, along a
countably generated filter. Then the Fourier integrals of the integrable functions `c i • f`
converge in `L²` to the `L²` Fourier transform of `f`. -/
theorem MemLp.tendsto_eLpNorm_fourier_smul_sub (hf : MemLp f 2) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {c : ι → V → ℂ} (hc : ∀ᶠ i in l, MemLp (c i) 2) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ᵐ x, ‖c i x‖ ≤ C) (hlim : ∀ᵐ x, Tendsto (fun i ↦ c i x) l (𝓝 1)) :
    Tendsto (fun i ↦ eLpNorm (𝓕 (fun x ↦ c i x • f x) -
      ⇑(𝓕 (hf.toLp f) : Lp H 2 (volume : Measure V))) 2 volume) l (𝓝 0) := by
  refine (TauCeti.tendsto_eLpNorm_smul_sub_of_ae_tendsto_one ENNReal.ofNat_ne_top hf
    (hc.mono fun _ h ↦ h.aestronglyMeasurable) hC hlim).congr' ?_
  filter_upwards [hc] with i hi
  have hg : Integrable (fun x ↦ c i x • f x) := memLp_one_iff_integrable.mp (hi.smul hf)
  exact (hg.eLpNorm_fourier_sub_fourier_toLp hf).symm

/-- **Ball truncation converges in `L²`.** For `f ∈ L²(V; H)`, the Fourier integrals of the
truncations of `f` to the balls `B(0, N)` converge in `L²` to the `L²` Fourier transform of `f`, as
`N → ∞`. -/
theorem MemLp.tendsto_eLpNorm_fourier_indicator_ball_sub (hf : MemLp f 2) :
    Tendsto (fun N : ℝ ↦ eLpNorm (𝓕 ((Metric.ball (0 : V) N).indicator f) -
      ⇑(𝓕 (hf.toLp f) : Lp H 2 (volume : Measure V))) 2 volume) atTop (𝓝 0) := by
  have hind (N : ℝ) : (Metric.ball (0 : V) N).indicator f =
      fun x ↦ (Metric.ball (0 : V) N).indicator (fun _ ↦ (1 : ℂ)) x • f x := by
    simp only [← indicator_smul_left, one_smul]
  simp only [hind]
  refine hf.tendsto_eLpNorm_fourier_smul_sub (C := 1)
    (.of_forall fun N ↦ memLp_indicator_const 2
      (measurableSet_ball (x := (0 : V)) (ε := N)).nullMeasurableSet 1 (.inr measure_ball_ne_top))
    (.of_forall fun N ↦ .of_forall fun x ↦ (norm_indicator_le_norm_self _ _).trans_eq norm_one)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop ‖x‖] with N hN
  rw [indicator_of_mem (mem_ball_zero_iff.mpr hN)]

/-- **Abel damping converges in `L²`.** For `f ∈ L²(V; H)`, the Fourier integrals of `e^{−ε‖x‖} f`
converge in `L²` to the `L²` Fourier transform of `f`, as `ε → 0⁺`. -/
theorem MemLp.tendsto_eLpNorm_fourier_exp_neg_mul_norm_sub (hf : MemLp f 2) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (𝓕 (fun x ↦ (Real.exp (-(ε * ‖x‖)) : ℂ) • f x) -
      ⇑(𝓕 (hf.toLp f) : Lp H 2 (volume : Measure V))) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  refine hf.tendsto_eLpNorm_fourier_smul_sub (C := 1) ?_ ?_ (.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (TauCeti.memLp_exp_neg_mul_norm volume hε 2 two_ne_zero).ofReal
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine .of_forall fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff,
      neg_nonpos]
    positivity
  · have h : Continuous fun ε : ℝ ↦ (Real.exp (-(ε * ‖x‖)) : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

end MeasureTheory
