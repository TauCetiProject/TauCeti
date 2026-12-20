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
Fourier integral `𝓕 g` of `g ∈ L¹`, Plancherel's theorem gives `‖𝓕 g − 𝓕 f‖₂ = ‖g − f‖₂`.
So if bounded multipliers `c i ∈ L²` tend to `1` almost everywhere, the Fourier integrals of
`c i • f` converge to `𝓕 f` in `L²`. The truncations to the balls `B(0, N)`, as `N → ∞`, and the
damping by `e^{−ε‖x‖}`, as `ε → 0⁺`, are the two classical cases.

## Main results

* `MeasureTheory.Integrable.memLp_fourier_two_iff`: for `g ∈ L¹`, `𝓕 g ∈ L²` exactly when
  `g ∈ L²`.
* `MeasureTheory.Integrable.eLpNorm_fourier_sub_fourier_toLp`: `‖𝓕 g − 𝓕 f‖₂ = ‖g − f‖₂` for
  `g ∈ L¹` and `f ∈ L²`.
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

/-- The Fourier integral of an integrable function is square integrable exactly when the function
is. -/
@[simp]
theorem Integrable.memLp_fourier_two_iff {g : V → H} (hg : Integrable g) :
    MemLp (𝓕 g) 2 ↔ MemLp g 2 := by
  refine ⟨fun h ↦ ?_, hg.memLp_fourier_two⟩
  -- As tempered distributions, `g` is the inverse Fourier transform of `𝓕 g ∈ L²`.
  set u : Lp H 1 (volume : Measure V) := (memLp_one_iff_integrable.mpr hg).toLp g
  have hu : u =ᵐ[volume] g := MemLp.coeFn_toLp _
  have hd : 𝓕 (u : 𝓢'(V, H)) = (h.toLp (𝓕 g) : Lp H 2 (volume : Measure V)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hg hu, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  have hu' : (u : 𝓢'(V, H)) = (𝓕⁻ (h.toLp (𝓕 g)) : Lp H 2 (volume : Measure V)) := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, ← hd, FourierTransform.fourierInv_fourier_eq]
  have hae := Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.mp hu'
  exact (Lp.memLp _).ae_eq (hae.symm.trans hu)

/-- **Plancherel's theorem for approximations.** For an integrable function `g` and `f ∈ L²`, the
distance in `L²` from the Fourier integral of `g` to the `L²` Fourier transform of `f` is the
distance from `g` to `f`. If `g ∉ L²`, both are infinite. -/
theorem Integrable.eLpNorm_fourier_sub_fourier_toLp {g : V → H} (hg : Integrable g)
    (hf : MemLp f 2) :
    eLpNorm (𝓕 g - ⇑(𝓕 (hf.toLp f) : Lp H 2 (volume : Measure V))) 2 volume =
      eLpNorm (g - f) 2 volume := by
  by_cases hg₂ : MemLp g 2
  · calc eLpNorm (𝓕 g - ⇑(𝓕 (hf.toLp f) : Lp H 2 (volume : Measure V))) 2 volume
        = eLpNorm (𝓕 ((hg₂.sub hf).toLp (g - f)) : Lp H 2 (volume : Measure V)) 2 volume := by
          rw [MemLp.toLp_sub hg₂ hf, FourierTransform.fourier_sub]
          exact eLpNorm_congr_ae (((hg.coeFn_fourier_toLp hg₂).symm.sub .rfl).trans
            (Lp.coeFn_sub _ _).symm)
      _ = eLpNorm (g - f) 2 volume := by
          rw [Lp.eLpNorm_fourier_eq, Lp.eNorm_toLp]
  · have htop {h k : V → H} (hh : ¬MemLp h 2) (hk : MemLp k 2) :
        eLpNorm (h - k) 2 volume = ∞ := by
      by_contra hne
      have hhk : MemLp (h - k) 2 :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hne)
      exact hh (by simpa using hhk.add hk)
    rw [htop hg₂ hf, htop (hg.memLp_fourier_two_iff.not.mpr hg₂) (Lp.memLp _)]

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
