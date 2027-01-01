/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.PeakFunction
import TauCeti.Analysis.Convolution.Oscillation

/-!
# Approximate identities with decaying kernels on a compact group

Let `μ` be a Haar measure on a compact commutative topological group `G`, and let `k i` be a
family of continuous nonnegative kernels of integral one which tend to zero uniformly outside
every neighbourhood of `0`. For `1 ≤ p < ∞` and `f ∈ Lᵖ(G, μ; E)` with values in a real Banach
space, the convolutions `k i ⋆ f` converge to `f` in `Lᵖ`
(`MeasureTheory.MemLp.tendsto_eLpNorm_convolution_sub`).

Unlike `MeasureTheory.Lp.tendsto_convolutionL_left`, the kernels need not vanish outside any
neighbourhood of the identity; this covers the Fejér kernels on the circle. Since the kernel has
integral one, the error `k ⋆ f - f` is the average of the increments `f (· - t) - f` against `k`,
so Minkowski's integral inequality bounds its `Lᵖ` norm by the average of the translation moduli
`t ↦ ‖f (· + t) - f‖ₚ` against `k` (`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`,
which holds on any commutative topological group with a negation-invariant Haar measure).
Translation is strongly continuous on `Lᵖ` for `p < ∞`, so these moduli form a continuous function
vanishing at `0`, and the peak-function lemma
`MeasureTheory.tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto` shows that their averages
tend to zero.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, third edition, Cambridge University
  Press (2004), Chapter I, §2.
-/

public section

open MeasureTheory Filter
open scoped Convolution ENNReal Topology

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
  {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **`Lᵖ` convergence of approximate identities on a compact group**: for `1 ≤ p < ∞`, let `k i`
be eventually continuous, nonnegative kernels of integral one which tend to zero uniformly
outside every neighbourhood of `0`. Then `k i ⋆ f → f` in `Lᵖ` for every `f ∈ Lᵖ` with values
in a real Banach space. -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_convolution_sub {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {f : G → E} (hf : MemLp f p μ) {ι : Type*} {l : Filter ι} {k : ι → G → ℝ}
    (hk_nonneg : ∀ᶠ i in l, ∀ x, 0 ≤ k i x) (hk_cont : ∀ᶠ i in l, Continuous (k i))
    (hk_int : ∀ᶠ i in l, ∫ x, k i x ∂μ = 1)
    (hk_unif : ∀ s ∈ 𝓝 (0 : G), TendstoUniformlyOn k 0 l sᶜ) :
    Tendsto (fun i ↦ eLpNorm (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p μ) l (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (p ≠ ∞) := ⟨hp'⟩
  -- The translation modulus `ω t = ‖f (· + t) - f‖ₚ`, as a norm in `Lᵖ`, is continuous.
  set u := hf.toLp f
  let ω : G → ℝ := fun t ↦ ‖(DomAddAct.mk t +ᵥ u) - u‖
  have hω : Continuous ω :=
    ((DomAddAct.continuous_mk.vadd continuous_const).sub continuous_const).norm
  have hωi : Integrable ω μ :=
    hω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heLp (t : G) : eLpNorm (fun x ↦ f (x + t) - f x) p μ = ENNReal.ofReal (ω t) := by
    rw [ofReal_norm, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk t +ᵥ u) u,
      DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk t) u,
      (measurePreserving_add_left μ t).quasiMeasurePreserving.ae hf.coeFn_toLp,
      hf.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₄]
    simpa [add_comm] using h₃.symm
  -- The kernels have mass one and tend to zero uniformly away from the identity.
  have hpeak : Tendsto (fun i ↦ ∫ t, k i t * ω t ∂μ) l (𝓝 0) := by
    have h := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto (μ := μ) (φ := k) (l := l)
      (x₀ := 0) (g := ω) MeasurableSet.univ MeasurableSet.univ subset_rfl Filter.univ_mem
      (measure_ne_top _ _) (hk_nonneg.mono fun i h x _ ↦ h x)
      (fun s hs h0 ↦ by
        rw [← Set.compl_eq_univ_sdiff]
        exact hk_unif s (hs.mem_nhds h0))
      (tendsto_const_nhds.congr' ?_) (hk_cont.mono fun i h ↦ h.aestronglyMeasurable)
      hωi.integrableOn (by simpa [ω, nhdsWithin_univ] using hω.tendsto 0)
    · simpa only [Measure.restrict_univ, smul_eq_mul] using h
    · filter_upwards [hk_int] with i hi
      rw [Measure.restrict_univ, hi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (ENNReal.tendsto_ofReal hpeak)) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hk_nonneg, hk_cont, hk_int] with i hi₀ hic hi₁
  have h := (HasCompactSupport.of_compactSpace (k i)).eLpNorm_convolution_sub_le_lintegral hic
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (C := 1) (fun a b ↦ by simp [norm_smul])
    (hf.locallyIntegrable hp) hf.aestronglyMeasurable hp hp'
  simp only [hi₁, ContinuousLinearMap.lsmul_apply, one_smul, ENNReal.coe_one, one_mul] at h
  refine h.trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ k i t * ω t)
    ((hic.mul hω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun t ↦ mul_nonneg (hi₀ t) (norm_nonneg _))]
  exact lintegral_congr fun t ↦ by
    rw [heLp, ENNReal.ofReal_mul (hi₀ t), Real.eNorm_of_nonneg (hi₀ t)]
