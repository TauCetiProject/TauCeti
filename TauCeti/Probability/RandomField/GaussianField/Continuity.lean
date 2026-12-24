/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Dudley
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Continuity of Gaussian fields from finite entropy

Let `f : T → Ω → ℝ` be a Gaussian field with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}` and entropy integral `J(δ) = ∫_0^δ H(ε)^{1/2} dε`. If
`J(diam T / 2)` is finite, then `f` has a modification whose paths are bounded and uniformly
continuous for `d`. The field need not be centred and `T` carries no topology: continuity is
measured by `d` alone.

## Main results

* `ProbabilityTheory.IsGaussianProcess.ae_uniformContinuousOn_of_entropyIntegral`: on a countable
  `S ⊆ T`, almost every path of `f` is uniformly continuous for `d`.
* `ProbabilityTheory.IsGaussianProcess.exists_continuous_modification_of_entropyIntegral`:
  **continuity from finite entropy**, the modification with bounded, `d`-uniformly continuous
  paths.

## Implementation notes

The mean `m t = E f t` is split off only inside the probabilistic estimate. Dudley's modulus
bound over countable sets of pairs
(`ProbabilityTheory.IsGaussianProcess.lintegral_iSup_enorm_sub_le_entropyIntegral`) controls the
centred field `f − m` with the canonical pseudometric of `f` itself, and `|m s − m t| ≤ d(s, t)`
handles the mean, so no second pseudometric is introduced.

The countable set on which the paths are controlled is the union of finite `1/(n+1)`-covers
of `T`, which exist because a finite entropy integral makes every covering number finite. The
modification is the limit of a measurable version of `f` along the nearest centres of these
covers, on a measurable event of full probability on which those paths are uniformly continuous
on the centres; it is `0` off that event. The limit is written out along the centres, rather than
taken from Mathlib's extension of uniformly continuous functions from a dense set, because the
sequential form is what makes each coordinate measurable. It agrees with `f t` almost surely
because the centres converge to `t` in `L²(P)`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.3.5,
  (1.3.9), p. 15.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- On a countable set `S` of indices, almost every path of a Gaussian field with finite
entropy integral is uniformly continuous for the canonical pseudometric `d`. -/
theorem ae_uniformContinuousOn_of_entropyIntegral (hf : IsGaussianProcess f P)
    (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) {S : Set T} (hS : S.Countable) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S,
      canonicalDist f P s t < δ → |f s ω - f t ω| < η := by
  have := hf.isProbabilityMeasure
  set X : T → Ω → ℝ := fun t ω ↦ f t ω - P[f t]
  set r : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  set R : ℕ → Set (T × T) := fun n ↦ {p | p.1 ∈ S ∧ p.2 ∈ S ∧ canonicalDist f P p.1 p.2 ≤ r n}
  have hR (n : ℕ) : (R n).Countable :=
    (hS.prod hS).mono fun p (hp : p ∈ R n) ↦ (⟨hp.1, hp.2.1⟩ : p ∈ S ×ˢ S)
  -- The modulus of the centred field over `S` at scale `r n`.
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ p ∈ R n, ‖X p.2 ω - X p.1 ω‖ₑ
  have hM (n : ℕ) : AEMeasurable (M n) P := AEMeasurable.biSup _ (hR n) fun p _ ↦
    (((hf.aemeasurable _).sub_const _).sub ((hf.aemeasurable _).sub_const _)).eNorm
  have hMle (n : ℕ) : ∫⁻ ω, M n ω ∂P ≤ 30 * entropyIntegral f P (ENNReal.ofReal (r n)) :=
    hf.lintegral_iSup_enorm_sub_le_entropyIntegral (hR n) fun p hp ↦ hp.2.2
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hJ : Tendsto (fun n ↦ 30 * entropyIntegral f P (ENNReal.ofReal (r n))) atTop (𝓝 0) := by
    have := (tendsto_entropyIntegral_nhds_zero hH).comp
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hr)
    simpa using ENNReal.Tendsto.const_mul this (Or.inr ENNReal.ofNat_ne_top)
  -- The limit of the moduli has zero mean, so it vanishes almost surely.
  have hL : ∫⁻ ω, ⨅ n, M n ω ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hJ fun n ↦ (lintegral_mono fun ω ↦ iInf_le _ n).trans (hMle n))
      zero_le
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.iInf hM)).mp hL] with ω hω η hη
  obtain ⟨n₁, hn₁⟩ := iInf_lt_iff.mp (hω.trans_lt (ENNReal.ofReal_pos.mpr (half_pos hη)))
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (half_pos hη)
  set n := max n₁ n₂
  have hrn : r n ≤ r n₂ := one_div_le_one_div_of_le (by positivity) (by simp [n])
  refine ⟨r n, by positivity, fun s hs t ht hst ↦ ?_⟩
  -- Increments of `f` are those of the centred field plus a change of mean of size `≤ d`.
  have hpair : (t, s) ∈ R n₁ := ⟨ht, hs, by
    rw [canonicalDist_comm]
    exact hst.le.trans (one_div_le_one_div_of_le (by positivity) (by simp [n]))⟩
  have hX : |X s ω - X t ω| < η / 2 := by
    have := (le_biSup (fun p ↦ ‖X p.2 ω - X p.1 ω‖ₑ) hpair).trans_lt hn₁
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (half_pos hη)] at this
  have hm : |P[f s] - P[f t]| < η / 2 :=
    ((hf.isSecondOrderField.abs_integral_sub_integral_le_canonicalDist s t).trans_lt hst).trans_le
      (hrn.trans hn₂.le)
  calc |f s ω - f t ω| = |(X s ω - X t ω) + (P[f s] - P[f t])| := by
        congr 1
        simp only [X]
        ring
    _ ≤ |X s ω - X t ω| + |P[f s] - P[f t]| := abs_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add hX hm
    _ = η := add_halves η

/-- The limits along nearest centres of a path uniformly continuous on a set of centres. Let
`π n t ∈ S` be within canonical distance `1/(n+1)` of `t`. If `x` is uniformly continuous on `S`
for `d`, then `x (π n t)` converges for every `t`, and the limits form a function that is
uniformly continuous on all of `T` for `d`. -/
private theorem tendsto_limUnder_and_uniformContinuous (hf : IsSecondOrderField f P)
    {S : Set T} {π : ℕ → T → T} (hπS : ∀ n t, π n t ∈ S)
    (hπ : ∀ n t, canonicalDist f P t (π n t) ≤ 1 / (n + 1)) {x : T → ℝ}
    (hx : ∀ η > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t < δ → |x s - x t| < η) :
    (∀ t, Tendsto (fun n ↦ x (π n t)) atTop (𝓝 (limUnder atTop fun n ↦ x (π n t)))) ∧
      ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ →
        |limUnder atTop (fun n ↦ x (π n s)) - limUnder atTop (fun n ↦ x (π n t))| < η := by
  -- Two centres of the same point at levels `n` and `m` are within `1/(n+1) + 1/(m+1)`.
  have hππ (n m : ℕ) (s t : T) : canonicalDist f P (π n s) (π m t) ≤
      1 / (n + 1) + canonicalDist f P s t + 1 / (m + 1) := by
    calc _ ≤ canonicalDist f P (π n s) s + (canonicalDist f P s t + canonicalDist f P t (π m t)) :=
          (hf.canonicalDist_triangle _ _ _).trans
            (add_le_add le_rfl (hf.canonicalDist_triangle _ _ _))
      _ ≤ _ := by linarith [canonicalDist_comm f P (π n s) s ▸ hπ n s, hπ m t]
  have hr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) + 1 / (n + 1) < ε := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).eventually
      (gt_mem_nhds (show (2 : ℝ) * 0 < ε by simpa using hε))
    simpa [two_mul] using this
  have hlim (t : T) : Tendsto (fun n ↦ x (π n t)) atTop (𝓝 (limUnder atTop fun n ↦ x (π n t))) := by
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.mpr fun η hη ↦ ?_)
    obtain ⟨δ, hδ, hδη⟩ := hx η hη
    obtain ⟨N, hN⟩ := (hr δ hδ).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ hδη _ (hπS n t) _ (hπS N t) ((hππ n N t t).trans_lt ?_)⟩
    have : 1 / ((n : ℝ) + 1) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    linarith [hN N le_rfl, canonicalDist_self f P t]
  refine ⟨hlim, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hδη⟩ := hx (η / 2) (half_pos hη)
  refine ⟨δ, hδ, fun s t hst ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, |x (π n s) - x (π n t)| ≤ η / 2 := by
    filter_upwards [hr (δ - canonicalDist f P s t) (sub_pos.mpr hst)] with n hn
    exact (hδη _ (hπS n s) _ (hπS n t) (by linarith [hππ n n s t])).le
  exact (le_of_tendsto (((hlim s).sub (hlim t)).abs) hev).trans_lt (half_lt_self hη)

/-- If points `a n` converge to `t` for the canonical distance of a second-order field and the
values `f (a n)` converge almost surely to `y`, then `y = f t` almost surely: convergence in
`L²(P)` passes to an almost surely convergent subsequence. -/
private theorem ae_eq_of_tendsto_canonicalDist (hf : IsSecondOrderField f P) {a : ℕ → T} {t : T}
    (ha : Tendsto (fun n ↦ canonicalDist f P (a n) t) atTop (𝓝 0)) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f (a n) ω) atTop (𝓝 (y ω))) : y =ᵐ[P] f t := by
  have hL2 : Tendsto (fun n ↦ eLpNorm (f (a n) - f t) 2 P) atTop (𝓝 0) := by
    simp only [hf.eLpNorm_sub_eq_ofReal_canonicalDist]
    simpa using ENNReal.tendsto_ofReal ha
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae
  filter_upwards [hae, hy] with ω hω hyω
  exact tendsto_nhds_unique (hyω.comp hns.tendsto_atTop) hω

/-- A function that is uniformly continuous for the canonical distance is bounded when `T` has
finite covers at every radius. -/
private theorem exists_abs_le_of_uniformContinuous
    (hcov : ∀ ε > 0, ∃ C : Finset T, ∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε) {y : T → ℝ}
    (hy : ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |y s - y t| < η) :
    ∃ M, ∀ t, |y t| ≤ M := by
  obtain ⟨δ, hδ, hδ1⟩ := hy 1 one_pos
  obtain ⟨C, hC⟩ := hcov (δ / 2) (half_pos hδ)
  refine ⟨∑ c ∈ C, |y c| + 1, fun t ↦ ?_⟩
  obtain ⟨c, hc, htc⟩ := hC t
  have h1 := hδ1 t c (htc.trans_lt (half_lt_self hδ))
  have h2 := Finset.single_le_sum (fun c _ ↦ abs_nonneg (y c)) hc
  linarith [abs_sub_abs_le_abs_sub (y t) (y c)]

/-- **Continuity from finite entropy.** A Gaussian field whose entropy integral up to half the
diameter is finite has a modification with measurable coordinates whose paths are bounded and
uniformly continuous for the canonical pseudometric `d`. The field need not be centred. -/
theorem exists_continuous_modification_of_entropyIntegral (hf : IsGaussianProcess f P)
    (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    ∃ f' : T → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, (∃ M, ∀ t, |f' t ω| ≤ M) ∧
        ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |f' s ω - f' t ω| < η := by
  have hso := hf.isSecondOrderField
  -- Finite `1/(n+1)`-covers `C n` of `T`, nearest centres `π n t`, and their union `S`.
  have hcov (ε : ℝ) (hε : 0 < ε) : ∃ C : Finset T, ∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε :=
    canonicalCoveringNumber_lt_top_iff.mp
      (canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top hH hε)
  choose C hC using fun n : ℕ ↦ hcov (1 / (n + 1)) (by positivity)
  choose π hπC hπ using hC
  set S : Set T := ⋃ n, (C n : Set T)
  have hS : S.Countable := countable_iUnion fun n ↦ (C n).countable_toSet
  have hπS (n : ℕ) (t : T) : π n t ∈ S := mem_iUnion.mpr ⟨n, hπC n t⟩
  -- A measurable version `f₀` of `f`, equal to `f` on `S` almost surely, and a measurable event
  -- `G` of full probability on which the paths of `f₀` are uniformly continuous on `S`.
  set f₀ : T → Ω → ℝ := fun t ↦ (hf.aemeasurable t).mk (f t)
  have hagree : ∀ᵐ ω ∂P, ∀ s ∈ S, f s ω = f₀ s ω :=
    (ae_ball_iff hS).mpr fun s _ ↦ (hf.aemeasurable s).ae_eq_mk
  have hgood : ∀ᵐ ω ∂P,
      ∀ η > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S, canonicalDist f P s t < δ → |f₀ s ω - f₀ t ω| < η := by
    filter_upwards [hagree, hf.ae_uniformContinuousOn_of_entropyIntegral hH hS] with ω h₁ h₂
    intro η hη
    obtain ⟨δ, hδ, hδη⟩ := h₂ η hη
    exact ⟨δ, hδ, fun s hs t ht hst ↦ h₁ s hs ▸ h₁ t ht ▸ hδη s hs t ht hst⟩
  obtain ⟨G, hGae, hGm, hG⟩ := hgood.exists_measurable_mem
  -- The modification: on `G` the limit along the centres, and `0` off `G`.
  set f' : T → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ limUnder atTop fun n ↦ f₀ (π n t) ω
  have hext (ω : Ω) (hω : ω ∈ G) := tendsto_limUnder_and_uniformContinuous hso hπS hπ (hG ω hω)
  have hlim (ω : Ω) (hω : ω ∈ G) (t : T) : Tendsto (fun n ↦ f₀ (π n t) ω) atTop (𝓝 (f' t ω)) := by
    simpa [f', indicator_of_mem hω] using (hext ω hω).1 t
  refine ⟨f', fun t ↦ ?_, fun t ↦ ?_, fun ω ↦ ?_⟩
  · -- Measurability: `f' t` is the pointwise limit of `1_G f₀ (π n t)`.
    refine measurable_of_tendsto_metrizable (f := fun n ↦ G.indicator (f₀ (π n t)))
      (fun n ↦ (hf.aemeasurable _).measurable_mk.indicator hGm) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa [indicator_of_mem hω] using hlim ω hω t
    · simp [f', indicator_of_notMem hω]
  · refine ae_eq_of_tendsto_canonicalDist hso (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ canonicalDist_nonneg ..)
      fun n ↦ canonicalDist_comm f P t (π n t) ▸ hπ n t) ?_
    filter_upwards [hagree, hGae] with ω h₁ hω
    simpa only [h₁ _ (hπS _ t)] using hlim ω hω t
  by_cases hω : ω ∈ G
  swap
  · simp only [f', indicator_of_notMem hω, sub_self, abs_zero]
    exact ⟨⟨0, fun _ ↦ le_rfl⟩, fun η hη ↦ ⟨1, one_pos, fun _ _ _ ↦ hη⟩⟩
  have huc : ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |f' s ω - f' t ω| < η := by
    simpa only [f', indicator_of_mem hω] using (hext ω hω).2
  exact ⟨exists_abs_le_of_uniformContinuous hcov huc, huc⟩

end ProbabilityTheory.IsGaussianProcess
