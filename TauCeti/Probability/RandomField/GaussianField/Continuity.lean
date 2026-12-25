/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomField.MetricEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.GaussianField.Dudley

/-!
# Continuity of Gaussian fields from a finite entropy integral

Let `f : T → Ω → ℝ` be a Gaussian field with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}`, covering numbers `N(ε)` and entropy integral
`J(δ) = ∫_0^δ (log N(ε))^{1/2} dε`. If `J(diam T / 2) < ∞`, then `f` has a modification whose
paths are bounded and uniformly continuous for `d`. No topology, separability or compactness of
`T` is assumed, and the field need not be centred. This is the continuity half of Dudley's theory:
the moduli of continuity that Dudley's bound controls in mean become, almost surely, moduli of
continuity of the paths. The logarithmic modulus criterion for the continuity of Gaussian fields
on compact subsets of `ℝⁿ` follows from it, by an entropy estimate.

## Main results

* `TauCeti.exists_continuous_modification_of_hasSubgaussianMGF`: a process `X` whose increments
  are sub-Gaussian with variance proxy `d(s, t)²` has a modification whose paths are bounded and
  uniformly continuous for `d`, if `J(diam T / 2) < ∞`.
* `ProbabilityTheory.IsGaussianProcess.exists_continuous_modification_of_entropyIntegral`:
  **continuity from finite entropy**, the same for a Gaussian field, whose mean need not be
  constant.

## Implementation notes

The finite entropy integral makes `T` totally bounded for `d`, so it has a countable `d`-dense
subset `S`. Over `S`, Dudley's bound holds by monotone convergence
(`TauCeti.lintegral_iSup_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF`), and `J(δ) → 0` as
`δ → 0`; hence almost every path is uniformly continuous on `S`. Such a path extends
uniformly continuously to `T` (`Dense.extend`), and is bounded since `T` is totally bounded. The
extension at `t` is the almost sure limit of the values at points of `S` tending to `t`, which also
tend to `X t` in `L¹`; both are limits in measure, so they agree almost surely. For a Gaussian field
with a nonconstant mean `m`, the theorem is applied to the centred field `f − m`, whose increments
are sub-Gaussian with variance proxy `Var(f s − f t) ≤ d(s, t)²`, and `m` is added back: it is
`1`-Lipschitz for `d`, and bounded since the diameter is finite.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.3.5,
  (1.3.9), p. 15, for a centred field, a `d`-compact `T` and a separable version.
* R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*, J. Funct. Anal. 1 (1967), 290–330.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f X : T → Ω → ℝ}

/-- Almost every path of a process with measurable values and sub-Gaussian increments is
uniformly continuous on a countable set, for the canonical pseudometric, as soon as the entropy
integral tends to `0` at `0`; the exceptional set is contained in a measurable null set. -/
private theorem exists_measurableSet_uniformContinuous [IsProbabilityMeasure P]
    (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    (hXm : ∀ t, Measurable (X t)) (hJ : Tendsto (entropyIntegral f P) (𝓝 0) (𝓝 0)) {S : Set T}
    (hS : S.Countable) :
    letI := hf.canonicalPseudoMetricSpace
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∀ ω ∈ G, UniformContinuous fun s : S ↦ X s ω := by
  let := hf.canonicalPseudoMetricSpace
  -- `M n` is the modulus of continuity on `S` at scale `1 / (n + 1)`.
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ s ∈ S, ⨆ t ∈ S,
    ⨆ (_ : canonicalDist f P s t ≤ 1 / (n + 1)), ENNReal.ofReal |X t ω - X s ω|
  have hM (n : ℕ) : Measurable (M n) :=
    Measurable.biSup _ hS fun s _ ↦ Measurable.biSup _ hS fun t _ ↦
      Measurable.iSup_Prop _ (by have := hXm t; have := hXm s; fun_prop)
  refine ⟨{ω | ⨅ n, M n ω = 0}, measurableSet_eq_fun (Measurable.iInf hM) measurable_const, ?_,
    fun ω hω ↦ Metric.uniformContinuous_iff.mpr fun η hη ↦ ?_⟩
  · -- `E inf_n M n ≤ 30 J(1 / (n + 1)) → 0`.
    have hδ : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := ENNReal.Tendsto.const_mul (hJ.comp hδ) (Or.inr (ENNReal.ofNat_ne_top (n := 30)))
    rw [mul_zero] at hlim
    have hint : ∫⁻ ω, ⨅ n, M n ω ∂P = 0 :=
      le_antisymm (ge_of_tendsto' hlim fun n ↦ (lintegral_mono fun ω ↦ iInf_le _ n).trans
        (lintegral_iSup_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF hf hX hS _)) zero_le
    filter_upwards [(lintegral_eq_zero_iff (Measurable.iInf hM)).mp hint] with ω hω
    exact hω
  · obtain ⟨n, hn⟩ := iInf_lt_iff.mp
      ((show ⨅ n, M n ω = 0 from hω).trans_lt (ENNReal.ofReal_pos.mpr hη))
    refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, fun {a b} hab ↦ ?_⟩
    have hab' : canonicalDist f P a b ≤ 1 / (n + 1) := by
      rw [← hf.dist_eq_canonicalDist, ← Subtype.dist_eq]
      exact hab.le
    have hle : ENNReal.ofReal |X b ω - X a ω| ≤ M n ω :=
      le_iSup₂_of_le (a : T) a.property <| le_iSup₂_of_le (b : T) b.property <|
        le_iSup_of_le hab' le_rfl
    rw [Real.dist_eq, abs_sub_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mp (hle.trans_lt hn)

/-- If `Z n → W` almost surely and `Z n` is almost surely `X (τ n)`, where `τ n → t` for the
canonical pseudometric, then `W = X t` almost surely: `X (τ n) → X t` in `L¹`, since
`E |X (τ n) − X t| ≤ (2 d(τ n, t)²)^{1/2}`, so both are limits in measure of the same sequence. -/
private theorem ae_eq_of_tendsto_canonicalDist [IsProbabilityMeasure P]
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {Z : ℕ → Ω → ℝ} {W : Ω → ℝ} {τ : ℕ → T} {t : T} (hZm : ∀ n, AEStronglyMeasurable (Z n) P)
    (hZ : ∀ n, Z n =ᵐ[P] X (τ n)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (W ω)))
    (hτ : Tendsto (fun n ↦ canonicalDist f P (τ n) t) atTop (𝓝 0)) :
    W =ᵐ[P] X t := by
  have hup : Tendsto (fun n ↦ ENNReal.ofReal √(2 * canonicalDist f P (τ n) t ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((hτ.pow 2).const_mul 2).sqrt)
  have h : TendstoInMeasure P (fun n ↦ X (τ n)) atTop (X t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ zero_le) fun n ↦ ?_
    have hint : Integrable (X (τ n) - X t) P := (hX (τ n) t).integrable
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Real.coe_toNNReal _ (sq_nonneg _)] using (hX (τ n) t).integral_abs_le
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hZm hlim)
    (h.congr_left fun n ↦ (hZ n).symm)

/-- **Continuity from finite entropy, for sub-Gaussian increments.** Let `X` be a process whose
values are almost everywhere measurable and whose increments `X s − X t` are sub-Gaussian with
variance proxy `d(s, t)²`, for the canonical pseudometric `d` of a second-order field `f`. If the
entropy integral `∫_0^{diam T / 2} H(ε)^{1/2} dε` of `f` is finite, then `X` has a modification
`X'` with measurable values whose paths are all bounded and uniformly continuous for `d`. -/
theorem exists_continuous_modification_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    (hXm : ∀ t, AEMeasurable (X t) P) (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    ∃ X' : T → Ω → ℝ, (∀ t, Measurable (X' t)) ∧ (∀ t, X' t =ᵐ[P] X t) ∧
      ∀ ω, (∃ M, ∀ t, |X' t ω| ≤ M) ∧
        ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |X' s ω - X' t ω| < η := by
  classical
  let := hf.canonicalPseudoMetricSpace
  have hTB := hf.totallyBounded_of_entropyIntegral_lt_top hH
  -- A countable dense set of indices.
  obtain ⟨S, hSc, hSd⟩ := hTB.isSeparable
  have hS : Dense S := fun t ↦ hSd (mem_univ t)
  -- Measurable versions of the values.
  set Y : T → Ω → ℝ := fun t ↦ (hXm t).mk
  have hYm (t : T) : Measurable (Y t) := (hXm t).measurable_mk
  have hYX (t : T) : Y t =ᵐ[P] X t := (hXm t).ae_eq_mk.symm
  have hY (s t : T) : HasSubgaussianMGF (fun ω ↦ Y s ω - Y t ω)
      (canonicalDist f P s t ^ 2).toNNReal P :=
    (hX s t).congr (by filter_upwards [hYX s, hYX t] with ω h₁ h₂ using by rw [h₁, h₂])
  obtain ⟨G, hGm, hG, huc⟩ := exists_measurableSet_uniformContinuous hf hY hYm
    (tendsto_entropyIntegral_nhds_zero_of_lt_top hH) hSc
  -- On `G`, extend the path from `S` to `T`; off `G`, take the zero path.
  set X' : T → Ω → ℝ := fun t ω ↦ if ω ∈ G then hS.extend (fun s : S ↦ Y s ω) t else 0
  have hext (ω : Ω) (hω : ω ∈ G) : UniformContinuous (hS.extend fun s : S ↦ Y s ω) :=
    uniformContinuous_uniformly_extend (isUniformInducing_val S) hS.denseRange_subtypeVal (huc ω hω)
  -- `X' t` is the limit of the values at points `σ n t ∈ S` tending to `t`.
  choose σ hσS hσ using fun (n : ℕ) (t : T) ↦ hS.exists_dist_lt t (Nat.one_div_pos_of_nat (n := n))
  have hσd (n : ℕ) (t : T) : canonicalDist f P (σ n t) t < 1 / (n + 1) :=
    (canonicalDist_comm ..).trans_lt <| (hf.dist_eq_canonicalDist ..).symm.trans_lt (hσ n t)
  have hσt (t : T) : Tendsto (fun n ↦ canonicalDist f P (σ n t) t) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ canonicalDist_nonneg ..) (fun n ↦ (hσd n t).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (t : T) (ω : Ω) :
      Tendsto (fun n ↦ if ω ∈ G then Y (σ n t) ω else 0) atTop (𝓝 (X' t ω)) := by
    by_cases hω : ω ∈ G
    · simp only [hω, ite_true, X']
      refine (((hext ω hω).continuous.tendsto t).comp
        (tendsto_iff_dist_tendsto_zero.mpr
          ((hσt t).congr fun n ↦ (hf.dist_eq_canonicalDist (σ n t) t).symm))).congr fun n ↦ ?_
      exact hS.extend_eq (huc ω hω).continuous ⟨σ n t, hσS n t⟩
    · simp [hω, X']
  have hZm (n : ℕ) (t : T) : Measurable fun ω ↦ if ω ∈ G then Y (σ n t) ω else 0 :=
    Measurable.ite hGm (hYm _) measurable_const
  refine ⟨X', fun t ↦ measurable_of_tendsto_metrizable (hZm · t) (tendsto_pi_nhds.mpr (hlim t)),
    fun t ↦ ?_, fun ω ↦ ?_⟩
  · exact ae_eq_of_tendsto_canonicalDist hX (fun n ↦ (hZm n t).aestronglyMeasurable)
      (fun n ↦ by filter_upwards [hG, hYX (σ n t)] with ω hω h using by simp [hω, h])
      (.of_forall (hlim t)) (hσt t)
  · by_cases hω : ω ∈ G
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hTB.image (hext ω hω)).isBounded
      refine ⟨⟨C, fun t ↦ ?_⟩, fun η hη ↦ ?_⟩
      · simpa [X', hω] using hC _ (mem_image_of_mem _ (mem_univ t))
      · obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (hext ω hω) η hη
        exact ⟨δ, hδ, fun s t hst ↦ by
          simpa [X', hω, Real.dist_eq] using h ((hf.dist_eq_canonicalDist s t).trans_lt hst)⟩
    · exact ⟨⟨0, fun t ↦ by simp [X', hω]⟩, fun η hη ↦ ⟨1, one_pos, fun s t _ ↦ by simpa [X', hω]⟩⟩

end TauCeti

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- **Continuity from finite entropy.** A Gaussian field `f` whose entropy integral
`∫_0^{diam T / 2} H(ε)^{1/2} dε` is finite has a modification `f'` with measurable values whose
paths are all bounded and uniformly continuous for the canonical pseudometric `d` of `f`. The
field need not be centred. -/
theorem exists_continuous_modification_of_entropyIntegral (hf : IsGaussianProcess f P)
    (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    ∃ f' : T → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, (∃ M, ∀ t, |f' t ω| ≤ M) ∧
        ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |f' s ω - f' t ω| < η := by
  have := hf.isProbabilityMeasure
  have hf₂ := hf.isSecondOrderField
  -- Apply the sub-Gaussian theorem to the centred field `f − m`, then add the mean `m` back.
  set m : T → ℝ := fun t ↦ P[f t]
  obtain ⟨X', hX'm, hX'X, hX'⟩ := exists_continuous_modification_of_hasSubgaussianMGF hf₂
    (X := fun t ω ↦ f t ω - m t) (hf.hasSubgaussianMGF_sub_integral_sub)
    (fun t ↦ (hf.aemeasurable t).sub_const _) hH
  refine ⟨fun t ω ↦ X' t ω + m t, fun t ↦ (hX'm t).add_const _, fun t ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [hX'X t] with ω hω
    simp [hω]
  obtain ⟨⟨M, hM⟩, hmod⟩ := hX' ω
  refine ⟨?_, fun η hη ↦ ?_⟩
  · -- The mean is bounded: `|m t − m t₀| ≤ d(t, t₀) ≤ diam T < ∞`.
    rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
    · exact ⟨0, isEmptyElim⟩
    have hD := hf₂.canonicalDiam_lt_top_of_entropyIntegral_lt_top hH
    refine ⟨M + |m t₀| + (canonicalDiam f P).toReal, fun t ↦ ?_⟩
    have h₁ := hf₂.abs_integral_sub_integral_le_canonicalDist t t₀
    have h₂ : canonicalDist f P t t₀ ≤ (canonicalDiam f P).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hD.ne).mp (ofReal_canonicalDist_le_canonicalDiam t t₀)
    have h₃ := abs_sub_abs_le_abs_sub (m t) (m t₀)
    have h₄ := abs_add_le (X' t ω) (m t)
    linarith [hM t]
  · -- The mean is `1`-Lipschitz for `d`.
    obtain ⟨δ, hδ, h⟩ := hmod (η / 2) (half_pos hη)
    refine ⟨min δ (η / 2), lt_min hδ (half_pos hη), fun s t hst ↦ ?_⟩
    have h₁ := h s t (hst.trans_le (min_le_left _ _))
    have h₂ := (hf₂.abs_integral_sub_integral_le_canonicalDist s t).trans_lt
      (hst.trans_le (min_le_right _ _))
    have h₃ := abs_add_le (X' s ω - X' t ω) (m s - m t)
    rw [show X' s ω - X' t ω + (m s - m t) = X' s ω + m s - (X' t ω + m t) by ring] at h₃
    linarith

end ProbabilityTheory.IsGaussianProcess
