/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Grand
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Convergence
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lower semicontinuity of the nontangential smooth and the grand maximal function

The nontangential smooth maximal function `M^*_{α, φ} f` and the grand maximal function `𝓜_N f` are
suprema over open cones, so they are lower semicontinuous in the point for every function `f`,
without any integrability. For an additive Haar measure on a finite-dimensional real space they are
also lower semicontinuous in `f` under `L¹` convergence, at every point and after integration.

## Main results

* `TauCeti.lowerSemicontinuous_nontangentialSmoothMaximalFunction` and
  `TauCeti.lowerSemicontinuous_grandMaximalFunction`: lower semicontinuity in the point, with
  measurability as `TauCeti.measurable_nontangentialSmoothMaximalFunction` and
  `TauCeti.measurable_grandMaximalFunction`.
* `MeasureTheory.MemLp.nontangentialSmoothMaximalFunction_le_liminf` and
  `TauCeti.grandMaximalFunction_le_liminf`: the maximal function of `g` is at most the lower limit
  of those of the `f i` at every point, if `∫⁻ ‖f i - g‖ₑ → 0`.
* `MeasureTheory.MemLp.lintegral_nontangentialSmoothMaximalFunction_le_liminf` and
  `TauCeti.lintegral_grandMaximalFunction_le_liminf`: the same for the integrals.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module Filter ContinuousLinearMap
open scoped ENNReal Convolution Topology SchwartzMap

namespace TauCeti

section Point

section Nontangential

variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The nontangential smooth maximal function `M^*_{α, φ} f` is lower semicontinuous, for every
measure, every aperture and all functions `φ` and `f`. -/
theorem lowerSemicontinuous_nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : E → 𝕜)
    (f : E → F) : LowerSemicontinuous (nontangentialSmoothMaximalFunction μ α φ f) := by
  intro x a ha
  obtain ⟨t, ht, y, hy, hay⟩ := lt_nontangentialSmoothMaximalFunction_iff.1 ha
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hy)] with z hz
  exact hay.trans_le (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht
    (Metric.mem_ball'.1 hz))

/-- The nontangential smooth maximal function `M^*_{α, φ} f` is measurable, for every measure on a
σ-algebra containing the open sets, every aperture and all functions `φ` and `f`. -/
@[fun_prop]
theorem measurable_nontangentialSmoothMaximalFunction [OpensMeasurableSpace E] (μ : Measure E)
    (α : ℝ) (φ : E → 𝕜) (f : E → F) :
    Measurable (nontangentialSmoothMaximalFunction μ α φ f) :=
  (lowerSemicontinuous_nontangentialSmoothMaximalFunction μ α φ f).measurable

end Nontangential

section Grand

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 F]

/-- The grand maximal function `𝓜_N f` is lower semicontinuous, for every measure and every
function `f`. -/
theorem lowerSemicontinuous_grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → F) :
    LowerSemicontinuous (grandMaximalFunction 𝕜 μ N f) := by
  rw [funext (grandMaximalFunction_def 𝕜 μ N f)]
  exact lowerSemicontinuous_biSup fun φ _ =>
    lowerSemicontinuous_nontangentialSmoothMaximalFunction μ 1 φ f

/-- The grand maximal function `𝓜_N f` is measurable, for every measure on a σ-algebra containing
the open sets and every function `f`. -/
@[fun_prop]
theorem measurable_grandMaximalFunction [OpensMeasurableSpace E] (μ : Measure E) (N : ℕ)
    (f : E → F) : Measurable (grandMaximalFunction 𝕜 μ N f) :=
  (lowerSemicontinuous_grandMaximalFunction 𝕜 μ N f).measurable

end Grand

end Point

section Function

variable {E 𝕜 F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] {φ : E → 𝕜} {l : Filter ι} {f : ι → E → F} {g : E → F}

/-- **Pointwise lower semicontinuity in the function of the nontangential smooth maximal
function.** Let `μ` be an additive Haar measure and `φ` essentially bounded. If
`∫⁻ ‖f i - g‖ₑ → 0`, where `g` and eventually all `f i` are a.e. strongly measurable, then
`M^*_{α, φ} g x ≤ liminf M^*_{α, φ} (f i) x` for every `x`. -/
theorem _root_.MeasureTheory.MemLp.nontangentialSmoothMaximalFunction_le_liminf
    (hφ : MemLp φ ∞ μ) (α : ℝ) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ) (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0))
    (x : E) :
    nontangentialSmoothMaximalFunction μ α φ g x ≤
      liminf (fun i ↦ nontangentialSmoothMaximalFunction μ α φ (f i) x) l := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨t, ht, y, hy, hay⟩ := lt_nontangentialSmoothMaximalFunction_iff.1 ha
  have h := ((tendstoUniformly_convolution_right_of_tendsto_lintegral (lsmul 𝕜 𝕜)
    (hφ.aestronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul t)
    (ae_norm_inv_pow_finrank_smul_comp_inv_smul_le (ae_le_lpNorm_exponent_top hφ) t)
    hf hg hfg).tendsto_at y).eNorm
  exact le_liminf_of_le (by isBoundedDefault) ((h.eventually (lt_mem_nhds hay)).mono fun i hi ↦
    hi.le.trans (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ (f i) ht hy))

variable (𝕜) in
/-- **Pointwise lower semicontinuity in the function of the grand maximal function.** Let `μ` be an
additive Haar measure. If `∫⁻ ‖f i - g‖ₑ → 0`, where `g` and eventually all `f i` are a.e. strongly
measurable, then `𝓜_N g x ≤ liminf 𝓜_N (f i) x` for every `x`. -/
theorem grandMaximalFunction_le_liminf (N : ℕ) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ) (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0))
    (x : E) :
    grandMaximalFunction 𝕜 μ N g x ≤ liminf (fun i ↦ grandMaximalFunction 𝕜 μ N (f i) x) l :=
  (grandMaximalFunction_le_iff 𝕜).2 fun φ hφ ↦
    ((φ.memLp_top μ).nontangentialSmoothMaximalFunction_le_liminf 1 hf hg hfg x).trans
      (liminf_le_liminf (.of_forall fun i ↦
        nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hφ (f i) x))

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E]
  [NormedSpace ℝ F] in
/-- Fatou's lemma along an arbitrary filter, for an operator `T` with measurable values that is
pointwise lower semicontinuous at `g` along `f` under `L¹` convergence. -/
private theorem lintegral_le_liminf_of_forall_le_liminf {T : (E → F) → E → ℝ≥0∞}
    (hT : ∀ h, Measurable (T h)) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0))
    (hle : ∀ l' : Filter ι, (∀ᶠ i in l', AEStronglyMeasurable (f i) μ) →
      Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l' (𝓝 0) →
        ∀ x, T g x ≤ liminf (fun i ↦ T (f i) x) l') :
    ∫⁻ x, T g x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, T (f i) x ∂μ) l := by
  -- Fatou's lemma needs a countably generated filter: pass from `l` to the larger filter `l'`.
  let l' := comap (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) (𝓝 0) ⊓ 𝓟 {i | AEStronglyMeasurable (f i) μ}
  have hl : l ≤ l' := le_inf hfg.le_comap (le_principal_iff.2 hf)
  calc ∫⁻ x, T g x ∂μ
      ≤ ∫⁻ x, liminf (fun i ↦ T (f i) x) l' ∂μ :=
        lintegral_mono (hle l' (mem_inf_of_right (mem_principal_self _))
          (tendsto_comap.mono_left inf_le_left))
    _ ≤ liminf (fun i ↦ ∫⁻ x, T (f i) x ∂μ) l' := lintegral_liminf_le fun i ↦ hT (f i)
    _ ≤ liminf (fun i ↦ ∫⁻ x, T (f i) x ∂μ) l := liminf_le_liminf_of_le hl

/-- **Fatou's lemma for the nontangential smooth maximal function.** Let `μ` be an additive Haar
measure and `φ` essentially bounded. If `∫⁻ ‖f i - g‖ₑ → 0` along any filter, where `g` and
eventually all `f i` are a.e. strongly measurable, then
`∫⁻ M^*_{α, φ} g ≤ liminf ∫⁻ M^*_{α, φ} (f i)`. -/
theorem _root_.MeasureTheory.MemLp.lintegral_nontangentialSmoothMaximalFunction_le_liminf
    (hφ : MemLp φ ∞ μ) (α : ℝ) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ) (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) :
    ∫⁻ x, nontangentialSmoothMaximalFunction μ α φ g x ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, nontangentialSmoothMaximalFunction μ α φ (f i) x ∂μ) l :=
  lintegral_le_liminf_of_forall_le_liminf
    (measurable_nontangentialSmoothMaximalFunction μ α φ) hf hfg
    fun _ hf' hfg' ↦ hφ.nontangentialSmoothMaximalFunction_le_liminf α hf' hg hfg'

variable (𝕜) in
/-- **Fatou's lemma for the grand maximal function.** Let `μ` be an additive Haar measure. If
`∫⁻ ‖f i - g‖ₑ → 0` along any filter, where `g` and eventually all `f i` are a.e. strongly
measurable, then `∫⁻ 𝓜_N g ≤ liminf ∫⁻ 𝓜_N (f i)`. -/
theorem lintegral_grandMaximalFunction_le_liminf (N : ℕ)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) :
    ∫⁻ x, grandMaximalFunction 𝕜 μ N g x ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, grandMaximalFunction 𝕜 μ N (f i) x ∂μ) l :=
  lintegral_le_liminf_of_forall_le_liminf (measurable_grandMaximalFunction 𝕜 μ N) hf hfg
    fun _ hf' hfg' ↦ grandMaximalFunction_le_liminf 𝕜 N hf' hg hfg'

end Function

end TauCeti
