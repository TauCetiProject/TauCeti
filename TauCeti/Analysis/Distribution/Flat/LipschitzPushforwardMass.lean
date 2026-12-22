/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
public import TauCeti.Analysis.Distribution.Mass.Measure
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Local
import TauCeti.Analysis.Distribution.Mass.Support

/-!
# The mass of a Lipschitz pushforward as an integral

Let `T` be a normal `k`-current with compact support in an open set `Ω`, and let `f` be Lipschitz
near the support of `T`. The bound `M(f_# T) ≤ L ^ k M(T)` of
`Distribution.mass_lipschitzPushforward_le` uses one Lipschitz constant on the whole support. This
file proves the pointwise form

`M(f_# T) ≤ ∫ ρ ^ k d‖T‖`,

where `‖T‖` is the mass measure and `ρ(x)` is any bound for the Lipschitz constant of `f` near `x`.
If `f` is continuously differentiable near the support, then `ρ` can be taken to be `‖Df‖`.

The deformation theorem needs this form: the retraction onto the skeleton of a cubical grid has a
derivative which is unbounded near the dual skeleton, and only its average with respect to the mass
measure is controlled.

## Main declarations

* `Distribution.mass_comp_cutoffPullbackCLM_le_lintegral`: the bound for smooth maps.
* `Distribution.mass_lipschitzPushforward_le_lintegral`: the bound for Lipschitz maps.
* `Distribution.mass_lipschitzPushforward_le_lintegral_fderiv`: the bound for maps of class `C¹`
  near the support.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.14.
-/

public section

open Set Filter MeasureTheory TopologicalSpace TestFunction
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'} {k : ℕ}
  {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}

/-- The mass measure of a current is carried by its support. -/
private theorem ae_mem_dsupport (hT : HasLocallyFiniteMass T) :
    ∀ᵐ x : Ω ∂massMeasure T, (x : E) ∈ dsupport T :=
  ae_iff.2 (massMeasure_compl_dsupport hT)

/-- **The mass of a smooth pushforward as an integral**: if `|χ| ≤ 1` on the support of `T`, then
`M(T ∘ (χ Φ^*)) ≤ ∫ ‖DΦ‖ ^ k d‖T‖`. -/
theorem mass_comp_cutoffPullbackCLM_le_lintegral (hT : HasLocallyFiniteMass T) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ x ∈ dsupport T, |χ x| ≤ 1) {Φ : E → E'} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω} :
    mass (T ∘L (cutoffPullbackCLM χ Φ hΦ : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)) ≤
      ∫⁻ x, ‖fderiv ℝ Φ x‖ₑ ^ k ∂massMeasure T := by
  refine mass_le_iff.2 fun ω hω ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (enorm_apply_le_lintegral_massMeasure hT _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_mem_dsupport hT] with x hx
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((norm_cutoffPullbackCLM_apply_le ω (x : E)).trans ?_)
  calc |χ x| * (‖ω (Φ x)‖ * ‖fderiv ℝ Φ x‖ ^ k) ≤ 1 * (1 * ‖fderiv ℝ Φ x‖ ^ k) := by
        gcongr
        exacts [hχ x hx, hω _]
    _ = _ := by ring

variable [CompleteSpace F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {f : E → E'}
  {U : Set E} {L : ℝ≥0}

/-- **The mass of a Lipschitz pushforward as an integral**: let `f` be Lipschitz on a neighbourhood
of the support of a normal current `T` with compact support in `Ω`, and let `ρ` be such that for
every `x` in the support, every `K > ρ x` is a Lipschitz constant of `f` near `x`. Then
`M(f_# T) ≤ ∫ ρ ^ k d‖T‖`. -/
theorem mass_lipschitzPushforward_le_lintegral (hT : IsNormal T) (hKc : IsCompact (dsupport T))
    (hKΩ : dsupport T ⊆ Ω) (hf : LipschitzOnWith L f U) (hU : U ∈ 𝓝ˢ (dsupport T)) {ρ : E → ℝ≥0}
    (hρ : ∀ x ∈ dsupport T, ∀ K : ℝ≥0, ρ x < K → ∃ V ∈ 𝓝 x, LipschitzOnWith K f V) :
    mass (lipschitzPushforward T f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T := by
  borelize E'
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hKc hKΩ
  obtain ⟨g, hg, hgf, hgL, hgρ⟩ :=
    hf.exists_seq_contDiff_tendstoUniformlyOn_eventually_norm_fderiv_le hKc hU
  have hTf := hasLocallyFiniteMass_of_mass_ne_top T hT.mass_ne_top
  have hle (j : ℕ) := mass_comp_cutoffPullbackCLM_le_lintegral (Ω' := Ω') hTf (χ := χ)
    (fun x hx ↦ by simp [hχ.self_of_nhdsSet x hx]) (hΦ := (hg j).contDiffOn)
  calc mass (lipschitzPushforward T f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      ≤ liminf (fun j ↦ mass (T ∘L (cutoffPullbackCLM χ (g j) (hg j).contDiffOn :
          𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] _))) atTop :=
        mass_le_liminf (fs := fun j ↦ ⇑(T ∘L (cutoffPullbackCLM χ (g j) (hg j).contDiffOn :
          𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)))
          (tendsto_lipschitzPushforward hT hχ (fun j ↦ (hg j).contDiffOn) hgf hgL)
    _ ≤ limsup (fun j ↦ ∫⁻ x, ‖fderiv ℝ (g j) x‖ₑ ^ k ∂massMeasure T) atTop :=
        (liminf_le_liminf (.of_forall hle)).trans liminf_le_limsup
    _ ≤ ∫⁻ x, limsup (fun j ↦ ‖fderiv ℝ (g j) (x : E)‖ₑ ^ k) atTop ∂massMeasure T := by
        refine limsup_lintegral_le (fun _ ↦ (L : ℝ≥0∞) ^ k) (fun j ↦ ?_) (fun j ↦ ?_) ?_
        · exact ((measurable_fderiv ℝ (g j)).eNorm.pow_const k).comp measurable_subtypeVal
        · filter_upwards [ae_mem_dsupport hTf] with x hx
          gcongr
          exact eNorm_le_coe.2 (hgL j x hx)
        · rw [lintegral_const, massMeasure_univ hTf]
          exact ENNReal.mul_ne_top (by simp) hT.mass_ne_top
    _ ≤ ∫⁻ x, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_dsupport hTf] with x hx
        refine ge_of_tendsto (((ENNReal.continuous_pow k).comp
          ENNReal.continuous_coe).continuousWithinAt (s := Ioi (ρ x)) (x := ρ x)) ?_
        filter_upwards [self_mem_nhdsWithin] with K hK
        obtain ⟨V, hV, hKV⟩ := hρ x hx K hK
        refine limsup_le_of_le (h := (hgρ x hx K V hV hKV).mono fun j hj ↦ ?_)
        rw [Function.comp_apply]
        gcongr
        exact eNorm_le_coe.2 hj

/-- **The mass of a `C¹` pushforward as an integral**: if `f` is of class `C¹` at every point of the
support of a normal current `T` with compact support in `Ω`, and Lipschitz on a neighbourhood of the
support, then `M(f_# T) ≤ ∫ ‖Df‖ ^ k d‖T‖`. -/
theorem mass_lipschitzPushforward_le_lintegral_fderiv (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hKΩ : dsupport T ⊆ Ω) (hf : LipschitzOnWith L f U)
    (hU : U ∈ 𝓝ˢ (dsupport T)) (hf' : ∀ x ∈ dsupport T, ContDiffAt ℝ 1 f x) :
    mass (lipschitzPushforward T f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ k ∂massMeasure T :=
  mass_lipschitzPushforward_le_lintegral hT hKc hKΩ hf hU (ρ := fun x ↦ ‖fderiv ℝ f x‖₊)
    fun x hx K hK ↦ (hf' x hx).exists_lipschitzOnWith_of_nnNorm_lt K hK

end Distribution
