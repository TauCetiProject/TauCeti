/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Compositions of operator fields in `Lᵖ`

Over a nontrivially normed field `𝕜`, for fields of continuous linear maps `A : X → F →L[𝕜] G` and
`B : X → E →L[𝕜] F`, the pointwise composition satisfies the Hölder bound
`‖A ∘ B‖_p ≤ ‖A‖_∞ ‖B‖_p` (`TauCeti.eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm`). Consequently,
if `A_j → A` in `L^∞` with `A ∈ L^∞` and `B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then
`A_j ∘ B_j → A ∘ B` in `Lᵖ` (`TauCeti.tendsto_eLpNorm_clm_comp_sub_clm_comp`), by
`A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`.
This holds for every exponent `p`, including `p = ∞`.

A finite sum `x ↦ ∑ j, Ψ j ∘ H j x` of compositions of fields `H j ∈ Lᵖ` with fixed operators
`Ψ j` lies in `Lᵖ` (`TauCeti.memLp_sum_clm_comp`). For doubly nested operator spaces such as
`E →L[𝕜] E →L[𝕜] F`, instance search does not reach `memLp_finsetSum`, so the norm is dominated by
the real sum `∑ j, ‖Ψ j‖ ‖H j x‖` instead.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 X ι E F G : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X] {ν : Measure X}
  {l : Filter ι} {p : ℝ≥0∞} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Hölder bound for compositions of operator fields.** `‖A ∘ B‖_p ≤ ‖A‖_∞ ‖B‖_p`. -/
theorem eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm {A : X → F →L[𝕜] G} {B : X → E →L[𝕜] F}
    (hA : AEStronglyMeasurable A ν) :
    eLpNorm (fun x ↦ (A x).comp (B x)) p ν ≤ eLpNorm A ∞ ν * eLpNorm B p ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_top_mul_eLpNorm p (fun (a : F →L[𝕜] G) (b : E →L[𝕜] F) ↦ a.comp b) 1
      (ContinuousLinearMap.compL 𝕜 E F G).continuous₂ hA
      (Eventually.of_forall fun x ↦ by simpa using (A x).opNNNorm_comp_le (B x))

/-- **Products of operator fields converge in `Lᵖ`.** If `A_j → A` in `L^∞` with `A ∈ L^∞`, and
`B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`. -/
theorem tendsto_eLpNorm_clm_comp_sub_clm_comp {A : ι → X → F →L[𝕜] G} {A₀ : X → F →L[𝕜] G}
    {B : ι → X → E →L[𝕜] F} {B₀ : X → E →L[𝕜] F}
    (hA : ∀ᶠ j in l, AEStronglyMeasurable (A j) ν) (hA₀ : AEStronglyMeasurable A₀ ν)
    (hAA : Tendsto (fun j ↦ eLpNorm (A j - A₀) ∞ ν) l (𝓝 0)) (hA₀t : eLpNorm A₀ ∞ ν ≠ ∞)
    (hBB : Tendsto (fun j ↦ eLpNorm (B j - B₀) p ν) l (𝓝 0)) (hB₀t : eLpNorm B₀ p ν ≠ ∞) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) p ν) l
      (𝓝 0) := by
  -- `A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`.
  have hsplit (j : ι) : (fun x ↦ (A j x).comp (B j x) - (A₀ x).comp (B₀ x)) =
      (fun x ↦ (A j x).comp ((B j - B₀) x)) + fun x ↦ ((A j - A₀) x).comp (B₀ x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
    abel
  -- The first term: `‖A_j‖_∞ ≤ ‖A_j - A‖_∞ + ‖A‖_∞` stays bounded.
  have h₁ : Tendsto (fun j ↦ (eLpNorm (A j - A₀) ∞ ν + eLpNorm A₀ ∞ ν) *
      eLpNorm (B j - B₀) p ν) l (𝓝 0) := by
    have h := ENNReal.Tendsto.mul (hAA.add_const (eLpNorm A₀ ∞ ν)) (Or.inr ENNReal.zero_ne_top)
      hBB (Or.inr (by simpa using hA₀t))
    simpa using h
  -- The second term: `‖(A_j - A) B‖_p ≤ ‖A_j - A‖_∞ ‖B‖_p`.
  have h₂ : Tendsto (fun j ↦ eLpNorm (A j - A₀) ∞ ν * eLpNorm B₀ p ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hAA (Or.inr hB₀t)
  have h₃ := ENNReal.Tendsto.const_mul (h₁.add h₂) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hA] with j hAj
  have hAj' : AEStronglyMeasurable (A j - A₀) ν := hAj.sub hA₀
  rw [hsplit j]
  refine (eLpNorm_add_le' (μ := ν) (f := fun x ↦ (A j x).comp ((B j - B₀) x))
    (g := fun x ↦ ((A j - A₀) x).comp (B₀ x)) p).trans ?_
  have hAjb : eLpNorm (A j) ∞ ν ≤ eLpNorm (A j - A₀) ∞ ν + eLpNorm A₀ ∞ ν := by
    have h := eLpNorm_add_le (f := A j - A₀) (g := A₀) (μ := ν) (p := ∞) le_top
    rwa [sub_add_cancel] at h
  have h₁ := (eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm hAj (B := B j - B₀) (p := p)).trans
    (mul_le_mul_of_nonneg_right hAjb zero_le)
  have h₂ := eLpNorm_clm_comp_le_eLpNorm_top_mul_eLpNorm hAj' (B := B₀) (p := p)
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le

/-- A finite sum `x ↦ ∑ j, Ψ j ∘ H j x` of compositions of fields `H j ∈ Lᵖ` with fixed operators
`Ψ j` lies in `Lᵖ`. -/
theorem memLp_sum_clm_comp {κ : Type*} [Fintype κ] {Ψ : κ → F →L[𝕜] G} {H : κ → X → E →L[𝕜] F}
    (hH : ∀ j, MemLp (H j) p ν) : MemLp (fun x ↦ ∑ j, (Ψ j).comp (H j x)) p ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ j, (Ψ j).comp (H j x)) ν :=
    Finset.aestronglyMeasurable_fun_sum (f := fun j x ↦ (Ψ j).comp (H j x)) _ fun j _ ↦
      (continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable
        (hH j).aestronglyMeasurable
  refine MemLp.of_le (f := fun x ↦ ∑ j, (Ψ j).comp (H j x))
    (g := fun x ↦ ∑ j, ‖Ψ j‖ * ‖H j x‖) (memLp_finsetSum _ fun j _ ↦ (hH j).norm.const_mul _)
    hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (Ψ j).opNorm_comp_le (H j x)).trans (le_abs_self _))

end TauCeti
