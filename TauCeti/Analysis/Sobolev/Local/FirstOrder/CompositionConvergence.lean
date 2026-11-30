/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Local convergence of compositions with `C¹` maps

Let `u_j → u` be continuous maps on a compact set `K`, converging uniformly on `K`, with
derivatives `Du_j → Du` in `Lᵖ(K)` and `Du ∈ Lᵖ(K)`, and let `g` be `C¹` on an open set `W`
containing `u(K)`. Then `g ∘ u_j → g ∘ u` uniformly on `K`
(`TauCeti.tendstoUniformlyOn_comp_of_contDiffOn`), and the derivatives given by the chain rule
converge in `Lᵖ(K)`: `Dg(u_j) ∘ Du_j → Dg(u) ∘ Du`
(`TauCeti.tendsto_eLpNorm_fderiv_comp_sub_of_tendstoUniformlyOn`). For continuous members of
`W^{1,p}_loc(Ω; F)` these are the weak derivatives of the compositions, by
`TauCeti.HasWeakFDerivOn.contDiffOn_comp`, so composition with a `C¹` map is continuous for local
uniform and `W^{1,p}_loc` convergence of continuous maps. No uniform continuity of `Dg` on bounded
subsets of `F` is needed: `u(K)` is compact, `Dg` is continuous near it, and eventually every
`u_j(K)` lies in `W`. The statement holds for every exponent `p`, including `p = ∞`.

The measure-theoretic step is `TauCeti.tendsto_eLpNorm_comp_sub_comp`: if `A_j → A` in `L^∞` with
`A ∈ L^∞` and `B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`, by
`A_j B_j - A B = A_j (B_j - B) + (A_j - A) B`. Uniform convergence on `K` is convergence in
`L^∞(K)` (`TauCeti.tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn`).

## Main results

* `TauCeti.tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn`: uniform convergence on a set gives
  convergence in `L^∞` of the restricted measure.
* `TauCeti.tendsto_eLpNorm_comp_sub_comp`: products of operator fields converge in `Lᵖ`.
* `TauCeti.tendstoUniformlyOn_comp_of_contDiffOn`,
  `TauCeti.tendsto_eLpNorm_fderiv_comp_sub_of_tendstoUniformlyOn`: convergence of compositions
  with a `C¹` map and of their chain-rule derivatives.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section Measure

variable {X ι : Type*} [MeasurableSpace X] {ν : Measure X} {l : Filter ι} {p : ℝ≥0∞}

/-- Uniform convergence on a measurable set `K` gives convergence in `L^∞(μ|_K)`. -/
theorem tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn {G : Type*} [NormedAddCommGroup G]
    {f : ι → X → G} {f₀ : X → G} {K : Set X} (hK : MeasurableSet K)
    (hf : ∀ᶠ j in l, AEStronglyMeasurable (f j) (ν.restrict K))
    (hf₀ : AEStronglyMeasurable f₀ (ν.restrict K)) (h : TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun j ↦ eLpNorm (f j - f₀) ∞ (ν.restrict K)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact Eventually.of_forall fun _ ↦ le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h _ hεr, hf] with j hj hfj
  rw [eLpNorm_exponent_top (hfj.sub hf₀), ← ENNReal.ofReal_toReal hεt]
  refine eLpNormEssSup_le_of_ae_bound ((ae_restrict_iff' hK).2 (Eventually.of_forall
    fun x hx ↦ ?_))
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hj x hx).le

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `‖A ∘ B‖ ≤ ‖A‖ ‖B‖`, in the form used by the Hölder estimates with `L^∞`. -/
private theorem nnnorm_comp_le (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    ‖A.comp B‖₊ ≤ 1 * ‖A‖₊ * ‖B‖₊ := by
  rw [one_mul]
  exact ContinuousLinearMap.opNNNorm_comp_le A B

/-- `‖A ∘ B‖_p ≤ ‖A‖_∞ ‖B‖_p` for operator fields. -/
private theorem eLpNorm_comp_le {A : X → F →L[ℝ] G} {B : X → E →L[ℝ] F}
    (hA : AEStronglyMeasurable A ν) :
    eLpNorm (fun x ↦ (A x).comp (B x)) p ν ≤ eLpNorm A ∞ ν * eLpNorm B p ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_top_mul_eLpNorm p (fun (a : F →L[ℝ] G) (b : E →L[ℝ] F) ↦ a.comp b) 1
      (ContinuousLinearMap.compL ℝ E F G).continuous₂ hA
      (Eventually.of_forall fun x ↦ nnnorm_comp_le (A x) (B x))

/-- **Products of operator fields converge in `Lᵖ`.** If `A_j → A` in `L^∞` with `A ∈ L^∞`, and
`B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`. -/
theorem tendsto_eLpNorm_comp_sub_comp {A : ι → X → F →L[ℝ] G} {A₀ : X → F →L[ℝ] G}
    {B : ι → X → E →L[ℝ] F} {B₀ : X → E →L[ℝ] F}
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
  have h₁ := (eLpNorm_comp_le hAj (B := B j - B₀) (p := p)).trans
    (mul_le_mul_of_nonneg_right hAjb zero_le)
  have h₂ := eLpNorm_comp_le hAj' (B := B₀) (p := p)
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le

end Measure

section Uniform

variable {E F G ι : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {l : Filter ι} {u : ι → E → F} {u₀ : E → F} {K : Set E} {g : F → G} {W : Set F}

/-- **Uniform convergence of compositions.** If `u_j → u` uniformly on a compact set `K`, with `u`
continuous on `K` and `u(K) ⊆ W` for an open set `W` on which `g` is continuous, then
`g ∘ u_j → g ∘ u` uniformly on `K`. -/
theorem tendstoUniformlyOn_comp_of_continuousOn (hK : IsCompact K) (hu₀ : ContinuousOn u₀ K)
    (hW : IsOpen W) (hg : ContinuousOn g W) (hu₀W : MapsTo u₀ K W)
    (h : TendstoUniformlyOn u u₀ l K) :
    TendstoUniformlyOn (fun j x ↦ g (u j x)) (fun x ↦ g (u₀ x)) l K := by
  refine (hK.image_of_continuousOn hu₀).comp_tendstoUniformlyOn ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact hg.continuousAt (hW.mem_nhds (hu₀W hx))

/-- **Uniform convergence of compositions with a `C¹` map.** -/
theorem tendstoUniformlyOn_comp_of_contDiffOn [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hK : IsCompact K) (hu₀ : ContinuousOn u₀ K) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (hu₀W : MapsTo u₀ K W)
    (h : TendstoUniformlyOn u u₀ l K) :
    TendstoUniformlyOn (fun j x ↦ g (u j x)) (fun x ↦ g (u₀ x)) l K :=
  tendstoUniformlyOn_comp_of_continuousOn hK hu₀ hW hg.continuousOn hu₀W h

end Uniform

section Composition

variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {p : ℝ≥0∞}
  {u : ι → E → F} {u₀ : E → F} {K : Set E} {g : F → G} {W : Set F}

/-- **Convergence of the chain-rule derivatives of compositions.** Let `u_j → u` uniformly on a
compact set `K`, with every `u_j` and `u` continuous on `K`, and let `g` be `C¹` on an open set
`W ⊇ u(K)`. If `Du_j → Du` in `Lᵖ(K)` and `‖Du‖_{Lᵖ(K)} < ∞`, then `Dg(u_j) ∘ Du_j → Dg(u) ∘ Du` in
`Lᵖ(K)`. For continuous members of `W^{1,p}_loc` these are the weak derivatives of the
compositions (`TauCeti.HasWeakFDerivOn.contDiffOn_comp`). -/
theorem tendsto_eLpNorm_fderiv_comp_sub_of_tendstoUniformlyOn {Du : ι → E → E →L[ℝ] F}
    {Du₀ : E → E →L[ℝ] F} (hK : IsCompact K) (hu : ∀ j, ContinuousOn (u j) K)
    (hu₀ : ContinuousOn u₀ K) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W) (hu₀W : MapsTo u₀ K W)
    (h : TendstoUniformlyOn u u₀ l K)
    (hDu₀ : eLpNorm Du₀ p (μ.restrict K) ≠ ∞)
    (hDD : Tendsto (fun j ↦ eLpNorm (Du j - Du₀) p (μ.restrict K)) l (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ (fderiv ℝ g (u j x)).comp (Du j x) -
      (fderiv ℝ g (u₀ x)).comp (Du₀ x)) p (μ.restrict K)) l (𝓝 0) := by
  have hDg : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  have hDgu₀ : ContinuousOn (fun x ↦ fderiv ℝ g (u₀ x)) K := hDg.comp hu₀ hu₀W
  have hmaps : ∀ᶠ j in l, MapsTo (u j) K W := h.eventually_mapsTo_of_isOpen hK hu₀ hW hu₀W
  have hA : ∀ᶠ j in l, AEStronglyMeasurable (fun x ↦ fderiv ℝ g (u j x)) (μ.restrict K) :=
    hmaps.mono fun j hj ↦ (hDg.comp (hu j) hj).aestronglyMeasurable hK.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDgu₀
  have hA₀t : eLpNorm (fun x ↦ fderiv ℝ g (u₀ x)) ∞ (μ.restrict K) ≠ ∞ := by
    rw [eLpNorm_exponent_top (hDgu₀.aestronglyMeasurable hK.measurableSet)]
    exact (lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hC))) ENNReal.ofReal_lt_top).ne
  exact tendsto_eLpNorm_comp_sub_comp hA (hDgu₀.aestronglyMeasurable hK.measurableSet)
    (tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn hK.measurableSet hA
      (hDgu₀.aestronglyMeasurable hK.measurableSet)
      (tendstoUniformlyOn_comp_of_continuousOn hK hu₀ hW hDg hu₀W h)) hA₀t hDD
    hDu₀

end Composition

end TauCeti
