/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Geometry.Manifold.SmoothApprox.Lp

/-!
# Smooth approximation in `Lᵖ` with control of the support

Mathlib's `MeasureTheory.MemLp.exist_eLpNorm_sub_le` approximates a function in `Lᵖ`, `p < ∞`, by
smooth compactly supported functions, with no control on where the approximants live. If the
function vanishes off a closed set `s`, the approximants can be taken to be supported in any
neighbourhood `t` of `s`, for example a closed thickening `Metric.cthickening δ s` with `δ > 0`.
This is the case of the model space `𝓘(ℝ, E)` of the manifold statement
`MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le`.

Such support control is what is needed to pass a statement about an operator off the support of
its argument from smooth functions to all of `Lᵖ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

namespace MeasureTheory.MemLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- A function in `Lᵖ`, `1 ≤ p < ∞`, vanishing almost everywhere off a closed set `s` is the
`Lᵖ` limit of smooth compactly supported functions supported in `t`, for any neighbourhood `t`
of `s`. -/
theorem exist_contDiff_tsupport_subset_eLpNorm_sub_le {p : ENNReal} (hp : p ≠ ⊤) (hp₁ : 1 ≤ p)
    {f : E → F} (hf : MemLp f p μ) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s)
    (hfs : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ t ∧
      eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hgc, hgt, hfg⟩ := hf.exists_contMDiff_tsupport_subset_eLpNorm_sub_le 𝓘(ℝ, E) hp hp₁
    hs ht hfs (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨g, hgc, contMDiff_iff_contDiff.1 g.contMDiff, hgt, hfg⟩

end MeasureTheory.MemLp

namespace MeasureTheory

/-- Smooth compactly supported functions approximate integrable functions in the integral of
the norm of their difference. -/
theorem Integrable.exists_contDiff_hasCompactSupport_integral_norm_sub_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {f : E → F} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∫ x, ‖f x - g x‖ ∂μ < ε := by
  obtain ⟨g, hgc, hgd, hfg⟩ :=
    (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (half_pos hε)
  refine ⟨g, hgd, hgc, ?_⟩
  have hi := hf.sub (hgd.continuous.integrable_of_hasCompactSupport hgc)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi] at hfg
  exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le |>.mp hfg).trans_lt (half_lt_self hε)

end MeasureTheory

namespace MeasureTheory.Lp

private noncomputable def endpointCutoff (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  1 - Real.exp (-(n * ((s - a) * (b - s))))

private theorem contDiff_endpointCutoff (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (endpointCutoff a b n) := by
  unfold endpointCutoff
  fun_prop

/-- Smooth functions vanishing at both endpoints are dense in real-interval `Lᵖ` for `1 ≤ p < ∞`. -/
theorem dense_contDiff_eq_zero_endpoints_Ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a b : ℝ) :
    Dense {f : Lp F p (volume.restrict (Ioc a b)) |
      ∃ φ : ℝ → F, f =ᵐ[volume.restrict (Ioc a b)] φ ∧ ContDiff ℝ ∞ φ ∧ φ a = 0 ∧ φ b = 0} := by
  refine dense_closure.1 ((Lp.dense_hasCompactSupport_contDiff (F := F)
    (μ := volume.restrict (Ioc a b)) hp).mono ?_)
  rintro f ⟨φ, hφ, _, hφc⟩
  let ψ : ℕ → ℝ → F := fun n s ↦ endpointCutoff a b n s • φ s
  have hc (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (contDiff_endpointCutoff a b n).smul hφc
  have hψLp (n : ℕ) : MemLp (ψ n) p (volume.restrict (Ioc a b)) :=
    (hc n).continuous.memLp_restrict_Ioc p
  have hnorm (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖ψ n s‖ ≤ ‖φ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hprod := mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hprod))
    simp only [ψ, norm_smul, endpointCutoff, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    exact mul_le_of_le_one_left (norm_nonneg (φ s)) (sub_le_self _ (Real.exp_pos _).le)
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc a b), Tendsto (fun n ↦ ψ n s) atTop (𝓝 (φ s)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hprod := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hprod)
    simpa [ψ, endpointCutoff, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hl).smul_const (φ s)
  refine mem_closure_of_tendsto
    (TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hψLp hφ hnorm hlim) ?_
  exact .of_forall fun n ↦ ⟨ψ n, (hψLp n).coeFn_toLp, hc n,
    by simp [ψ, endpointCutoff], by simp [ψ, endpointCutoff]⟩

end MeasureTheory.Lp
