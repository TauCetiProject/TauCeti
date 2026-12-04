/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BilinearMap
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Weak lower comparison for quadratic integrals

Quadratic integrals with convergent `L∞` coefficient forms and weakly converging `L²` arguments
admit convergent lower comparisons when the limiting form is nonnegative almost everywhere.
The comparison for uniformly convergent representatives on a compact set supplies the
kinetic part of lower semicontinuity of the chart reduced action. For a constant nonnegative form
`A` and a set `s`, it says that `w ↦ ∫_s A (w x) (w x)` is weakly lower semicontinuous
on `L²` (`TauCeti.exists_setIntegral_lower_comparison`), as for a dissipation integral over a time
interval.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- Quadratic integrals with weakly converging `L²` arguments and strongly converging
`L∞` coefficients admit lower bounds converging to the limit integral, provided the limit
coefficient is nonnegative almost everywhere. -/
theorem exists_integral_lower_comparison {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    {B : ℕ → Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ} {D : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ}
    (hB : Tendsto B atTop (𝓝 D)) (hpos : ∀ᵐ x ∂μ, ∀ u, 0 ≤ D x u u)
    {v : ℕ → Lp E 2 μ} {w : Lp E 2 μ}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ w))) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (∫ x, D x (w x) (w x) ∂μ)) ∧
      ∀ n, l n ≤ ∫ x, B n x (v n x) (v n x) ∂μ := by
  have hD (u : Lp E 2 μ) : 0 ≤ lpBilinearMap μ D u u := by
    rw [lpBilinearMap_apply]
    exact integral_nonneg_of_ae (hpos.mono fun x hx ↦ hx (u x))
  have hlim := ((lpBilinearMap (p := 2) (q := 2) μ).continuous.tendsto D).comp hB
  simpa only [Function.comp_apply, lpBilinearMap_apply] using
    exists_quadratic_lower_comparison hD hlim hv

/-- On a measurable compact set, if eventually continuous coefficient fields converge uniformly
to an almost everywhere nonnegative form and the arguments converge weakly in `L²`, then the
quadratic integrals admit eventual lower bounds converging to the limit integral. -/
theorem exists_integral_lower_comparison_of_tendstoUniformlyOn {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (hs_compact : IsCompact s)
    {B : ℕ → X → E →L[ℝ] E →L[ℝ] ℝ} {D : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hBc : ∀ᶠ n in atTop, ContinuousOn (B n) s) (hB : TendstoUniformlyOn B D atTop s)
    (hpos : ∀ᵐ x ∂μ.restrict s, ∀ u, 0 ≤ D x u u)
    {v : ℕ → Lp E 2 (μ.restrict s)} {w : Lp E 2 (μ.restrict s)}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ w))) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (∫ x in s, D x (w x) (w x) ∂μ)) ∧
      ∀ᶠ n in atTop, l n ≤ ∫ x in s, B n x (v n x) (v n x) ∂μ := by
  classical
  have hD : MemLp D ∞ (μ.restrict s) :=
    (hB.continuousOn hBc.frequently).memLp_top_restrict_of_subset_isCompact
      hs_compact hs subset_rfl
  let B' n : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ (μ.restrict s) :=
    if h : MemLp (B n) ∞ (μ.restrict s) then h.toLp (B n) else 0
  have hB' : ∀ᶠ n in atTop, B' n =ᵐ[μ.restrict s] B n := hBc.mono fun n hn ↦ by
    have h : MemLp (B n) ∞ (μ.restrict s) :=
      hn.memLp_top_restrict_of_subset_isCompact hs_compact hs subset_rfl
    simpa only [B', dite_eq_left h] using
      MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) h
  have hDa : hD.toLp D =ᵐ[μ.restrict s] D :=
    MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hD
  have hd : ∀ᵐ x ∂μ.restrict s, ∀ u, 0 ≤ hD.toLp D x u u := by
    filter_upwards [hpos, hDa] with x hx hDx
    simpa only [hDx] using hx
  have hlim : Tendsto B' atTop (𝓝 (hD.toLp D)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    refine (tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn hs
      (hB'.mono fun n hn ↦ (Lp.aestronglyMeasurable (B' n)).congr hn)
      hD.aestronglyMeasurable hB).congr' ?_
    filter_upwards [hB'] with n hn
    exact eLpNorm_congr_ae (hn.sub hDa).symm
  obtain ⟨l, hl, hle⟩ := exists_integral_lower_comparison hlim hd hv
  have hlimit : (∫ x in s, hD.toLp D x (w x) (w x) ∂μ) = ∫ x in s, D x (w x) (w x) ∂μ :=
    integral_congr_ae (hDa.mono fun x hx ↦ congrArg (fun A ↦ A (w x) (w x)) hx)
  refine ⟨l, hlimit ▸ hl, hB'.mono fun n hn ↦ (hle n).trans_eq ?_⟩
  exact integral_congr_ae (hn.mono fun x hx ↦ congrArg (fun A ↦ A (v n x) (v n x)) hx)

/-- **Weak lower semicontinuity of quadratic integrals over a set.** For a nonnegative bounded
bilinear form `A` and a set `s`, if `v n → w` weakly in `L²`, then the integrals
`∫_s A (v n x) (v n x)` admit lower bounds converging to `∫_s A (w x) (w x)`. -/
theorem exists_setIntegral_lower_comparison {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ u, 0 ≤ A u u) (s : Set X) {v : ℕ → Lp E 2 μ} {w : Lp E 2 μ}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ w))) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (∫ x in s, A (w x) (w x) ∂μ)) ∧
      ∀ n, l n ≤ ∫ x in s, A (v n x) (v n x) ∂μ := by
  -- Restrict to `s`, where the coefficient is the constant form `A`.
  set R := LpToLpRestrictCLM X E ℝ μ 2 s
  have hR (f : Lp E 2 μ) : ⇑(R f) =ᵐ[μ.restrict s] f := LpToLpRestrictCLM_coeFn ℝ s f
  have hRv : Tendsto (fun n ↦ toWeakSpace ℝ _ (R (v n))) atTop (𝓝 (toWeakSpace ℝ _ (R w))) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ℓ ↦
      tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv (ℓ.comp R)
  set D : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ (μ.restrict s) := (memLp_top_const A).toLp _
  have hDa : ⇑D =ᵐ[μ.restrict s] fun _ ↦ A := (memLp_top_const A).coeFn_toLp
  have hint (f : Lp E 2 μ) : ∫ x in s, D x (R f x) (R f x) ∂μ = ∫ x in s, A (f x) (f x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hDa, hR f] with x hx hfx
    rw [hx, hfx]
  obtain ⟨l, hl, hle⟩ := exists_integral_lower_comparison (D := D) tendsto_const_nhds
    (hDa.mono fun x hx u ↦ hx ▸ hA u) hRv
  exact ⟨l, hint w ▸ hl, fun n ↦ (hle n).trans_eq (hint (v n))⟩

end TauCeti
