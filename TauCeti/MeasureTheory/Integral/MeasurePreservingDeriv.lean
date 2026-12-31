/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw

/-!
# Integrals of derivatives along measure-preserving maps

Let `μ` be a measure on `X` and `φ t`, for `t ∈ [0, 1]`, a jointly measurable family of maps of `X`
that preserve `μ`. If `F` is integrable and, at almost every `x`, the function `t ↦ F (φ t x)` has
derivative `F' (φ t x)` for `t ∈ [0, 1]`, then `∫ F' dμ = 0`: by the fundamental theorem of calculus
and Fubini's theorem, `∫ F' dμ = ∫ (F (φ 1 x) - F (φ 0 x)) dμ(x)`, which vanishes because `φ 0` and
`φ 1` preserve `μ`. The measure need not be s-finite.

The case of a continuous flow is `Flow.integral_eq_zero_of_hasDerivAt` in
`TauCeti.Dynamics.Flow.IntegralDeriv`. The translations of a group with an invariant measure are
treated in `TauCeti.MeasureTheory.Group.TranslationDeriv`.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_comp`: `∫ F' dμ = 0` for a derivative `F'` of `F`
  along measure-preserving maps `φ t`.
* `MeasureTheory.Integrable.comp_uncurry_prod_restrict`: for a finite measure on the parameters `t`,
  the function `(t, x) ↦ f (φ t x)` is integrable where `μ` is s-finite.

## Provenance

The proof is adapted from that of `New.integral_eq_zero_of_hasDerivAt_expU` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states it for the one-parameter subgroups `t ↦ exp (t Y)` of `U(diag ε)` and its Haar measure,
with `F'` continuous along them; here the maps `φ t` are any jointly measurable family that
preserves the measure, which need not be s-finite, `F'` need not be integrable (otherwise its
integral is `0` by definition), and the integrability of `F'` along almost every curve follows from
Fubini's theorem.
-/

public section

open Set

namespace MeasureTheory

/-- If an integrable `F` is continuous along the curves `t ↦ φ t x`, `t ∈ [0, 1]`, of a family of
maps that preserve `μ`, then it vanishes along almost every curve that starts outside some set on
which `μ` is s-finite. -/
private theorem exists_sfinite_restrict_forall_apply_eq_zero {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {φ : ℝ → X → X}
    (h_pres : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (φ t) μ μ) {F : X → E} (hF : Integrable F μ)
    (h_cont : ∀ᵐ x ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (fun s ↦ F (φ s x)) t) :
    ∃ B, SFinite (μ.restrict B) ∧ ∀ᵐ x ∂μ, x ∉ B → ∀ t ∈ Icc (0 : ℝ) 1, F (φ t x) = 0 := by
  obtain ⟨T, hT, hFT, _⟩ := hF.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hFT' : ∀ᵐ y ∂μ, y ∉ T → F y = 0 := (ae_restrict_iff' hT.compl).1 hFT
  -- by continuity it suffices to look at the countably many rational times
  let ι := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}
  refine ⟨⋃ q : ι, φ q.val ⁻¹' T, ?_, ?_⟩
  · have (q : ι) : SigmaFinite (μ.restrict (φ q.val ⁻¹' T)) :=
      ((h_pres _ q.property).restrict_preimage hT).sigmaFinite
    exact sfinite_of_absolutelyContinuous Measure.restrict_iUnion_le.absolutelyContinuous
  · have h : ∀ᵐ x ∂μ, ∀ q : ι, φ q.val x ∉ T → F (φ q.val x) = 0 :=
      ae_all_iff.2 fun q ↦ (h_pres _ q.property).quasiMeasurePreserving.ae hFT'
    filter_upwards [h, h_cont] with x hx hc hxB t ht
    by_contra hne
    obtain ⟨U, hU, hUo, htU⟩ := mem_nhds_iff.1 ((hc t ht).eventually_ne hne)
    rw [← closure_Ioo zero_ne_one] at ht
    obtain ⟨q, hqU, hq⟩ := Rat.denseRange_cast.exists_mem_open (hUo.inter isOpen_Ioo)
      (mem_closure_iff.1 ht U hUo htU)
    exact hU hqU (hx ⟨q, Ioo_subset_Icc_self hq⟩ fun h ↦ hxB (mem_iUnion.2 ⟨_, h⟩))

/-- Let `φ t` be a jointly measurable family of maps from `X` to `Y`, almost all of which carry `μ`
to `ν`, with a finite measure `τ` on the parameters. If `f` is integrable for `ν`, then
`(t, x) ↦ f (φ t x)` is integrable on `T × B` for every set `B` on which `μ` is s-finite. -/
theorem Integrable.comp_uncurry_prod_restrict {T X Y E : Type*} [MeasurableSpace T]
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] {τ : Measure T}
    [IsFiniteMeasure τ] {μ : Measure X} {ν : Measure Y} {f : Y → E} (hf : Integrable f ν)
    {φ : T → X → Y} (hφ : Measurable φ.uncurry) (h_pres : ∀ᵐ t ∂τ, MeasurePreserving (φ t) μ ν)
    (B : Set X) [SFinite (μ.restrict B)] :
    Integrable (f ∘ φ.uncurry) (τ.prod (μ.restrict B)) := by
  refine ((hf.smul_measure (measure_ne_top τ univ)).mono_measure
    (Measure.le_iff.2 fun A hA ↦ ?_)).comp_measurable hφ
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  refine (lintegral_mono_ae (g := fun _ ↦ ν A) (h_pres.mono fun t ht ↦ ?_)).trans
    (by simp [mul_comm])
  exact (Measure.restrict_apply_le _ _).trans (ht.measure_preimage hA.nullMeasurableSet).le

/-- **The integral of a derivative along measure-preserving maps vanishes.** Let `φ t`, for
`t ∈ [0, 1]`, be a jointly measurable family of maps of `X` that preserve a measure `μ`, and let `F`
be integrable. If, at almost every `x`, the function `t ↦ F (φ t x)` has derivative `F' (φ t x)` at
every `t ∈ [0, 1]`, then `∫ F' dμ = 0`. The measure need not be s-finite. -/
theorem integral_eq_zero_of_hasDerivAt_comp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {φ : ℝ → X → X}
    (hφ : Measurable φ.uncurry) (h_map : ∀ t ∈ Icc (0 : ℝ) 1, μ.map (φ t) = μ)
    {F F' : X → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ x ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (φ s x)) (F' (φ t x)) t) :
    ∫ x, F' x ∂μ = 0 := by
  -- without completeness or integrability the integral is `0` by definition
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hF' : Integrable F' μ
  swap
  · exact integral_undef hF'
  have h_pres {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MeasurePreserving (φ t) μ μ :=
    ⟨hφ.of_uncurry_left, h_map t ht⟩
  -- `F` and `F'` vanish along almost every curve `t ↦ φ t x` outside a set `B`, on which `μ` is
  -- s-finite
  obtain ⟨B, _, h₀⟩ := exists_sfinite_restrict_forall_apply_eq_zero (fun _ ↦ h_pres) hF
    (h_deriv.mono fun x hx t ht ↦ (hx t ht).continuousAt)
  have h₀' : ∀ᵐ x ∂μ, x ∉ B → ∀ t ∈ Icc (0 : ℝ) 1, F' (φ t x) = 0 := by
    filter_upwards [h₀, h_deriv] with x hx hd hxB t ht
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hd t ht).hasDerivWithinAt
      ((hasDerivWithinAt_const t (Icc 0 1) (0 : E)).congr (hx hxB) (hx hxB t ht))
  -- so integrals over `μ` may be computed on `B`, where Fubini's theorem applies
  have h_int {f : X → E} (hf : Integrable f μ)
      (hf₀ : ∀ᵐ x ∂μ, x ∉ B → ∀ t ∈ Icc (0 : ℝ) 1, f (φ t x) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ∫ x in B, f (φ t x) ∂μ = ∫ x, f x ∂μ :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (hf₀.mono fun x h hx ↦ h hx t ht)).trans
      ((h_pres ht).hasLaw.integral_comp hf.aestronglyMeasurable)
  have h_prod := hF'.comp_uncurry_prod_restrict (τ := volume.restrict (Ioc (0 : ℝ) 1)) hφ
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ h_pres (Ioc_subset_Icc_self ht)) B
  have h₁ := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have h₂ := left_mem_Icc.2 (zero_le_one (α := ℝ))
  calc ∫ x, F' x ∂μ = ∫ t in Ioc (0 : ℝ) 1, ∫ x in B, F' (φ t x) ∂μ := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          h_int hF' h₀' (Ioc_subset_Icc_self ht)]
        simp
    _ = ∫ x in B, (∫ t in Ioc (0 : ℝ) 1, F' (φ t x)) ∂μ := integral_integral_swap h_prod
    _ = ∫ x in B, (F (φ 1 x) - F (φ 0 x)) ∂μ := by
      -- the fundamental theorem of calculus along the curves `t ↦ φ t x`
      refine integral_congr_ae ?_
      filter_upwards [h_prod.prod_left_ae, ae_restrict_of_ae h_deriv] with x hx hd
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hd t (by simpa [uIcc_of_le zero_le_one] using ht))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hx)
    _ = 0 := by
      rw [integral_sub (f := fun x ↦ F (φ 1 x)) (g := fun x ↦ F (φ 0 x))
        ((h_pres h₁).integrable_comp_of_integrable hF).integrableOn
        ((h_pres h₂).integrable_comp_of_integrable hF).integrableOn, h_int hF h₀ h₁,
        h_int hF h₀ h₂, sub_self]

end MeasureTheory
