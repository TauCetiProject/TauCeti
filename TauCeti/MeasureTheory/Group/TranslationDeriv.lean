/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw

/-!
# Integrals of derivatives along translations

Let `μ` be a measure on `X` and `φ t`, for `t ∈ [0, 1]`, a jointly measurable family of maps of `X`
that preserve `μ`. If `F` is integrable and, at almost every `x`, the function `t ↦ F (φ t x)` has
derivative `F' (φ t x)` for `t ∈ [0, 1]`, then `∫ F' dμ = 0`: by the fundamental theorem of calculus
and Fubini's theorem, `∫ F' dμ = ∫ (F (φ 1 x) - F (φ 0 x)) dμ(x)`, which vanishes because `φ 0` and
`φ 1` preserve `μ`. The measure need not be s-finite: there is a set on which `μ` is s-finite such
that `F` vanishes along almost every curve that starts outside it.

This applies to continuous flows, for instance to the action of a one-parameter subgroup on an orbit
space with an invariant measure. It also applies to the right translations `φ t g = g * γ t` of a
group `G` with a right-invariant measure, for a measurable map `γ : ℝ → G`. For `γ t = exp (t Y)` on
a Lie group it says that the integral of a right derivative `R_Y F` vanishes.

For left translations and left-invariant measures the statement is: if `t ↦ F (γ t * g)` has
derivative `F' (γ t * g)`, then `∫ F' dμ = 0`. When `γ` is a one-parameter subgroup this is the
infinitesimal form of left invariance, from which the Schwinger–Dyson equations of a compact matrix
group are derived.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_comp`: `∫ F' dμ = 0` for a derivative `F'` of `F`
  along measure-preserving maps `φ t`.
* `Flow.integral_eq_zero_of_hasDerivAt`: the same along a continuous measure-preserving flow.
* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_right`: `∫ F' dμ = 0` for a derivative `F'`
  of `F` along the right translations by `γ t`, with the additive version
  `MeasureTheory.integral_eq_zero_of_hasDerivAt_add_right`.
* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_left`: the same along the left translations by
  `γ t`, with the additive version `MeasureTheory.integral_eq_zero_of_hasDerivAt_add_left`.

## Provenance

The statement for right translations is adapted from `New.integral_eq_zero_of_hasDerivAt_expU` in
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

/-- If `f` is integrable and the maps `φ t`, `t ∈ [0, 1]`, preserve `μ`, then `(t, x) ↦ f (φ t x)`
is integrable on `(0, 1] × B` for every set `B` on which `μ` is s-finite. -/
private theorem integrable_comp_uncurry_restrict {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {φ : ℝ → X → X} (hφ : Measurable φ.uncurry)
    (h_pres : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (φ t) μ μ) {f : X → E} (hf : Integrable f μ)
    (B : Set X) [SFinite (μ.restrict B)] :
    Integrable (f ∘ φ.uncurry) ((volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict B)) := by
  refine (hf.mono_measure (Measure.le_iff.2 fun A hA ↦ ?_)).comp_measurable hφ
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  refine (lintegral_mono_ae (g := fun _ ↦ μ A)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)).trans (by simp)
  exact (Measure.restrict_apply_le _ _).trans
    ((h_pres t (Ioc_subset_Icc_self ht)).measure_preimage hA.nullMeasurableSet).le

/-- **The integral of a derivative along measure-preserving maps vanishes.** Let `φ t`, for
`t ∈ [0, 1]`, be a jointly measurable family of maps of `X` that preserve a measure `μ`, and let `F`
be integrable. If, at almost every `x`, the function `t ↦ F (φ t x)` has derivative `F' (φ t x)` at
every `t ∈ [0, 1]`, then `∫ F' dμ = 0`. The measure need not be s-finite: `F` vanishes along the
curve of almost every `x` outside a set on which `μ` is s-finite. -/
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
  have h_prod := integrable_comp_uncurry_restrict hφ (fun _ ↦ h_pres) hF' B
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

/-- **The integral of a derivative along a measure-preserving flow vanishes.** Let `φ` be a
continuous flow on `X` that preserves the measure `μ`, and let `F` be integrable. If `F` has
derivative `F'` along the flow, then `∫ F' dμ = 0`. -/
theorem _root_.Flow.integral_eq_zero_of_hasDerivAt {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Flow ℝ X)
    {μ : Measure X} (h_map : ∀ t, μ.map (φ t) = μ) {F F' : X → E} (hF : Integrable F μ)
    (h_deriv : ∀ x, HasDerivAt (fun t ↦ F (φ t x)) (F' x) 0) : ∫ x, F' x ∂μ = 0 := by
  refine integral_eq_zero_of_hasDerivAt_comp (φ := φ) φ.cont'.measurable (fun t _ ↦ h_map t) hF
    (.of_forall fun x t _ ↦ ?_)
  have h := h_deriv (φ t x)
  simp only [← φ.map_add] at h
  rw [← sub_self t] at h
  simpa only [sub_add_cancel] using h.comp_sub_const t t

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}

/-- The integral of a derivative along right translations vanishes: let `γ : ℝ → G` be
measurable, and let `F` be integrable for a right-invariant measure `μ`. If, at almost every `g`,
the function `t ↦ F (g * γ t)` has derivative `F' (g * γ t)` at every `t ∈ [0, 1]`, then
`∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive right translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a right-invariant measure `μ`. If, at
almost every `g`, the function `t ↦ F (g + γ t)` has derivative `F' (g + γ t)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_right [μ.IsMulRightInvariant] {γ : ℝ → G}
    (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (g * γ s)) (F' (g * γ t)) t) :
    ∫ g, F' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_comp (φ := fun t g ↦ g * γ t)
    (measurable_snd.mul (hγ.comp measurable_fst)) (fun t _ ↦ map_mul_right_eq_self μ (γ t)) hF
    h_deriv

/-- The integral of a derivative along left translations vanishes: let `γ : ℝ → G` be measurable,
and let `F` be integrable for a left-invariant measure `μ`. If, at almost every `g`, the function
`t ↦ F (γ t * g)` has derivative `F' (γ t * g)` at every `t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive left translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a left-invariant measure `μ`. If, at
almost every `g`, the function `t ↦ F (γ t + g)` has derivative `F' (γ t + g)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_left [μ.IsMulLeftInvariant] {γ : ℝ → G}
    (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (γ s * g)) (F' (γ t * g)) t) :
    ∫ g, F' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_comp (φ := fun t g ↦ γ t * g)
    ((hγ.comp measurable_fst).mul measurable_snd) (fun t _ ↦ map_mul_left_eq_self μ (γ t)) hF
    h_deriv

end MeasureTheory
