/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Dynamics.Ergodic.Correlation.Basic
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Holder.LipschitzApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Rates of mixing on Hölder observables

Let `X` be a metric space with a Borel probability `μ`. An action of `ℝ` on `X` has the
*correlation bound* `ρ` for the exponent `θ` (`TauCeti.HasCorrelationBound μ θ ρ`) if `ρ → 0` at
infinity and `‖flowCorrelation μ f g t‖ ≤ ρ t ‖f‖_θ ‖g‖_θ` for all bounded `θ`-Hölder complex
observables `f`, `g` and all `t ≥ 0`, where `‖f‖_θ` is the sum of the supremum norm and the
`θ`-Hölder seminorm, the norm of `TauCeti.HolderSpace θ X ℂ`. It is *exponentially mixing*
(`TauCeti.IsExponentiallyMixing μ θ`) if this holds for some `ρ t = C exp (-κ t)` with `κ > 0`.
`TauCeti.HasMapCorrelationBound` and `TauCeti.IsExponentiallyMixingMap` are the analogues for the
iterates of a map. On a bounded space, where Hölder functions of positive exponent are bounded, the
bounds quantify over all Hölder functions
(`TauCeti.hasCorrelationBound_iff_forall_memHolder`,
`TauCeti.hasMapCorrelationBound_iff_forall_memHolder`).

Every statement reduces to the correlations with a single map `S`, the time-`t` map or the `n`-th
iterate, for which `TauCeti.IsCorrelationBound μ θ S b` bounds them by `b ‖f‖_θ ‖g‖_θ`.

## Main results

* `TauCeti.HasCorrelationBound.addMixingAlong_cocompact`: a correlation bound for one exponent
  `θ ≤ 1` implies mixing, since Hölder functions are dense in `L²`.
* `TauCeti.HasCorrelationBound.of_le`: a bound for `θ` gives one for every larger exponent, with
  `ρ` multiplied by `9`, so an exponential bound keeps its rate.
* `TauCeti.HasCorrelationBound.of_pos` and `TauCeti.HasCorrelationBound.exp_of_pos`: a bound for one
  exponent at most `1` gives one for every `θ > 0`; for `θ ≤ 2` a rate `κ` becomes `κ θ / 2`. Hence
  exponential mixing does not depend on the exponent in `(0, 1]`
  (`TauCeti.isExponentiallyMixing_iff_of_pos`).
* `TauCeti.HasCorrelationBound.of_lipschitzWith`: the image of a flow with a correlation bound under
  a Lipschitz factor map has a bound with the same exponent, and `ρ` multiplied by a constant. So
  exponential mixing is invariant under bi-Lipschitz conjugacy
  (`MeasureTheory.MeasurePreserving.isExponentiallyMixing_iff`).

The passage to smaller exponents approximates a `θ`-Hölder function by Lipschitz functions
(`TauCeti.HolderSpace.exists_norm_sub_le_and_norm_le`).
-/

public section

open Filter MeasureTheory Topology
open scoped NNReal ENNReal ComplexConjugate

namespace TauCeti

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {θ θ' : ℝ≥0} {S S' : X → X} {b b' : ℝ}

/-! ### Correlations with a single map -/

/-- The correlations of `f ∘ S` and `g` are at most `b ‖f‖_θ ‖g‖_θ` for all bounded `θ`-Hölder
complex observables `f` and `g`. -/
def IsCorrelationBound (μ : Measure X) (θ : ℝ≥0) (S : X → X) (b : ℝ) : Prop :=
  ∀ f g : HolderSpace θ X ℂ, ‖observableCorrelation μ S f g‖ ≤ b * ‖f‖ * ‖g‖

theorem isCorrelationBound_iff : IsCorrelationBound μ θ S b ↔
    ∀ f g : HolderSpace θ X ℂ, ‖observableCorrelation μ S f g‖ ≤ b * ‖f‖ * ‖g‖ :=
  Iff.rfl

/-- On a bounded space, a correlation bound for a positive exponent is a bound for all `θ`-Hölder
functions, with `‖f‖_θ = sup ‖f‖ + nnHolderNorm θ f`. -/
theorem isCorrelationBound_iff_forall_memHolder [BoundedSpace X] (hθ : 0 < θ) :
    IsCorrelationBound μ θ S b ↔ ∀ f g : X → ℂ, MemHolder θ f → MemHolder θ g →
      ‖observableCorrelation μ S f g‖ ≤
        b * ((⨆ x, ‖f x‖) + nnHolderNorm θ f) * ((⨆ x, ‖g x‖) + nnHolderNorm θ g) := by
  have hnorm (u : HolderSpace θ X ℂ) : ‖u‖ = (⨆ x, ‖u x‖) + nnHolderNorm θ (u : X → ℂ) := by
    simp [HolderSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
  -- Every `θ`-Hölder function on `X` is bounded and continuous.
  have hlift {f : X → ℂ} (hf : MemHolder θ f) : ∃ F : HolderSpace θ X ℂ, (F : X → ℂ) = f := by
    let φ := BoundedContinuousFunction.mkOfBound ⟨f, hf.holderWith.continuous hθ⟩ _ fun x y ↦
      hf.holderWith.dist_le_of_le
        (Metric.dist_le_diam_of_mem (.all Set.univ) (Set.mem_univ x) (Set.mem_univ y))
    have hφ : (φ : X → ℂ) = f := by
      rw [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    exact ⟨.ofBoundedContinuousFunction φ (hφ ▸ hf), funext fun x ↦ by
      rw [HolderSpace.ofBoundedContinuousFunction_apply, hφ]⟩
  rw [isCorrelationBound_iff]
  refine ⟨fun h f g hf hg ↦ ?_, fun h f g ↦ ?_⟩
  · obtain ⟨F, rfl⟩ := hlift hf
    obtain ⟨G, rfl⟩ := hlift hg
    simpa only [hnorm] using h F G
  · simpa only [hnorm] using h f g (by simpa using f.memHolder) (by simpa using g.memHolder)

namespace IsCorrelationBound

theorem mono (h : IsCorrelationBound μ θ S b) (hb : b ≤ b') : IsCorrelationBound μ θ S b' :=
  fun f g ↦ (h f g).trans (by gcongr)

/-- A correlation bound is nonnegative, as the constant observable `1` shows. -/
theorem nonneg [Nonempty X] (h : IsCorrelationBound μ θ S b) : 0 ≤ b := by
  simpa only [HolderSpace.norm_const, norm_one, mul_one] using
    (norm_nonneg _).trans (h (.const 1) (.const 1))

/-- A correlation bound pulls back along a continuous linear map `L` between Hölder spaces that
respects correlations, multiplied by the square of a bound for `‖L‖`. -/
private theorem of_clm [Nonempty X] (h : IsCorrelationBound μ θ S b) {S' : Y → Y}
    (L : HolderSpace θ' Y ℂ →L[ℝ] HolderSpace θ X ℂ) {c : ℝ} (hL : ‖L‖ ≤ c)
    (hcomp : ∀ f g, observableCorrelation μ S (L f) (L g) = observableCorrelation ν S' f g) :
    IsCorrelationBound ν θ' S' (c ^ 2 * b) := fun f g ↦ by
  have hb := h.nonneg
  have hc : 0 ≤ c := (norm_nonneg L).trans hL
  calc ‖observableCorrelation ν S' f g‖ ≤ b * ‖L f‖ * ‖L g‖ := hcomp f g ▸ h (L f) (L g)
    _ ≤ b * (c * ‖f‖) * (c * ‖g‖) := by gcongr <;> exact L.le_of_opNorm_le hL _
    _ = c ^ 2 * b * ‖f‖ * ‖g‖ := by ring

/-- Raising the exponent multiplies a correlation bound by at most `9`. -/
theorem of_le (h : IsCorrelationBound μ θ S b) (hθ : θ ≤ θ') :
    IsCorrelationBound μ θ' S (9 * b) := by
  rcases isEmpty_or_nonempty X with _ | _
  · intro f g
    have hf : f = 0 := HolderSpace.ext fun x ↦ isEmptyElim x
    simp [hf, observableCorrelation_def]
  have hcoe (u : HolderSpace θ' X ℂ) : (HolderSpace.inclusionL hθ u : X → ℂ) = u :=
    funext fun x ↦ by simp
  exact (h.of_clm (HolderSpace.inclusionL hθ) (HolderSpace.norm_inclusionL_le_three hθ) fun f g ↦
    by rw [hcoe, hcoe]).mono (by norm_num)

/-- A correlation bound passes from a measure-preserving map to its inverse. -/
theorem of_leftInverse [OpensMeasurableSpace X] (h : IsCorrelationBound μ θ S b)
    (hS : MeasurePreserving S μ μ) (hS' : Measurable S') (hinv : Function.LeftInverse S' S) :
    IsCorrelationBound μ θ S' b := fun f g ↦ by
  rw [observableCorrelation_swap hS hinv g.continuous.aestronglyMeasurable
    (f.continuous.measurable.comp hS').aestronglyMeasurable, RCLike.norm_conj]
  exact (h g f).trans_eq (by ring)

/-- If the correlations on `Y` are those of the pullbacks under a Lipschitz map `π : X → Y`, a
correlation bound on `X` gives one on `Y`. -/
private theorem of_lipschitzWith_of_comp [Nonempty X] (h : IsCorrelationBound μ θ S b)
    {S' : Y → Y} {π : X → Y} {K : ℝ≥0} (hπ : LipschitzWith K π)
    (hcomp : ∀ f g : HolderSpace θ Y ℂ,
      observableCorrelation μ S (f ∘ π) (g ∘ π) = observableCorrelation ν S' f g) :
    IsCorrelationBound ν θ S' (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * b) := by
  have hcoe (u : HolderSpace θ Y ℂ) : (HolderSpace.compLipschitzL π hπ u : X → ℂ) = u ∘ π :=
    funext fun x ↦ by simp
  exact h.of_clm (HolderSpace.compLipschitzL π hπ) (HolderSpace.norm_compLipschitzL_le hπ)
    fun f g ↦ by rw [hcoe, hcoe, hcomp]

/-- A correlation bound passes to the image under a Lipschitz factor map, multiplied by a constant
depending only on the Lipschitz constant and the exponent. -/
theorem of_lipschitzWith [Nonempty X] [OpensMeasurableSpace Y]
    (h : IsCorrelationBound μ θ S b)
    {S' : Y → Y} (hS' : Measurable S') {π : X → Y} {K : ℝ≥0} (hπ : LipschitzWith K π)
    (hμ : MeasurePreserving π μ ν) (hconj : ∀ x, π (S x) = S' (π x)) :
    IsCorrelationBound ν θ S' (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * b) :=
  h.of_lipschitzWith_of_comp hπ fun f g ↦
    observableCorrelation_comp hμ hconj f.continuous.aestronglyMeasurable
      (f.continuous.measurable.comp hS').aestronglyMeasurable g.continuous.aestronglyMeasurable

/-- A correlation bound passes through a measure-preserving conjugacy by a Lipschitz measurable
equivalence, multiplied by a constant depending only on the Lipschitz constant and the exponent. -/
theorem of_measurableEquiv [Nonempty X] (h : IsCorrelationBound μ θ S b) {S' : Y → Y} (e : X ≃ᵐ Y)
    {K : ℝ≥0} (he : LipschitzWith K e) (hμ : MeasurePreserving e μ ν)
    (hconj : ∀ x, e (S x) = S' (e x)) :
    IsCorrelationBound ν θ S' (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * b) :=
  h.of_lipschitzWith_of_comp he fun f g ↦
    observableCorrelation_comp_measurableEquiv e hμ hconj f g

end IsCorrelationBound

section Interpolation

variable [OpensMeasurableSpace X] [IsProbabilityMeasure μ]

/-- Replacing two bounded continuous observables by approximations changes their correlation by at
most twice the uniform errors times the bounds of the other factors. -/
private theorem norm_observableCorrelation_le_add (hS : Measurable S) {f f' g g' : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    {a c M N : ℝ} (ha : ∀ x, ‖f x - f' x‖ ≤ a) (hc : ∀ x, ‖g x - g' x‖ ≤ c)
    (hM : ∀ x, ‖f' x‖ ≤ M) (hN : ∀ x, ‖g x‖ ≤ N) :
    ‖observableCorrelation μ S f g‖ ≤
      ‖observableCorrelation μ S f' g'‖ + 2 * M * c + 2 * a * N := by
  have hint {u : X → ℂ} (hu : Continuous u) {A : ℝ} (hA : ∀ x, ‖u x‖ ≤ A) : Integrable u μ :=
    .of_bound hu.aestronglyMeasurable A (.of_forall hA)
  have hprod {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v) {A B : ℝ}
      (hA : ∀ x, ‖u x‖ ≤ A) (hB : ∀ x, ‖v x‖ ≤ B) :
      Integrable (fun x ↦ u (S x) * conj (v x)) μ :=
    .of_bound ((hu.measurable.comp hS).mul
      (Complex.continuous_conj.comp hv).measurable).aestronglyMeasurable (A * B) (.of_forall fun x ↦
        by
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hA _) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x)))
  have hg'N (x : X) : ‖g' x‖ ≤ N + c := by
    have := norm_sub_norm_le (g' x) (g x)
    rw [norm_sub_rev] at this
    linarith [hc x, hN x]
  have h₁ : observableCorrelation μ S f g =
      observableCorrelation μ S f' g + observableCorrelation μ S (f - f') g := by
    rw [← observableCorrelation_add_left (hint hf' hM) (hint (hf.sub hf') ha) (hprod hf' hg hM hN)
      (hprod (hf.sub hf') hg ha hN), add_sub_cancel]
  have h₂ : observableCorrelation μ S f' g =
      observableCorrelation μ S f' g' + observableCorrelation μ S f' (g - g') := by
    rw [← observableCorrelation_add_right (hint hg' hg'N) (hint (hg.sub hg') hc)
      (hprod hf' hg' hM hg'N) (hprod hf' (hg.sub hg') hM hc), add_sub_cancel]
  rw [h₁, h₂]
  exact (norm_add₃_le).trans (add_le_add_three le_rfl
    (norm_observableCorrelation_le hM hc) (norm_observableCorrelation_le ha hN))

/-- Interpolation at scale `ε`: a bound `b` for Lipschitz observables gives the bound
`4 b ε^(2 (θ - 1)) + 16 ε^θ` for `θ`-Hölder ones. -/
private theorem IsCorrelationBound.of_lipschitz_scale (h : IsCorrelationBound μ 1 S b)
    (hS : Measurable S) (hθ : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    IsCorrelationBound μ θ S
      (4 * (b * (ε ^ ((θ : ℝ) - 1) * ε ^ ((θ : ℝ) - 1))) + 16 * ε ^ (θ : ℝ)) := by
  intro f g
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hb := h.nonneg
  obtain ⟨f', hf', hfn⟩ := f.exists_norm_sub_le_and_norm_le hθ hε
  obtain ⟨g', hg', hgn⟩ := g.exists_norm_sub_le_and_norm_le hθ hε
  have hpow : ε ^ (θ : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ θ.coe_nonneg
  -- The approximation `f'` is bounded by `3 ‖f‖`, since it is within `2 ‖f‖` of `f`.
  have hM (x : X) : ‖f' x‖ ≤ 3 * ‖f‖ := by
    have h₁ := norm_sub_norm_le (f' x) (f x)
    rw [norm_sub_rev] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * ‖f‖)
    linarith [hf' x, f.norm_apply_le x]
  refine (norm_observableCorrelation_le_add hS f.continuous f'.continuous g.continuous
    g'.continuous hf' hg' hM g.norm_apply_le).trans ?_
  have key : ‖observableCorrelation μ S f' g'‖ ≤ b * (2 * ‖f‖ * ε ^ ((θ : ℝ) - 1)) *
      (2 * ‖g‖ * ε ^ ((θ : ℝ) - 1)) := (h f' g').trans (by gcongr)
  refine (add_le_add (add_le_add key le_rfl) le_rfl).trans_eq ?_
  ring

/-- At the scale `ε = c^(1/2)`, the bound `c ε^(2 (s - 1))` is `c^s`, which is at most `c^(s/2)` for
`c ≤ 1`. -/
private theorem mul_rpow_half_rpow_sub_one_le {c s : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hs : 0 ≤ s) :
    c * ((c ^ (1 / 2 : ℝ)) ^ (s - 1) * (c ^ (1 / 2 : ℝ)) ^ (s - 1)) ≤ c ^ (s / 2) := by
  have h : c * ((c ^ (1 / 2 : ℝ)) ^ (s - 1) * (c ^ (1 / 2 : ℝ)) ^ (s - 1)) = c ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hc, add_halves,
      Real.rpow_one, Real.rpow_sub_one hc.ne', mul_div_cancel₀ _ hc.ne']
  exact h.trans_le (Real.rpow_le_rpow_of_exponent_ge hc hc₁ (half_le_self hs))

/-- **Changing the exponent.** A bound `b` on the correlations of `θ'`-Hölder observables with
`θ' ≤ 1` gives the bound `52 max(b, b^(θ/2))` for the `θ`-Hölder ones, for every `θ > 0`. -/
theorem IsCorrelationBound.of_pos (h : IsCorrelationBound μ θ' S b) (hS : Measurable S)
    (hθ' : θ' ≤ 1) (hθ₀ : 0 < θ) :
    IsCorrelationBound μ θ S (52 * max b (b ^ ((θ : ℝ) / 2))) := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  rcases le_total 1 θ with hθ | hθ
  · -- A larger exponent only costs the factor `9`.
    refine (h.of_le (hθ'.trans hθ)).mono ?_
    linarith [h.nonneg, le_max_left b (b ^ ((θ : ℝ) / 2))]
  -- For positive `b`, interpolate at the scale `min 1 (√b)`.
  have hpos {c : ℝ} (hc : 0 < c) (h : IsCorrelationBound μ θ' S c) :
      IsCorrelationBound μ θ S (52 * max c (c ^ ((θ : ℝ) / 2))) := by
    have h1 := h.of_le hθ'
    rcases le_total c 1 with hc₁ | hc₁
    · refine (h1.of_lipschitz_scale hS hθ (ε := c ^ (1 / 2 : ℝ)) (by positivity)
        (Real.rpow_le_one hc.le hc₁ (by norm_num))).mono ?_
      have h₁ := mul_rpow_half_rpow_sub_one_le hc hc₁ θ.coe_nonneg
      have h₂ : (c ^ (1 / 2 : ℝ)) ^ (θ : ℝ) = c ^ ((θ : ℝ) / 2) := by
        rw [← Real.rpow_mul hc.le, one_div_mul_eq_div]
      rw [mul_assoc 9 c, h₂]
      linarith [le_max_right c (c ^ ((θ : ℝ) / 2))]
    · refine (h1.of_lipschitz_scale hS hθ one_pos le_rfl).mono ?_
      simp only [Real.one_rpow]
      linarith [le_max_left c (c ^ ((θ : ℝ) / 2))]
  rcases h.nonneg.eq_or_lt with rfl | hb
  · -- For `b = 0`, let positive bounds tend to `0`.
    intro f g
    have hcont : ContinuousAt (fun c : ℝ ↦ 52 * max c (c ^ ((θ : ℝ) / 2)) * ‖f‖ * ‖g‖) 0 := by
      have := Real.continuousAt_rpow_const 0 ((θ : ℝ) / 2) (.inr (by positivity))
      fun_prop
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hpos hc (h.mono (le_of_lt hc)) f g
  · exact hpos hb h

end Interpolation

/-- The effect of `TauCeti.IsCorrelationBound.of_pos` on an exponential bound. -/
private theorem max_mul_exp_rpow_le {C κ t : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hθ : θ ≤ 2) :
    52 * max (C * Real.exp (-(κ * t))) ((C * Real.exp (-(κ * t))) ^ ((θ : ℝ) / 2)) ≤
      52 * max C (C ^ ((θ : ℝ) / 2)) * Real.exp (-(κ * θ / 2 * t)) := by
  have hθR₂ : (θ : ℝ) ≤ 2 := by exact_mod_cast hθ
  have hκt : 0 ≤ κ * t := by positivity
  rw [mul_assoc, Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_of_le_left hC)
    nlinarith
  · refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_pos _).le
      (le_max_of_le_left hC)
    ring

section Mixing

variable [BorelSpace X] [IsProbabilityMeasure μ]

/-- If the correlations of `θ`-Hölder observables, `θ ≤ 1`, are bounded along a filter by constants
tending to `0`, a measure-preserving action is mixing along it. -/
@[to_additive addMixingAlong_of_isCorrelationBound /-- If the correlations of `θ`-Hölder
observables, `θ ≤ 1`, are bounded along a filter by constants tending to `0`, a measure-preserving
additive action is mixing along it. -/]
theorem mixingAlong_of_isCorrelationBound {M : Type*} [SMul M X] [MeasurableConstSMul M X]
    [SMulInvariantMeasure M X μ] {l : Filter M} (hθ : θ ≤ 1) {β : M → ℝ} (hβ : Tendsto β l (𝓝 0))
    (h : ∀ᶠ m in l, IsCorrelationBound μ θ (m • ·) (β m)) : MixingAlong M X μ l := by
  refine mixingAlong_of_tendsto_observableCorrelation_of_dense_span
    ((HolderSpace.denseRange_toLp (μ := μ) (p := 2) ENNReal.ofNat_ne_top hθ).mono
      Submodule.subset_span) ?_
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  have hlim : Tendsto (fun m ↦ β m * ‖f‖ * ‖g‖) l (𝓝 0) := by
    simpa using (hβ.mul_const ‖f‖).mul_const ‖g‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h] with m hm
  rw [observableCorrelation_congr_ae (measurePreserving_smul m μ).quasiMeasurePreserving
    (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ _) (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ _)]
  simpa using hm f g

end Mixing

/-! ### Flows -/

section Flow

variable {ρ : ℝ → ℝ}

/-- The correlations of bounded `θ`-Hölder observables `f`, `g` for an action of `ℝ` are at most
`ρ t ‖f‖_θ ‖g‖_θ` at every time `t ≥ 0`, with `ρ t → 0` as `t → ∞`. -/
def HasCorrelationBound [VAdd ℝ X] (μ : Measure X) (θ : ℝ≥0) (ρ : ℝ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 0) ∧
    ∀ t, 0 ≤ t → ∀ f g : HolderSpace θ X ℂ, ‖flowCorrelation μ f g t‖ ≤ ρ t * ‖f‖ * ‖g‖

/-- An action of `ℝ` is *exponentially mixing* on `θ`-Hölder observables if there are `C` and
`κ > 0` with `‖flowCorrelation μ f g t‖ ≤ C ‖f‖_θ ‖g‖_θ exp (-κ t)` for all bounded `θ`-Hölder
`f`, `g` and all `t ≥ 0`. -/
def IsExponentiallyMixing [VAdd ℝ X] (μ : Measure X) (θ : ℝ≥0) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ t, 0 ≤ t → ∀ f g : HolderSpace θ X ℂ,
    ‖flowCorrelation μ f g t‖ ≤ C * ‖f‖ * ‖g‖ * Real.exp (-(κ * t))

section VAdd

variable [VAdd ℝ X] [VAdd ℝ Y]

theorem hasCorrelationBound_iff : HasCorrelationBound μ θ ρ ↔ Tendsto ρ atTop (𝓝 0) ∧
    ∀ t, 0 ≤ t → ∀ f g : HolderSpace θ X ℂ, ‖flowCorrelation μ f g t‖ ≤ ρ t * ‖f‖ * ‖g‖ :=
  Iff.rfl

/-- A correlation bound for a flow, in terms of its time-`t` maps. -/
theorem hasCorrelationBound_iff_isCorrelationBound : HasCorrelationBound μ θ ρ ↔
    Tendsto ρ atTop (𝓝 0) ∧ ∀ t, 0 ≤ t → IsCorrelationBound μ θ ((t : ℝ) +ᵥ · : X → X) (ρ t) := by
  simp only [hasCorrelationBound_iff, isCorrelationBound_iff,
    flowCorrelation_eq_observableCorrelation]

/-- A correlation bound for a flow bounds the correlations with each time-`t` map, `t ≥ 0`. -/
theorem HasCorrelationBound.isCorrelationBound (h : HasCorrelationBound (X := X) μ θ ρ) {t : ℝ}
    (ht : 0 ≤ t) : IsCorrelationBound μ θ (t +ᵥ · : X → X) (ρ t) :=
  (hasCorrelationBound_iff_isCorrelationBound.1 h).2 t ht

theorem isExponentiallyMixing_iff : IsExponentiallyMixing (X := X) μ θ ↔
    ∃ C κ : ℝ, 0 < κ ∧ ∀ t, 0 ≤ t → ∀ f g : HolderSpace θ X ℂ,
      ‖flowCorrelation μ f g t‖ ≤ C * ‖f‖ * ‖g‖ * Real.exp (-(κ * t)) :=
  Iff.rfl

/-- Exponential mixing is a correlation bound of the form `C exp (-κ t)` with `κ > 0`. -/
theorem isExponentiallyMixing_iff_exists_hasCorrelationBound : IsExponentiallyMixing (X := X) μ θ ↔
    ∃ C κ : ℝ, 0 < κ ∧ HasCorrelationBound (X := X) μ θ fun t ↦ C * Real.exp (-(κ * t)) := by
  refine exists₂_congr fun C κ ↦ and_congr_right fun hκ ↦ ?_
  rw [hasCorrelationBound_iff, and_iff_right (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun f g ↦ ?_
  rw [show C * ‖f‖ * ‖g‖ * Real.exp (-(κ * t)) = C * Real.exp (-(κ * t)) * ‖f‖ * ‖g‖ by ring]

/-- On a bounded space, a correlation bound for a positive exponent is a bound for all `θ`-Hölder
functions, with `‖f‖_θ = sup ‖f‖ + nnHolderNorm θ f`. -/
theorem hasCorrelationBound_iff_forall_memHolder [BoundedSpace X] (hθ : 0 < θ) :
    HasCorrelationBound (X := X) μ θ ρ ↔ Tendsto ρ atTop (𝓝 0) ∧
      ∀ t, 0 ≤ t → ∀ f g : X → ℂ, MemHolder θ f → MemHolder θ g →
        ‖flowCorrelation μ f g t‖ ≤
          ρ t * ((⨆ x, ‖f x‖) + nnHolderNorm θ f) * ((⨆ x, ‖g x‖) + nnHolderNorm θ g) := by
  simp only [hasCorrelationBound_iff_isCorrelationBound, isCorrelationBound_iff_forall_memHolder hθ,
    flowCorrelation_eq_observableCorrelation]

/-- **Larger exponents.** A correlation bound `ρ` for the exponent `θ` gives the bound `9 ρ` for
every larger exponent. In particular the rate of an exponential bound is unchanged. -/
theorem HasCorrelationBound.of_le (h : HasCorrelationBound (X := X) μ θ ρ) (hθ : θ ≤ θ') :
    HasCorrelationBound (X := X) μ θ' fun t ↦ 9 * ρ t :=
  hasCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul 9, fun _ ht ↦ (h.isCorrelationBound ht).of_le hθ⟩

/-- **Lipschitz factors.** If an action of `ℝ` on `X` has the correlation bound `ρ`, its image under
an equivariant `K`-Lipschitz map has the bound `max(1, K^θ)² ρ` for the same exponent. -/
theorem HasCorrelationBound.of_lipschitzWith [Nonempty X] [OpensMeasurableSpace Y]
    [MeasurableConstVAdd ℝ Y] (h : HasCorrelationBound (X := X) μ θ ρ) {π : X → Y} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (hμ : MeasurePreserving π μ ν)
    (hconj : ∀ (t : ℝ) x, π (t +ᵥ x) = t +ᵥ π x) :
    HasCorrelationBound (X := Y) ν θ fun t ↦ max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * ρ t :=
  hasCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2), fun t ht ↦
      (h.isCorrelationBound ht).of_lipschitzWith (measurable_const_vadd t) hπ hμ (hconj t)⟩

/-- **Conjugacies.** A correlation bound `ρ` passes through a measure-preserving equivariant
`K`-Lipschitz measurable equivalence, as the bound `max(1, K^θ)² ρ` for the same exponent. -/
theorem HasCorrelationBound.of_measurableEquiv [Nonempty X]
    (h : HasCorrelationBound (X := X) μ θ ρ) (e : X ≃ᵐ Y) {K : ℝ≥0} (he : LipschitzWith K e)
    (hμ : MeasurePreserving e μ ν) (hconj : ∀ (t : ℝ) x, e (t +ᵥ x) = t +ᵥ e x) :
    HasCorrelationBound (X := Y) ν θ fun t ↦ max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * ρ t :=
  hasCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2), fun t ht ↦
      (h.isCorrelationBound ht).of_measurableEquiv e he hμ (hconj t)⟩

omit [MetricSpace X] [VAdd ℝ X] in
/-- The image of the measure of an empty space is zero, so every action is exponentially mixing for
it. -/
private theorem isExponentiallyMixing_of_isEmpty [IsEmpty X] {π : X → Y}
    (hμ : MeasurePreserving π μ ν) : IsExponentiallyMixing (X := Y) ν θ := by
  have hν : ν = 0 := by rw [← hμ.map_eq, μ.eq_zero_of_isEmpty, Measure.map_zero]
  exact ⟨0, 1, one_pos, by simp [flowCorrelation_def, hν]⟩

/-- Exponential mixing passes to larger exponents. `HasCorrelationBound.of_le` gives the rate. -/
theorem IsExponentiallyMixing.of_le (h : IsExponentiallyMixing (X := X) μ θ) (hθ : θ ≤ θ') :
    IsExponentiallyMixing (X := X) μ θ' := by
  rw [isExponentiallyMixing_iff_exists_hasCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨9 * C, κ, hκ, by simpa only [mul_assoc] using h.of_le hθ⟩

/-- Exponential mixing passes to the image under an equivariant Lipschitz map, for the same
exponent. `HasCorrelationBound.of_lipschitzWith` gives the rate. -/
theorem IsExponentiallyMixing.of_lipschitzWith [OpensMeasurableSpace Y]
    [MeasurableConstVAdd ℝ Y] (h : IsExponentiallyMixing (X := X) μ θ) {π : X → Y} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (hμ : MeasurePreserving π μ ν)
    (hconj : ∀ (t : ℝ) x, π (t +ᵥ x) = t +ᵥ π x) : IsExponentiallyMixing (X := Y) ν θ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact isExponentiallyMixing_of_isEmpty hμ
  rw [isExponentiallyMixing_iff_exists_hasCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * C, κ, hκ, by
    simpa only [mul_assoc] using h.of_lipschitzWith hπ hμ hconj⟩

/-- Exponential mixing passes through a measure-preserving conjugacy by a Lipschitz measurable
equivalence, for the same exponent. No measurability of the action is needed.
`HasCorrelationBound.of_measurableEquiv` gives the rate. -/
theorem IsExponentiallyMixing.of_measurableEquiv (h : IsExponentiallyMixing (X := X) μ θ)
    (e : X ≃ᵐ Y) {K : ℝ≥0} (he : LipschitzWith K e) (hμ : MeasurePreserving e μ ν)
    (hconj : ∀ (t : ℝ) x, e (t +ᵥ x) = t +ᵥ e x) : IsExponentiallyMixing (X := Y) ν θ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact isExponentiallyMixing_of_isEmpty hμ
  rw [isExponentiallyMixing_iff_exists_hasCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * C, κ, hκ, by
    simpa only [mul_assoc] using h.of_measurableEquiv e he hμ hconj⟩

/-- **Bi-Lipschitz invariance.** Exponential mixing on `θ`-Hölder observables is invariant under
measure-preserving bi-Lipschitz conjugacy. -/
theorem _root_.MeasureTheory.MeasurePreserving.isExponentiallyMixing_iff {e : X ≃ᵐ Y}
    (hμ : MeasurePreserving e μ ν) {K K' : ℝ≥0} (he : LipschitzWith K e)
    (he' : LipschitzWith K' e.symm) (hconj : ∀ (t : ℝ) x, e (t +ᵥ x) = t +ᵥ e x) :
    IsExponentiallyMixing (X := Y) ν θ ↔ IsExponentiallyMixing (X := X) μ θ :=
  ⟨fun h ↦ h.of_measurableEquiv e.symm he' (hμ.symm e)
    fun t y ↦ by rw [MeasurableEquiv.symm_apply_eq, hconj, e.apply_symm_apply],
    fun h ↦ h.of_measurableEquiv e he hμ hconj⟩

/-- A flow with a correlation bound for one exponent `θ ≤ 1`, preserving a probability measure, is
mixing as `t → ∞`. -/
theorem HasCorrelationBound.addMixingAlong_atTop [BorelSpace X] [IsProbabilityMeasure μ]
    [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    (h : HasCorrelationBound (X := X) μ θ ρ) (hθ : θ ≤ 1) : AddMixingAlong ℝ X μ atTop :=
  addMixingAlong_of_isCorrelationBound hθ h.1
    ((eventually_ge_atTop 0).mono fun _ ht ↦ h.isCorrelationBound ht)

/-- An exponentially mixing flow preserving a probability measure is mixing as `t → ∞`. -/
theorem IsExponentiallyMixing.addMixingAlong_atTop [BorelSpace X] [IsProbabilityMeasure μ]
    [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    (h : IsExponentiallyMixing (X := X) μ θ) (hθ : θ ≤ 1) : AddMixingAlong ℝ X μ atTop := by
  obtain ⟨C, κ, -, h⟩ := isExponentiallyMixing_iff_exists_hasCorrelationBound.1 h
  exact h.addMixingAlong_atTop hθ

variable [OpensMeasurableSpace X] [IsProbabilityMeasure μ] [MeasurableConstVAdd ℝ X]

/-- **Smaller exponents.** A correlation bound `ρ` for an exponent at most `1` gives the bound
`52 max(ρ, ρ^(θ/2))` for every exponent `θ > 0`. -/
theorem HasCorrelationBound.of_pos (h : HasCorrelationBound (X := X) μ θ' ρ) (hθ' : θ' ≤ 1)
    (hθ₀ : 0 < θ) :
    HasCorrelationBound (X := X) μ θ fun t ↦ 52 * max (ρ t) (ρ t ^ ((θ : ℝ) / 2)) := by
  refine hasCorrelationBound_iff_isCorrelationBound.2 ⟨?_, fun t ht ↦
    (h.isCorrelationBound ht).of_pos (measurable_const_vadd t) hθ' hθ₀⟩
  have hpow := h.1.rpow_const (p := (θ : ℝ) / 2) (.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at hpow
  simpa using (h.1.max hpow).const_mul 52

/-- **Smaller exponents, exponential rate.** An exponential correlation bound with rate `κ` for an
exponent at most `1` gives one with rate `κ θ / 2` for every `θ ∈ (0, 2]`. -/
theorem HasCorrelationBound.exp_of_pos {C κ : ℝ} (hκ : 0 < κ)
    (h : HasCorrelationBound (X := X) μ θ' fun t ↦ C * Real.exp (-(κ * t))) (hθ' : θ' ≤ 1)
    (hθ₀ : 0 < θ) (hθ : θ ≤ 2) :
    HasCorrelationBound (X := X) μ θ fun t ↦
      52 * max C (C ^ ((θ : ℝ) / 2)) * Real.exp (-(κ * θ / 2 * t)) := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hC : 0 ≤ C := by simpa using (h.isCorrelationBound le_rfl).nonneg
  exact hasCorrelationBound_iff_isCorrelationBound.2
    ⟨Real.tendsto_const_mul_exp_neg_mul_atTop _ (by positivity), fun t ht ↦
      ((h.of_pos hθ' hθ₀).isCorrelationBound ht).mono (max_mul_exp_rpow_le hC hκ.le ht hθ)⟩

/-- **Independence of the exponent.** Exponential mixing on `θ`-Hölder observables does not depend
on the exponent `θ ∈ (0, 1]`. -/
theorem isExponentiallyMixing_iff_of_pos (hθ₀ : 0 < θ) (hθ : θ ≤ 1) (hθ₀' : 0 < θ')
    (hθ' : θ' ≤ 1) :
    IsExponentiallyMixing (X := X) μ θ ↔ IsExponentiallyMixing (X := X) μ θ' := by
  have key {η η' : ℝ≥0} (hη : η ≤ 1) (hη₀ : 0 < η') (hη' : η' ≤ 1)
      (h : IsExponentiallyMixing (X := X) μ η) : IsExponentiallyMixing (X := X) μ η' := by
    rw [isExponentiallyMixing_iff_exists_hasCorrelationBound] at h ⊢
    obtain ⟨C, κ, hκ, h⟩ := h
    exact ⟨_, κ * η' / 2, by positivity, h.exp_of_pos hκ hη hη₀ (hη'.trans one_le_two)⟩
  exact ⟨key hθ hθ₀' hθ', key hθ' hθ₀ hθ⟩

end VAdd

variable [AddAction ℝ X] [BorelSpace X] [IsProbabilityMeasure μ] [MeasurableConstVAdd ℝ X]
  [VAddInvariantMeasure ℝ X μ]

/-- **A rate of mixing implies mixing.** A measure-preserving flow with a correlation bound for one
exponent `θ ≤ 1` is mixing, in both directions of time. -/
theorem HasCorrelationBound.addMixingAlong_cocompact (h : HasCorrelationBound (X := X) μ θ ρ)
    (hθ : θ ≤ 1) : AddMixingAlong ℝ X μ (cocompact ℝ) := by
  refine addMixingAlong_of_isCorrelationBound hθ (h.1.comp (tendsto_norm_cocompact_atTop (E := ℝ)))
    (.of_forall fun t ↦ ?_)
  have hbound := h.isCorrelationBound (norm_nonneg t)
  rcases le_total 0 t with ht | ht
  · simpa only [Function.comp_apply, Real.norm_of_nonneg ht] using hbound
  · simp only [Function.comp_apply, Real.norm_of_nonpos ht] at hbound ⊢
    exact hbound.of_leftInverse (measurePreserving_vadd (-t) μ)
      (measurable_const_vadd t) fun x ↦ vadd_neg_vadd t x

/-- An exponentially mixing measure-preserving flow is mixing, in both directions of time. -/
theorem IsExponentiallyMixing.addMixingAlong_cocompact (h : IsExponentiallyMixing (X := X) μ θ)
    (hθ : θ ≤ 1) : AddMixingAlong ℝ X μ (cocompact ℝ) := by
  obtain ⟨C, κ, -, h⟩ := isExponentiallyMixing_iff_exists_hasCorrelationBound.1 h
  exact h.addMixingAlong_cocompact hθ

end Flow

/-! ### Maps -/

section Map

variable {ρ : ℕ → ℝ} {T : X → X} {T' : Y → Y}

/-- The correlations of bounded `θ`-Hölder observables `f`, `g` for a map `T` are at most
`ρ n ‖f‖_θ ‖g‖_θ` at every time `n`, with `ρ n → 0`. -/
def HasMapCorrelationBound (μ : Measure X) (T : X → X) (θ : ℝ≥0) (ρ : ℕ → ℝ) : Prop :=
  Tendsto ρ atTop (𝓝 0) ∧
    ∀ n, ∀ f g : HolderSpace θ X ℂ, ‖mapCorrelation μ T f g n‖ ≤ ρ n * ‖f‖ * ‖g‖

/-- A map `T` is *exponentially mixing* on `θ`-Hölder observables if there are `C` and `κ > 0` with
`‖mapCorrelation μ T f g n‖ ≤ C ‖f‖_θ ‖g‖_θ exp (-κ n)` for all bounded `θ`-Hölder `f`, `g` and all
`n`. -/
def IsExponentiallyMixingMap (μ : Measure X) (T : X → X) (θ : ℝ≥0) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) (f g : HolderSpace θ X ℂ),
    ‖mapCorrelation μ T f g n‖ ≤ C * ‖f‖ * ‖g‖ * Real.exp (-(κ * n))

theorem hasMapCorrelationBound_iff : HasMapCorrelationBound μ T θ ρ ↔ Tendsto ρ atTop (𝓝 0) ∧
    ∀ n, ∀ f g : HolderSpace θ X ℂ, ‖mapCorrelation μ T f g n‖ ≤ ρ n * ‖f‖ * ‖g‖ :=
  Iff.rfl

/-- A correlation bound for a map, in terms of its iterates. -/
theorem hasMapCorrelationBound_iff_isCorrelationBound : HasMapCorrelationBound μ T θ ρ ↔
    Tendsto ρ atTop (𝓝 0) ∧ ∀ n, IsCorrelationBound μ θ T^[n] (ρ n) := by
  simp only [hasMapCorrelationBound_iff, isCorrelationBound_iff,
    mapCorrelation_eq_observableCorrelation]

/-- On a bounded space, a correlation bound of a map for a positive exponent is a bound for all
`θ`-Hölder functions, with `‖f‖_θ = sup ‖f‖ + nnHolderNorm θ f`. -/
theorem hasMapCorrelationBound_iff_forall_memHolder [BoundedSpace X] (hθ : 0 < θ) :
    HasMapCorrelationBound μ T θ ρ ↔ Tendsto ρ atTop (𝓝 0) ∧
      ∀ n, ∀ f g : X → ℂ, MemHolder θ f → MemHolder θ g →
        ‖mapCorrelation μ T f g n‖ ≤
          ρ n * ((⨆ x, ‖f x‖) + nnHolderNorm θ f) * ((⨆ x, ‖g x‖) + nnHolderNorm θ g) := by
  simp only [hasMapCorrelationBound_iff_isCorrelationBound,
    isCorrelationBound_iff_forall_memHolder hθ, mapCorrelation_eq_observableCorrelation]

/-- A correlation bound for a map bounds the correlations with each iterate. -/
theorem HasMapCorrelationBound.isCorrelationBound (h : HasMapCorrelationBound μ T θ ρ) (n : ℕ) :
    IsCorrelationBound μ θ T^[n] (ρ n) :=
  (hasMapCorrelationBound_iff_isCorrelationBound.1 h).2 n

theorem isExponentiallyMixingMap_iff : IsExponentiallyMixingMap μ T θ ↔
    ∃ C κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) (f g : HolderSpace θ X ℂ),
      ‖mapCorrelation μ T f g n‖ ≤ C * ‖f‖ * ‖g‖ * Real.exp (-(κ * n)) :=
  Iff.rfl

/-- Exponential mixing of a map is a correlation bound of the form `C exp (-κ n)` with `κ > 0`. -/
theorem isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound :
    IsExponentiallyMixingMap μ T θ ↔
      ∃ C κ : ℝ, 0 < κ ∧ HasMapCorrelationBound μ T θ fun n ↦ C * Real.exp (-(κ * n)) := by
  refine exists₂_congr fun C κ ↦ and_congr_right fun hκ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ C * Real.exp (-(κ * n))) atTop (𝓝 0) :=
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).comp tendsto_natCast_atTop_atTop
  rw [hasMapCorrelationBound_iff, and_iff_right hlim]
  refine forall_congr' fun n ↦ forall₂_congr fun f g ↦ ?_
  rw [show C * ‖f‖ * ‖g‖ * Real.exp (-(κ * n)) = C * Real.exp (-(κ * n)) * ‖f‖ * ‖g‖ by ring]

/-- A correlation bound `ρ` of a map for the exponent `θ` gives the bound `9 ρ` for every larger
exponent. -/
theorem HasMapCorrelationBound.of_le (h : HasMapCorrelationBound μ T θ ρ) (hθ : θ ≤ θ') :
    HasMapCorrelationBound μ T θ' fun n ↦ 9 * ρ n :=
  hasMapCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul 9, fun n ↦ (h.isCorrelationBound n).of_le hθ⟩

/-- If a map has the correlation bound `ρ`, its image under a `K`-Lipschitz semiconjugacy has the
bound `max(1, K^θ)² ρ` for the same exponent. -/
theorem HasMapCorrelationBound.of_lipschitzWith [Nonempty X] [OpensMeasurableSpace Y]
    (h : HasMapCorrelationBound μ T θ ρ) (hT' : Measurable T') {π : X → Y} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (hμ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T T') :
    HasMapCorrelationBound ν T' θ fun n ↦ max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * ρ n :=
  hasMapCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2), fun n ↦
      (h.isCorrelationBound n).of_lipschitzWith (hT'.iterate n) hπ hμ (hconj.iterate_right n)⟩

/-- If a map has the correlation bound `ρ`, its image under a measure-preserving conjugacy by a
`K`-Lipschitz measurable equivalence has the bound `max(1, K^θ)² ρ` for the same exponent. -/
theorem HasMapCorrelationBound.of_measurableEquiv [Nonempty X] (h : HasMapCorrelationBound μ T θ ρ)
    (e : X ≃ᵐ Y) {K : ℝ≥0} (he : LipschitzWith K e) (hμ : MeasurePreserving e μ ν)
    (hconj : Function.Semiconj e T T') :
    HasMapCorrelationBound ν T' θ fun n ↦ max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * ρ n :=
  hasMapCorrelationBound_iff_isCorrelationBound.2
    ⟨by simpa using h.1.const_mul (max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2), fun n ↦
      (h.isCorrelationBound n).of_measurableEquiv e he hμ (hconj.iterate_right n)⟩

omit [MetricSpace X] in
/-- The image of the measure of an empty space is zero, so every map is exponentially mixing for
it. -/
private theorem isExponentiallyMixingMap_of_isEmpty [IsEmpty X] {π : X → Y}
    (hμ : MeasurePreserving π μ ν) : IsExponentiallyMixingMap ν T' θ := by
  have hν : ν = 0 := by rw [← hμ.map_eq, μ.eq_zero_of_isEmpty, Measure.map_zero]
  exact ⟨0, 1, one_pos, by simp [mapCorrelation_def, hν]⟩

/-- Exponential mixing of a map passes to larger exponents. `HasMapCorrelationBound.of_le` gives the
rate. -/
theorem IsExponentiallyMixingMap.of_le (h : IsExponentiallyMixingMap μ T θ) (hθ : θ ≤ θ') :
    IsExponentiallyMixingMap μ T θ' := by
  rw [isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨9 * C, κ, hκ, by simpa only [mul_assoc] using h.of_le hθ⟩

/-- Exponential mixing of a map passes to its image under a Lipschitz semiconjugacy, for the same
exponent. `HasMapCorrelationBound.of_lipschitzWith` gives the rate. -/
theorem IsExponentiallyMixingMap.of_lipschitzWith [OpensMeasurableSpace Y]
    (h : IsExponentiallyMixingMap μ T θ) (hT' : Measurable T') {π : X → Y} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (hμ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T T') :
    IsExponentiallyMixingMap ν T' θ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact isExponentiallyMixingMap_of_isEmpty hμ
  rw [isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * C, κ, hκ, by
    simpa only [mul_assoc] using h.of_lipschitzWith hT' hπ hμ hconj⟩

/-- Exponential mixing of a map passes through a measure-preserving conjugacy by a Lipschitz
measurable equivalence, for the same exponent. No measurability of the maps is needed.
`HasMapCorrelationBound.of_measurableEquiv` gives the rate. -/
theorem IsExponentiallyMixingMap.of_measurableEquiv (h : IsExponentiallyMixingMap μ T θ)
    (e : X ≃ᵐ Y) {K : ℝ≥0} (he : LipschitzWith K e) (hμ : MeasurePreserving e μ ν)
    (hconj : Function.Semiconj e T T') : IsExponentiallyMixingMap ν T' θ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact isExponentiallyMixingMap_of_isEmpty hμ
  rw [isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound] at h ⊢
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨max 1 ((K : ℝ) ^ (θ : ℝ)) ^ 2 * C, κ, hκ, by
    simpa only [mul_assoc] using h.of_measurableEquiv e he hμ hconj⟩

/-- Exponential mixing of a map on `θ`-Hölder observables is invariant under measure-preserving
bi-Lipschitz conjugacy. -/
theorem _root_.MeasureTheory.MeasurePreserving.isExponentiallyMixingMap_iff {e : X ≃ᵐ Y}
    (hμ : MeasurePreserving e μ ν) {K K' : ℝ≥0} (he : LipschitzWith K e)
    (he' : LipschitzWith K' e.symm) (hconj : Function.Semiconj e T T') :
    IsExponentiallyMixingMap ν T' θ ↔ IsExponentiallyMixingMap μ T θ :=
  ⟨fun h ↦ h.of_measurableEquiv e.symm he' (hμ.symm e)
    fun y ↦ by rw [MeasurableEquiv.symm_apply_eq, hconj, e.apply_symm_apply],
    fun h ↦ h.of_measurableEquiv e he hμ hconj⟩

variable [OpensMeasurableSpace X] [IsProbabilityMeasure μ]

/-- A correlation bound `ρ` of a map for an exponent at most `1` gives the bound
`52 max(ρ, ρ^(θ/2))` for every exponent `θ > 0`. -/
theorem HasMapCorrelationBound.of_pos (h : HasMapCorrelationBound μ T θ' ρ) (hT : Measurable T)
    (hθ' : θ' ≤ 1) (hθ₀ : 0 < θ) :
    HasMapCorrelationBound μ T θ fun n ↦ 52 * max (ρ n) (ρ n ^ ((θ : ℝ) / 2)) := by
  refine hasMapCorrelationBound_iff_isCorrelationBound.2
    ⟨?_, fun n ↦ (h.isCorrelationBound n).of_pos (hT.iterate n) hθ' hθ₀⟩
  have hpow := h.1.rpow_const (p := (θ : ℝ) / 2) (.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at hpow
  simpa using (h.1.max hpow).const_mul 52

/-- An exponential correlation bound of a map with rate `κ` for an exponent at most `1` gives one
with rate `κ θ / 2` for every `θ ∈ (0, 2]`. -/
theorem HasMapCorrelationBound.exp_of_pos {C κ : ℝ} (hκ : 0 < κ)
    (h : HasMapCorrelationBound μ T θ' fun n ↦ C * Real.exp (-(κ * n))) (hT : Measurable T)
    (hθ' : θ' ≤ 1) (hθ₀ : 0 < θ) (hθ : θ ≤ 2) :
    HasMapCorrelationBound μ T θ fun n ↦
      52 * max C (C ^ ((θ : ℝ) / 2)) * Real.exp (-(κ * θ / 2 * n)) := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hC : 0 ≤ C := by simpa using (h.isCorrelationBound 0).nonneg
  exact hasMapCorrelationBound_iff_isCorrelationBound.2
    ⟨(Real.tendsto_const_mul_exp_neg_mul_atTop _ (by positivity)).comp
      tendsto_natCast_atTop_atTop,
    fun n ↦ ((h.of_pos hT hθ' hθ₀).isCorrelationBound n).mono
      (max_mul_exp_rpow_le hC hκ.le n.cast_nonneg hθ)⟩

/-- Exponential mixing of a map on `θ`-Hölder observables does not depend on the exponent
`θ ∈ (0, 1]`. -/
theorem isExponentiallyMixingMap_iff_of_pos (hT : Measurable T) (hθ₀ : 0 < θ) (hθ : θ ≤ 1)
    (hθ₀' : 0 < θ') (hθ' : θ' ≤ 1) :
    IsExponentiallyMixingMap μ T θ ↔ IsExponentiallyMixingMap μ T θ' := by
  have key {η η' : ℝ≥0} (hη : η ≤ 1) (hη₀ : 0 < η') (hη' : η' ≤ 1)
      (h : IsExponentiallyMixingMap μ T η) : IsExponentiallyMixingMap μ T η' := by
    rw [isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound] at h ⊢
    obtain ⟨C, κ, hκ, h⟩ := h
    exact ⟨_, κ * η' / 2, by positivity, h.exp_of_pos hκ hT hη hη₀ (hη'.trans one_le_two)⟩
  exact ⟨key hθ hθ₀' hθ', key hθ' hθ₀ hθ⟩

omit [OpensMeasurableSpace X] in
/-- A measure-preserving map with a correlation bound for one exponent `θ ≤ 1` is mixing. -/
theorem HasMapCorrelationBound.mixingAlong [BorelSpace X] (h : HasMapCorrelationBound μ T θ ρ)
    (hT : MeasurePreserving T μ μ) (hθ : θ ≤ 1) :
    MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop) := by
  have : MeasurableSMul (IterateMulAct T) X := measurableSMul_iterateMulAct.2 hT.measurable
  have := hT.smulInvariantMeasure_iterateMulAct
  refine mixingAlong_of_isCorrelationBound hθ (β := fun m ↦ ρ m.val) ?_ ?_
  · exact tendsto_map'_iff.2 h.1
  · exact eventually_map.2 (.of_forall h.isCorrelationBound)

omit [OpensMeasurableSpace X] in
/-- An exponentially mixing measure-preserving map is mixing. -/
theorem IsExponentiallyMixingMap.mixingAlong [BorelSpace X] (h : IsExponentiallyMixingMap μ T θ)
    (hT : MeasurePreserving T μ μ) (hθ : θ ≤ 1) :
    MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop) := by
  obtain ⟨C, κ, -, h⟩ := isExponentiallyMixingMap_iff_exists_hasMapCorrelationBound.1 h
  exact h.mixingAlong hT hθ

end Map

end TauCeti
