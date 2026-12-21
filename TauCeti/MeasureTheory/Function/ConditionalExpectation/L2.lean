/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Order.Filter.Extr
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Orthogonality of the conditional expectation in `L²`

For functions with values in a real inner product space, the residual `g - μ[g | m]` of an
integrable `g` is orthogonal to every `m`-measurable `f`: `∫ ⟪f, g - μ[g | m]⟫ = 0`. For square
integrable functions and a finite measure this gives the Pythagorean identity

`∫ ‖f - g‖² = ∫ ‖f - μ[g | m]‖² + ∫ ‖μ[g | m] - g‖²`

for every square integrable `m`-measurable `f`, so `μ[g | m]` is the best `L²` approximation of
`g` by `m`-measurable functions. The identity already holds almost everywhere conditionally on `m`,
with `μ[· | m]` in place of the integrals. Written with lower integrals of `‖·‖ₑ ^ 2`, the identity
holds in `[0, ∞]` for every integrable `g` and every `m`-measurable `f`, with no square
integrability: the left side is infinite exactly when one of the two terms on the right is. Mathlib
states the projection property for classes in `L²` with `MeasureTheory.condExpL2`; these are the
forms for functions and the pointwise conditional expectation `μ[g | m]`, which is how least-squares
objectives in probability are written.

Such an identity typically shows that a least-squares objective in `g(Y)` is the mean squared
distance to a fixed `k(Y)` plus a constant; the last result turns this into the statement that the
minimizers are exactly the functions equal to `k` almost everywhere for the law of `Y`.

## Main results

* `TauCeti.MeasureTheory.integral_inner_sub_condExp`: the residual of the conditional expectation
  is orthogonal to every `m`-measurable function.
* `TauCeti.MeasureTheory.condExp_norm_sub_sq_ae_eq_add_condExp`: the conditional Pythagorean
  identity `μ[‖f - g‖² | m] = ‖f - μ[g | m]‖² + μ[‖μ[g | m] - g‖² | m]`.
* `TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp`: the Pythagorean identity for the
  conditional expectation.
* `TauCeti.MeasureTheory.forall_integral_norm_sub_sq_le_iff_ae_eq_condExp`: a square integrable
  `m`-measurable `f` is a best approximation of `g` if and only if `f = μ[g | m]` almost
  everywhere.
* `TauCeti.MeasureTheory.lintegral_eNorm_sub_sq_eq_add_condExp`: the same identity in `[0, ∞]`,
  for an integrable `g`.
* `TauCeti.MeasureTheory.isMinOn_iff_ae_eq_of_eq_integral_add`: a functional equal to the mean
  squared distance between `g(Y)` and `k(Y)` plus a constant is minimized exactly at the functions
  equal to `k` almost everywhere for the law of `Y`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

section Orthogonality

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Orthogonality of the conditional-expectation residual.** If `f` is a.e. `m`-measurable and
`g` is integrable, with values in a real inner product space, then the residual `g - μ[g | m]` is
orthogonal to `f`: `∫ ⟪f, g - μ[g | m]⟫ = 0`. No integrability of the inner product is assumed:
without it the integral is `0` by convention. This is
`TauCeti.MeasureTheory.integral_bilin_sub_condExp` for the inner product; for real-valued
functions it is `TauCeti.MeasureTheory.integral_mul_sub_condExp`. -/
theorem integral_inner_sub_condExp (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hg : Integrable g μ) :
    ∫ ω, inner ℝ (f ω) (g ω - μ[g | m] ω) ∂μ = 0 :=
  integral_bilin_sub_condExp (innerSL ℝ) hm hf hg

/-- **Conditional Pythagoras identity.** For a finite measure, a square integrable `g` and a square
integrable a.e. `m`-measurable `f`, with values in a real inner product space,
`μ[‖f - g‖² | m] = ‖f - μ[g | m]‖² + μ[‖μ[g | m] - g‖² | m]` almost everywhere. For `f = 0` this
splits the conditional second moment of `g` into the squared norm of its conditional mean and its
conditional variance. -/
theorem condExp_norm_sub_sq_ae_eq_add_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    μ[fun ω ↦ ‖f ω - g ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2 + μ[fun ω ↦ ‖μ[g | m] ω - g ω‖ ^ 2 | m] ω := by
  have hc : MemLp (μ[g | m]) 2 μ := hg.condExp one_le_two
  have ha : MemLp (fun ω ↦ f ω - μ[g | m] ω) 2 μ := hf₂.sub hc
  have hb : MemLp (fun ω ↦ μ[g | m] ω - g ω) 2 μ := hc.sub hg
  have ham : AEStronglyMeasurable[m] (fun ω ↦ f ω - μ[g | m] ω) μ :=
    hf.sub stronglyMeasurable_condExp.aestronglyMeasurable
  have hab : Integrable (fun ω ↦ innerSL ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω)) μ :=
    memLp_one_iff_integrable.1 <| ha.of_bilin (fun u v ↦ innerSL ℝ u v) 1 hb continuous_inner
      (.of_forall fun ω ↦ by simpa only [innerSL_apply_apply, one_mul] using
        nnNorm_inner_le_nnNorm _ _)
  have hsplit : (fun ω ↦ ‖f ω - g ω‖ ^ 2) = (fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2) +
      (2 : ℝ) • (fun ω ↦ innerSL ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω)) +
      fun ω ↦ ‖μ[g | m] ω - g ω‖ ^ 2 := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have h₁ := ha.integrable_norm_pow two_ne_zero
  have h₂ := hab.smul (2 : ℝ)
  -- The first term is `m`-measurable, and the cross term vanishes since `μ[μ[g | m] - g | m] = 0`.
  have hfirst : μ[fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2 :=
    condExp_of_aestronglyMeasurable' hm ((continuous_norm.pow 2).comp_aestronglyMeasurable ham) h₁
  have hres : μ[fun ω ↦ μ[g | m] ω - g ω | m] =ᵐ[μ] 0 := by
    refine (condExp_sub integrable_condExp (hg.integrable one_le_two) m).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  rw [hsplit]
  filter_upwards [condExp_add (h₁.add h₂) (hb.integrable_norm_pow two_ne_zero) m,
    condExp_add h₁ h₂ m, hfirst, hres, condExp_smul (2 : ℝ)
      (fun ω ↦ innerSL ℝ (f ω - μ[g | m] ω) (μ[g | m] ω - g ω)) m,
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) ham hab (hb.integrable one_le_two)]
    with ω h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₃, Pi.add_apply, h₄, Pi.add_apply, h₅, h₇, Pi.smul_apply, h₈, h₆, Pi.zero_apply, map_zero,
    smul_zero, add_zero]

/-- **Pythagoras for the conditional expectation.** For a finite measure, a square integrable `g`
and a square integrable a.e. `m`-measurable `f`, with values in a real inner product space,
`∫ ‖f - g‖² = ∫ ‖f - μ[g | m]‖² + ∫ ‖μ[g | m] - g‖²`. So `μ[g | m]` minimizes the mean squared
distance to `g` among square integrable `m`-measurable functions. -/
theorem integral_norm_sub_sq_eq_add_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ =
      ∫ ω, ‖f ω - μ[g | m] ω‖ ^ 2 ∂μ + ∫ ω, ‖μ[g | m] ω - g ω‖ ^ 2 ∂μ := by
  have h : Integrable (fun ω ↦ ‖f ω - μ[g | m] ω‖ ^ 2) μ :=
    (hf₂.sub (hg.condExp one_le_two)).integrable_norm_pow two_ne_zero
  rw [← integral_condExp hm, integral_congr_ae (condExp_norm_sub_sq_ae_eq_add_condExp hm hf hf₂ hg),
    integral_add h integrable_condExp, integral_condExp hm]

/-- **The conditional expectation is the unique best `L²` approximation.** For a finite measure and
a square integrable `g` with values in a real inner product space, a square integrable a.e.
`m`-measurable `f` has the least mean squared distance to `g` among all square integrable
`m`-measurable functions if and only if `f = μ[g | m]` almost everywhere. -/
theorem forall_integral_norm_sub_sq_le_iff_ae_eq_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {f g : Ω → E} (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∀ h : Ω → E, StronglyMeasurable[m] h → MemLp h 2 μ →
      ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖h ω - g ω‖ ^ 2 ∂μ) ↔ f =ᵐ[μ] μ[g | m] := by
  have hc : MemLp (μ[g | m]) 2 μ := hg.condExp one_le_two
  constructor
  · intro h
    have hle := h _ stronglyMeasurable_condExp hc
    rw [integral_norm_sub_sq_eq_add_condExp hm hf hf₂ hg, add_le_iff_nonpos_left] at hle
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity)
      ((hf₂.sub hc).integrable_norm_pow two_ne_zero)).1
      (hle.antisymm (integral_nonneg fun ω ↦ by positivity))
    filter_upwards [h0] with ω hω
    simpa [sub_eq_zero] using hω
  · intro h k hk hk₂
    have hfc : ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ = ∫ ω, ‖μ[g | m] ω - g ω‖ ^ 2 ∂μ :=
      integral_congr_ae (h.mono fun ω hω ↦ by simp only [hω])
    rw [hfc, integral_norm_sub_sq_eq_add_condExp hm hk.aestronglyMeasurable hk₂ hg]
    exact le_add_of_nonneg_left (integral_nonneg fun ω ↦ by positivity)

/-- **Pythagoras for the conditional expectation, in `[0, ∞]`.** For a finite measure, an
integrable `g` and an a.e. `m`-measurable `f`, with values in a complete real inner product space,
`∫⁻ ‖f - g‖ₑ² = ∫⁻ ‖f - μ[g | m]‖ₑ² + ∫⁻ ‖μ[g | m] - g‖ₑ²`. No square integrability is assumed:
the left side is infinite exactly when one of the terms on the right is. -/
theorem lintegral_eNorm_sub_sq_eq_add_condExp [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f g : Ω → E}
    (hf : AEStronglyMeasurable[m] f μ) (hg : Integrable g μ) :
    ∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω, ‖f ω - μ[g | m] ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, ‖μ[g | m] ω - g ω‖ₑ ^ 2 ∂μ := by
  have hc : AEStronglyMeasurable[m] (μ[g | m]) μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have hF : AEStronglyMeasurable[m] (f - μ[g | m]) μ := hf.sub hc
  have hG : AEStronglyMeasurable (μ[g | m] - g) μ := (hc.mono hm).sub hg.1
  have hFG : AEStronglyMeasurable (f - g) μ := (hf.mono hm).sub hg.1
  have hsum : (f - μ[g | m]) + (μ[g | m] - g) = f - g := by abel
  by_cases hfin : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂μ < ∞
  · -- `f - g ∈ L²`, so `f - μ[g | m] = μ[f - g | m]` and `μ[g | m] - g` are in `L²`, and the
    -- second is conditionally centred
    have hfg : MemLp (f - g) 2 μ := hFG.memLp_two_iff_lintegral_enorm_sq_lt_top.2 hfin
    have hfi : Integrable f μ := by simpa using (hfg.integrable one_le_two).add hg
    have hce : μ[f - g | m] =ᵐ[μ] f - μ[g | m] := by
      filter_upwards [condExp_sub hfi hg m, condExp_of_aestronglyMeasurable' hm hf hfi]
        with ω h h'
      rw [h, Pi.sub_apply, Pi.sub_apply, h']
    have hF₂ : MemLp (f - μ[g | m]) 2 μ := (hfg.condExp one_le_two).ae_eq hce
    have hG₂ : MemLp (μ[g | m] - g) 2 μ := by
      have h := hfg.sub hF₂
      rwa [← hsum, add_sub_cancel_left] at h
    have hG0 : μ[μ[g | m] - g | m] =ᵐ[μ] 0 := by
      have h := condExp_neg (μ := μ) (m := m) (g - μ[g | m])
      rw [neg_sub] at h
      filter_upwards [h, condExp_sub_condExp (μ := μ) m g] with ω h₁ h₂
      simp [h₁, h₂]
    have h := eLpNorm_add_sq_eq_of_condExp_eq_zero ℝ hm hF hF₂ (hG₂.integrable one_le_two) hG₂ hG0
    rwa [hsum, eLpNorm_two_sq_eq_lintegral hFG, eLpNorm_two_sq_eq_lintegral (hF.mono hm),
      eLpNorm_two_sq_eq_lintegral hG] at h
  · -- if both terms on the right were finite, then `f - g ∈ L²` and the left side would be finite
    rw [not_lt, top_le_iff] at hfin
    rw [hfin, eq_comm, ENNReal.add_eq_top]
    by_contra! h
    have hF₂ : MemLp (f - μ[g | m]) 2 μ :=
      (hF.mono hm).memLp_two_iff_lintegral_enorm_sq_lt_top.2 h.1.lt_top
    have hG₂ : MemLp (μ[g | m] - g) 2 μ := hG.memLp_two_iff_lintegral_enorm_sq_lt_top.2 h.2.lt_top
    exact (hFG.memLp_two_iff_lintegral_enorm_sq_lt_top.1 (hsum ▸ hF₂.add hG₂)).ne hfin

end Orthogonality

section LeastSquares

variable {Ω α F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α]
  [NormedAddCommGroup F] [MeasurableSpace F] [MeasurableEq F]

/-- **Minimizers of a least-squares objective.** Let `Y` be measurable and `k` measurable with
`k(Y)` square integrable. If a functional `J` of measurable `g` with `g(Y)` square integrable
differs by a constant `C` from the mean squared distance `∫ ‖g(Y) - k(Y)‖²`, then a measurable
`f` with `f(Y)` square integrable minimizes `J` among all such `g` if and only if `f = k` almost
everywhere for the law of `Y`. -/
theorem isMinOn_iff_ae_eq_of_eq_integral_add {Y : Ω → α} (hY : Measurable Y)
    {J : (α → F) → ℝ} {C : ℝ} {f k : α → F} (hk : Measurable k)
    (hkY : MemLp (fun ω ↦ k (Y ω)) 2 P) (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (Y ω)) 2 P)
    (hJ : ∀ g, Measurable g → MemLp (fun ω ↦ g (Y ω)) 2 P →
      J g = ∫ ω, ‖g (Y ω) - k (Y ω)‖ ^ 2 ∂P + C) :
    IsMinOn J {g | Measurable g ∧ MemLp (fun ω ↦ g (Y ω)) 2 P} f ↔ f =ᵐ[P.map Y] k := by
  have hint : Integrable (fun ω ↦ ‖f (Y ω) - k (Y ω)‖ ^ 2) P :=
    (hfY.sub hkY).integrable_norm_pow two_ne_zero
  have hzero : ∫ ω, ‖f (Y ω) - k (Y ω)‖ ^ 2 ∂P = 0 ↔ f =ᵐ[P.map Y] k := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
    refine Iff.trans ?_ (ae_map_iff hY.aemeasurable (measurableSet_eq_fun hf hk)).symm
    simp [Filter.EventuallyEq, sub_eq_zero]
  rw [isMinOn_iff, ← hzero]
  constructor
  · intro h
    have hle := h k ⟨hk, hkY⟩
    rw [hJ f hf hfY, hJ k hk hkY] at hle
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, zero_add,
      add_le_iff_nonpos_left] at hle
    exact le_antisymm hle (integral_nonneg fun _ ↦ by positivity)
  · intro h g ⟨hg, hgY⟩
    rw [hJ f hf hfY, hJ g hg hgY, h, zero_add, le_add_iff_nonneg_left]
    exact integral_nonneg fun _ ↦ by positivity

end LeastSquares

end MeasureTheory

end TauCeti
