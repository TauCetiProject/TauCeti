/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Hilbert transform of even and odd functions

Folding the truncated integral `π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy` at the origin gives
integrals over the positive half-line only. For `x ≥ 0`, if the truncations at `x` converge
absolutely, the principal value at `x` is the limit as `ε → 0⁺` of

`π⁻¹ ∫_{y > 0, |x - y| > ε} (f(y) / (x - y) + f(-y) / (x + y)) dy`

(`TauCeti.hasHilbertTransformAt_iff_tendsto_fold`): the part of the truncation over `y < 0`,
reflected, differs from the integral of `f(-y) / (x + y)` over the same set only across the gap
`[x - ε, x + ε]`, where it tends to `0`. For an even function the folded integrand is
`2x f(y) / (x² - y²)`, for an odd function `2y f(y) / (x² - y²)`. With the reflection
`H[f(-·)](x) = -H f(-x)` this gives, at every real `x` at which the truncations converge
absolutely (for instance for `f ∈ Lᵖ`, `1 ≤ p < ∞`, at every `x`),

* `H f(x) = (2x/π) p.v. ∫_0^∞ f(y) / (x² - y²) dy` for even `f`,
* `H f(x) = (2/π) p.v. ∫_0^∞ y f(y) / (x² - y²) dy` for odd `f`,

the principal values taken at `y = |x|`. At `x = 0` the first says `H f(0) = 0` and the second
`H f(0) = -(2/π) lim_{ε→0⁺} ∫_ε^∞ f(y) / y dy`.

## Main results

* `TauCeti.hasHilbertTransformAt_iff_tendsto_fold`: the folded form of the principal value at
  `x ≥ 0`, for every `f` whose truncations at `x` converge absolutely.
* `TauCeti.hasHilbertTransformAt_iff_of_even`: the principal value of an even function.
* `TauCeti.hasHilbertTransformAt_iff_of_odd`: the principal value of an odd function.

## References

* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, §4.6, (4.82),
  p. 157.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Hilbert/Algebra.lean` (`hasHilbertTransformAt_iff_of_even`,
  `hasHilbertTransformAt_iff_of_odd`), whose statements are followed here; the reflection step
  follows `hilbertTruncated_comp_neg` of `SFIT/Hilbert/Basic/PrincipalValue.lean` there.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncation of the reflected function is minus the reflected truncation:
`H^{(ε)}[f(-·)](x) = -H^{(ε)} f(-x)`. -/
private theorem hilbertTruncated_comp_neg (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (fun y ↦ f (-y)) ε x = -hilbertTruncated f ε (-x) := by
  rw [hilbertTruncated_def, hilbertTruncated_def, ← smul_neg,
    ← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
    ← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),
    ← integral_neg_eq_self _ volume, ← integral_neg]
  congr 2
  funext y
  simp only [indicator_apply, mem_ofPred_eq, sub_neg_eq_add, show -x - y = -(x + y) by ring,
    abs_neg, inv_neg, neg_smul]
  split_ifs <;> simp

/-- The principal value of the reflected function at `x` is minus the principal value at `-x`. -/
private theorem hasHilbertTransformAt_comp_neg_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt (fun y ↦ f (-y)) (-L) x ↔ HasHilbertTransformAt f L (-x) := by
  simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_comp_neg]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- For `x ≥ 0`, if the truncated integral at `x` converges absolutely, the truncation minus the
folded integral is the difference of the integrals of `f(-y) / (x + y)` over
`{y > 0, |x + y| > ε}` and over `{y > 0, |x - y| > ε}`. -/
private theorem hilbertTruncated_sub_setIntegral_fold {f : ℝ → E} {x ε : ℝ} (hx : 0 ≤ x)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated f ε x - Real.pi⁻¹ • ∫ y in {y : ℝ | 0 < y ∧ ε < |x - y|},
        ((x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y)) =
      Real.pi⁻¹ • ((∫ y in Ioi 0, {y : ℝ | ε < |x + y|}.indicator
          (fun y ↦ (x + y)⁻¹ • f (-y)) y) -
        ∫ y in Ioi 0, {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x + y)⁻¹ • f (-y)) y) := by
  set S := {y : ℝ | ε < |x - y|}
  set S' := {y : ℝ | ε < |x + y|}
  set φ : ℝ → E := fun y ↦ (x - y)⁻¹ • f y
  set ψ : ℝ → E := fun y ↦ (x + y)⁻¹ • f (-y)
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  -- The reflected truncated integrand is the indicator of `S'` times `ψ`.
  have hneg (y : ℝ) : S.indicator φ (-y) = S'.indicator ψ y := by
    simp only [S, S', φ, ψ, indicator_apply, mem_ofPred_eq, sub_neg_eq_add]
  have hg : Integrable (S.indicator φ) := (integrable_indicator_iff hS).2 hf
  -- On `(0, ∞)`, `S ⊆ S'`, as `|x - y| ≤ x + y` there.
  have hSS' (y : ℝ) (hy : 0 < y) : S.indicator (S'.indicator ψ) y = S.indicator ψ y := by
    by_cases h : y ∈ S
    · have h' : y ∈ S' := by
        simp only [S, S', mem_ofPred_eq, abs_of_pos (by linarith : 0 < x + y)] at h ⊢
        exact h.trans_le (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h']
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hψ : IntegrableOn (S.indicator ψ) (Ioi 0) :=
    (((by simpa only [hneg] using hg.comp_neg.integrableOn :
      IntegrableOn (S'.indicator ψ) (Ioi 0)).indicator hS).congr_fun hSS' measurableSet_Ioi)
  have hT : {y : ℝ | 0 < y ∧ ε < |x - y|} = Ioi 0 ∩ S := by ext; simp [S]
  rw [hilbertTruncated_def, ← integral_indicator hS,
    integral_eq_setIntegral_Ioi_add_comp_neg hg, hT, ← setIntegral_indicator hS,
    integral_add hg.integrableOn hg.comp_neg.integrableOn, indicator_add,
    integral_add hg.integrableOn hψ, ← smul_sub]
  simp only [hneg]
  rw [add_sub_add_left_eq_sub]

/-- If `g` is integrable on `(0, ∞)`, its integrals over `{y > 0, |a - y| > ε}` tend to
`∫_0^∞ g` as `ε → 0⁺`. -/
private theorem tendsto_setIntegral_indicator_lt_abs_sub {g : ℝ → E} (hg : IntegrableOn g (Ioi 0))
    (a : ℝ) : Tendsto (fun ε ↦ ∫ y in Ioi 0, {y : ℝ | ε < |a - y|}.indicator g y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi 0, g y)) := by
  have hS (ε : ℝ) : MeasurableSet {y : ℝ | ε < |a - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  -- The sets `{|a - y| > ε}` exhaust `(0, ∞)` up to the null set `{a}`.
  have hcov : AECover (volume.restrict (Ioi 0)) (𝓝[>] 0) fun ε ↦ {y : ℝ | ε < |a - y|} := by
    refine ⟨ae_restrict_of_ae ?_, hS⟩
    filter_upwards [volume.ae_ne a] with y hy
    exact eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hy.symm)))
  simpa only [← integral_indicator (hS _)] using hcov.integral_tendsto_of_countably_generated hg

/-- If `f(-y) / (x + y)` is integrable on `(0, ∞)`, its integrals over `{y > 0, |x + y| > ε}`
and over `{y > 0, |x - y| > ε}` have the same limit as `ε → 0⁺`. -/
private theorem tendsto_setIntegral_indicator_sub {f : ℝ → E} {x : ℝ}
    (hψ : IntegrableOn (fun y ↦ (x + y)⁻¹ • f (-y)) (Ioi 0)) :
    Tendsto (fun ε ↦ Real.pi⁻¹ • ((∫ y in Ioi 0, {y : ℝ | ε < |x + y|}.indicator
          (fun y ↦ (x + y)⁻¹ • f (-y)) y) -
        ∫ y in Ioi 0, {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x + y)⁻¹ • f (-y)) y))
      (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_setIntegral_indicator_lt_abs_sub hψ (-x)
  simp only [show ∀ y : ℝ, |-x - y| = |x + y| from fun y ↦ by
    rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm]] at h₁
  have h₂ := tendsto_setIntegral_indicator_lt_abs_sub hψ x
  simpa using (h₁.sub h₂).const_smul Real.pi⁻¹

/-- **The folded principal value.** For `x ≥ 0`, if the truncated integrals at `x` converge
absolutely for all small `ε > 0`, the principal value of the Hilbert transform of `f` at `x` is
`L` exactly when `π⁻¹ ∫_{y > 0, |x - y| > ε} (f(y) / (x - y) + f(-y) / (x + y)) dy` tends to `L`
as `ε → 0⁺`. -/
theorem hasHilbertTransformAt_iff_tendsto_fold {f : ℝ → E} {L : E} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ Real.pi⁻¹ • ∫ y in {y : ℝ | 0 < y ∧ ε < |x - y|},
        ((x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y))) (𝓝[>] 0) (𝓝 L) := by
  -- The truncation minus the folded integral tends to `0`; at `x = 0` it vanishes.
  have he : Tendsto (fun ε ↦ hilbertTruncated f ε x - Real.pi⁻¹ • ∫ y in {y : ℝ | 0 < y ∧
      ε < |x - y|}, ((x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y))) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' (hf.mono fun ε h ↦ (hilbertTruncated_sub_setIntegral_fold hx h).symm) ?_
    rcases hx.eq_or_lt with rfl | hx
    · simp
    obtain ⟨ε₀, hε₀, hε₀x⟩ := (hf.and (Ioo_mem_nhdsGT hx)).exists
    refine tendsto_setIntegral_indicator_sub ?_
    refine (((integrable_indicator_iff (measurableSet_lt measurable_const (by fun_prop))).2
      hε₀).comp_neg.integrableOn).congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    have hmem : -y ∈ {a : ℝ | ε₀ < |x - a|} := by
      rw [mem_ofPred_eq, sub_neg_eq_add]
      exact hε₀x.2.trans_le ((by linarith : x ≤ x + y).trans (le_abs_self _))
    dsimp only
    rw [indicator_of_mem hmem, sub_neg_eq_add]
  rw [hasHilbertTransformAt_iff_tendsto]
  constructor
  · intro h
    rw [← sub_zero L]
    exact (h.sub he).congr' (.of_forall fun ε ↦ sub_sub_cancel _ _)
  · intro h
    rw [← add_zero L]
    exact (h.add he).congr' (.of_forall fun ε ↦ add_sub_cancel _ _)

/-- If the truncated integral of `f` at `x` converges absolutely, so does that of `f(-·)` at
`-x`. -/
private theorem integrableOn_neg_sub_inv_smul_comp_neg {f : ℝ → E} {x ε : ℝ}
    (h : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    IntegrableOn (fun y ↦ (-x - y)⁻¹ • f (-y)) {y : ℝ | ε < |-x - y|} := by
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const (by fun_prop))] at h ⊢
  refine h.comp_neg.neg.congr (.of_forall fun y ↦ ?_)
  simp only [Pi.neg_apply, indicator_apply, mem_ofPred_eq, sub_neg_eq_add,
    show -x - y = -(x + y) by ring, abs_neg, inv_neg, neg_smul]
  split_ifs <;> simp

/-! ### Even and odd functions -/

/-- Off `y = ±x`, `z / (x - y) + w / (x + y) = ((x + y) z + (x - y) w) / (x² - y²)`. -/
private theorem inv_sub_smul_add_inv_add_smul {x y : ℝ} (h₁ : x - y ≠ 0) (h₂ : x + y ≠ 0)
    (z w : ℂ) :
    (x - y)⁻¹ • z + (x + y)⁻¹ • w = ((x + y) * z + (x - y) * w) / (x ^ 2 - y ^ 2) := by
  have h₁' : (x : ℂ) - y ≠ 0 := by exact_mod_cast h₁
  have h₂' : (x : ℂ) + y ≠ 0 := by exact_mod_cast h₂
  have h : (x : ℂ) ^ 2 - y ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h₂' h₁'
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- For `x ≥ 0`, `0 < ε` and `y` in the folded truncation set, `x - y ≠ 0` and `x + y ≠ 0`. -/
private theorem sub_ne_zero_and_add_ne_zero {x ε y : ℝ} (hx : 0 ≤ x) (hε : 0 < ε)
    (hy : y ∈ {y : ℝ | 0 < y ∧ ε < |x - y|}) : x - y ≠ 0 ∧ x + y ≠ 0 := by
  refine ⟨fun h ↦ ?_, by linarith [hy.1]⟩
  have := hy.2
  rw [h, abs_zero] at this
  linarith

/-- The folded principal value at `x ≥ 0`, when the folded integrand is `c g(y)`. -/
private theorem hasHilbertTransformAt_iff_of_nonneg {f g : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) (c : ℂ)
    (hk : ∀ ε > 0, ∀ y ∈ {y : ℝ | 0 < y ∧ ε < |x - y|},
      (x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y) = c * g y) {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ c / Real.pi * ∫ y in {y : ℝ | 0 < y ∧ ε < |x - y|}, g y) (𝓝[>] 0)
        (𝓝 L) := by
  have hT (ε : ℝ) : MeasurableSet {y : ℝ | 0 < y ∧ ε < |x - y|} := by
    rw [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const (by fun_prop))
  rw [hasHilbertTransformAt_iff_tendsto_fold hx hf]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [setIntegral_congr_fun (hT ε) (hk ε hε), integral_const_mul, Complex.real_smul]
  push_cast
  ring

/-- **The Hilbert transform of an even function.** If `f` is even and the truncated integrals at
`x` converge absolutely for all small `ε > 0` (for instance if `f ∈ Lᵖ`, `1 ≤ p < ∞`, by
`TauCeti.integrableOn_inv_sub_smul_of_memLp`), the principal value of the Hilbert transform of `f`
at `x` is `L` exactly when `(2x/π) ∫_{y > 0, ||x| - y| > ε} f(y) / (x² - y²) dy` tends to `L` as
`ε → 0⁺`. At `x = 0` this says `L = 0`. -/
theorem hasHilbertTransformAt_iff_of_even {f : ℝ → ℂ} (heven : ∀ y, f (-y) = f y) {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 * x / Real.pi : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0) (𝓝 L) := by
  have key {x : ℝ} (hx : 0 ≤ x)
      (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
      {L : ℂ} : HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 * x / Real.pi : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0) (𝓝 L) := by
    rw [abs_of_nonneg hx]
    refine hasHilbertTransformAt_iff_of_nonneg hx hf _ fun ε hε y hy ↦ ?_
    obtain ⟨h₁, h₂⟩ := sub_ne_zero_and_add_ne_zero hx hε hy
    rw [heven, inv_sub_smul_add_inv_add_smul h₁ h₂]
    ring
  rcases le_or_gt 0 x with hx | hx
  · exact key hx hf
  have hf' : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (-x - y)⁻¹ • f y) {y : ℝ | ε < |-x - y|} :=
    hf.mono fun ε h ↦ by simpa only [heven] using integrableOn_neg_sub_inv_smul_comp_neg h
  have hrefl := hasHilbertTransformAt_comp_neg_iff (f := f) (L := L) (x := -x)
  rw [neg_neg, funext heven] at hrefl
  rw [← hrefl, key (neg_nonneg.2 hx.le) hf']
  simp only [abs_neg, neg_sq, Complex.ofReal_neg, mul_neg, neg_div, neg_mul]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

/-- **The Hilbert transform of an odd function.** If `f` is odd and the truncated integrals at
`x` converge absolutely for all small `ε > 0` (for instance if `f ∈ Lᵖ`, `1 ≤ p < ∞`, by
`TauCeti.integrableOn_inv_sub_smul_of_memLp`), the principal value of the Hilbert transform of `f`
at `x` is `L` exactly when `(2/π) ∫_{y > 0, ||x| - y| > ε} y f(y) / (x² - y²) dy` tends to `L` as
`ε → 0⁺`. -/
theorem hasHilbertTransformAt_iff_of_odd {f : ℝ → ℂ} (hodd : ∀ y, f (-y) = -f y) {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 / Real.pi : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, y * f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0)
        (𝓝 L) := by
  have key {x : ℝ} (hx : 0 ≤ x)
      (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
      {L : ℂ} : HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 / Real.pi : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, y * f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0)
        (𝓝 L) := by
    rw [abs_of_nonneg hx]
    refine hasHilbertTransformAt_iff_of_nonneg hx hf _ fun ε hε y hy ↦ ?_
    obtain ⟨h₁, h₂⟩ := sub_ne_zero_and_add_ne_zero hx hε hy
    rw [hodd, inv_sub_smul_add_inv_add_smul h₁ h₂]
    ring
  rcases le_or_gt 0 x with hx | hx
  · exact key hx hf
  have hf' : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (-x - y)⁻¹ • f y) {y : ℝ | ε < |-x - y|} :=
    hf.mono fun ε h ↦ by
      simpa only [hodd, smul_neg, integrableOn_fun_neg_iff] using
        integrableOn_neg_sub_inv_smul_comp_neg h
  have hrefl := hasHilbertTransformAt_comp_neg_iff (f := f) (L := L) (x := -x)
  rw [neg_neg, show (fun y ↦ f (-y)) = -f from funext hodd] at hrefl
  have hneg : HasHilbertTransformAt (-f) (-L) (-x) ↔ HasHilbertTransformAt f L (-x) :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  rw [← hrefl, hneg, key (neg_nonneg.2 hx.le) hf']
  simp only [abs_neg, Complex.ofReal_neg, neg_sq]

end TauCeti
