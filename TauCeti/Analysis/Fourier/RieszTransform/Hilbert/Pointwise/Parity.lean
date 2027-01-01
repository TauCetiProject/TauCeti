/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Hilbert transform of even and odd functions

Let `f` take values in a real Banach space and suppose its truncated integrals at `x` converge
absolutely for all sufficiently small `ε > 0` (for instance if `f ∈ Lᵖ`, `1 ≤ p < ∞`).
Write `Dε = {y > 0, ||x| - y| > ε}`. Folding at the origin gives the following criterion:
`HasHilbertTransformAt f L x` holds exactly when, as `ε → 0⁺`,

`π⁻¹ ∫_{Dε} (f(y) / (x - y) + f(-y) / (x + y)) dy → L`.

Writing division by a real number for scalar multiplication by its inverse, parity gives

* `(2x/π) ∫_{Dε} f(y) / (x² - y²) dy → L` for even `f`,
* `(2/π) ∫_{Dε} y f(y) / (x² - y²) dy → L` for odd `f`.

At `x = 0` the even expression vanishes for each `ε`, so the principal value exists and is zero
regardless of convergence of the unscaled integrals.

These equivalences also hold formally for incomplete normed spaces. In that case
Mathlib defines the Bochner integrals to be zero, so both convergence conditions reduce
to `L = 0` and give no classical principal-value interpretation.

## Main results

* `TauCeti.hasHilbertTransformAt_iff_tendsto_add_comp_neg`:
  the folded limit criterion at any real point.
* `TauCeti.hasHilbertTransformAt_iff_tendsto_smul_of_even` and
  `TauCeti.hasHilbertTransformAt_iff_tendsto_smul_of_odd`: vector-valued parity criteria.
* `TauCeti.hasHilbertTransformAt_iff_of_even`: the principal value of an even function.
* `TauCeti.hasHilbertTransformAt_iff_of_odd`: the principal value of an odd function.

## References

* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (4.4)–(4.6),
  p. 146.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Hilbert/Algebra.lean` (`hasHilbertTransformAt_iff_of_even`,
  `hasHilbertTransformAt_iff_of_odd`), whose statements are followed here; the reflection step
  follows `hilbertTruncated_comp_neg` of `SFIT/Hilbert/Basic/PrincipalValue.lean` there.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The truncation of the reflected function is minus the reflected truncation:
`H^{(ε)}[f(-·)](x) = -H^{(ε)} f(-x)`. -/
private theorem hilbertTruncated_comp_neg (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (fun y ↦ f (-y)) ε x = -hilbertTruncated f ε (-x) := by
  rw [hilbertTruncated_def, hilbertTruncated_def, ← smul_neg,
    ← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb measurableEmbedding_neg
      (fun y ↦ (x - y)⁻¹ • f (-y)) _, ← integral_neg]
  simp only [preimage_ofPred_eq, sub_neg_eq_add, neg_neg, ← neg_add', abs_neg, inv_neg,
    neg_smul]

/-- The principal value of the reflected function at `x` is minus the principal value at `-x`. -/
private theorem hasHilbertTransformAt_comp_neg_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt (fun y ↦ f (-y)) (-L) x ↔ HasHilbertTransformAt f L (-x) := by
  simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_comp_neg]
  exact tendsto_neg_iff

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

/-- If `f(-y) / (x + y)` is integrable on `(0, ∞)`, its integrals over `{y > 0, |x + y| > ε}`
and over `{y > 0, |x - y| > ε}` have the same limit as `ε → 0⁺`. -/
private theorem tendsto_setIntegral_indicator_sub {f : ℝ → E} {x : ℝ}
    (hψ : IntegrableOn (fun y ↦ (x + y)⁻¹ • f (-y)) (Ioi 0)) :
    Tendsto (fun ε ↦ Real.pi⁻¹ • ((∫ y in Ioi 0, {y : ℝ | ε < |x + y|}.indicator
          (fun y ↦ (x + y)⁻¹ • f (-y)) y) -
        ∫ y in Ioi 0, {y : ℝ | ε < |x - y|}.indicator (fun y ↦ (x + y)⁻¹ • f (-y)) y))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim (a : ℝ) : Tendsto (fun ε ↦ ∫ y in Ioi 0, {y : ℝ | ε < |a - y|}.indicator
      (fun y ↦ (x + y)⁻¹ • f (-y)) y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi 0, (x + y)⁻¹ • f (-y))) := by
    refine Tendsto.congr' ?_ (hψ.tendsto_integral_sdiff_closedBall_nhdsGT
      (ξ := a) (measure_singleton _))
    filter_upwards with ε
    rw [setIntegral_indicator (measurableSet_lt measurable_const (by fun_prop))]
    congr 2
    ext y
    simp [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm y a]
  have h₁ := hlim (-x)
  simp only [← neg_add', abs_neg] at h₁
  have h₂ := hlim x
  simpa using (h₁.sub h₂).const_smul Real.pi⁻¹

private theorem hasHilbertTransformAt_iff_tendsto_fold_of_nonneg {f : ℝ → E} {L : E} {x : ℝ}
    (hx : 0 ≤ x)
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
    simpa only [sub_neg_eq_add] using hε₀.comp_neg.mono_set (show Ioi 0 ⊆
        -{a : ℝ | ε₀ < |x - a|} from by
      intro y hy
      rw [Set.mem_neg, mem_ofPred_eq, sub_neg_eq_add]
      exact hε₀x.2.trans_le ((le_add_of_nonneg_right (le_of_lt hy)).trans (le_abs_self _)))
  rw [hasHilbertTransformAt_iff_tendsto]
  apply tendsto_iff_of_dist
  simpa only [dist_eq_norm, norm_zero] using he.norm

/-- **The folded principal value.** For Banach-space-valued `f` whose truncated integrals at
`x` converge absolutely for all small `ε > 0`, the principal value at `x` is `L` exactly when
`π⁻¹ ∫_{y > 0, ||x| - y| > ε} (f(y) / (x - y) + f(-y) / (x + y)) dy` tends to `L` as `ε → 0⁺`.
For incomplete `E`, both sides mean `L = 0` by `MeasureTheory.integral_of_not_completeSpace`. -/
theorem hasHilbertTransformAt_iff_tendsto_add_comp_neg {f : ℝ → E} {L : E} {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ Real.pi⁻¹ • ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|},
        ((x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y))) (𝓝[>] 0) (𝓝 L) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hasHilbertTransformAt_iff_tendsto_fold_of_nonneg hx hf
  have hf' : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (-x - y)⁻¹ • f (-y))
      {y : ℝ | ε < |-x - y|} := by
    filter_upwards [hf] with ε h
    simpa only [Set.neg_ofPred, sub_neg_eq_add, ← neg_add', abs_neg, inv_neg, neg_smul]
      using! h.comp_neg.neg
  have hrefl := hasHilbertTransformAt_comp_neg_iff (f := f) (L := L) (x := -x)
  rw [neg_neg] at hrefl
  rw [← hrefl, hasHilbertTransformAt_iff_tendsto_fold_of_nonneg (neg_nonneg.2 hx) hf',
    abs_of_nonpos hx]
  simp only [neg_neg, ← neg_add', show ∀ y : ℝ, -x + y = -(x - y) by intro y; abel,
    inv_neg, neg_smul, ← neg_add_rev, integral_neg, smul_neg, tendsto_neg_iff]

/-! ### Even and odd functions -/

/-- The folded limit criterion when the integrand is `c • g(y)`. -/
private theorem hasHilbertTransformAt_iff_of_fold_eq_smul {f g : ℝ → E} {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) (c : ℝ)
    (hk : ∀ y, x - y ≠ 0 → x + y ≠ 0 →
      (x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y) = c • g y) {L : E} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (c / Real.pi) • ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, g y) (𝓝[>] 0)
        (𝓝 L) := by
  have hT (ε : ℝ) : MeasurableSet {y : ℝ | 0 < y ∧ ε < |(|x|) - y|} := by
    rw [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const (by fun_prop))
  rw [hasHilbertTransformAt_iff_tendsto_add_comp_neg hf]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hker (y : ℝ) (hy : y ∈ {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}) :
      (x - y)⁻¹ • f y + (x + y)⁻¹ • f (-y) = c • g y := by
    have hne : |x| ≠ |y| := by
      rw [abs_of_pos hy.1]
      exact sub_ne_zero.mp (abs_pos.mp (hε.trans hy.2))
    exact hk y (sub_ne_zero.mpr fun h ↦ hne (abs_eq_abs.mpr (.inl h)))
      (fun h ↦ hne (abs_eq_abs.mpr (.inr (eq_neg_of_add_eq_zero_left h))))
  rw [setIntegral_congr_fun (hT ε) hker, integral_smul, smul_smul,
    div_eq_mul_inv, mul_comm c]

/-- The folded criterion for an even vector-valued function. -/
theorem hasHilbertTransformAt_iff_tendsto_smul_of_even {f : ℝ → E}
    (heven : ∀ y, f (-y) = f y) {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    {L : E} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 * x / Real.pi) •
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, (x ^ 2 - y ^ 2)⁻¹ • f y) (𝓝[>] 0)
        (𝓝 L) := by
  refine hasHilbertTransformAt_iff_of_fold_eq_smul hf _ fun y h₁ h₂ ↦ ?_
  rw [heven, ← add_smul, smul_smul]
  congr 1
  rw [sq_sub_sq]
  field_simp
  ring

/-- The folded criterion for an odd vector-valued function. -/
theorem hasHilbertTransformAt_iff_tendsto_smul_of_odd {f : ℝ → E}
    (hodd : ∀ y, f (-y) = -f y) {x : ℝ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    {L : E} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ (2 / Real.pi) •
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, (y / (x ^ 2 - y ^ 2)) • f y) (𝓝[>] 0)
        (𝓝 L) := by
  refine hasHilbertTransformAt_iff_of_fold_eq_smul hf _ fun y h₁ h₂ ↦ ?_
  rw [hodd, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
  congr 1
  rw [sq_sub_sq]
  field_simp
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
  simpa [Complex.real_smul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    hasHilbertTransformAt_iff_tendsto_smul_of_even heven hf (L := L)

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
  simpa [Complex.real_smul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    hasHilbertTransformAt_iff_tendsto_smul_of_odd hodd hf (L := L)

end TauCeti
