/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Slicing.Measurability
import TauCeti.Analysis.Real.Sqrt

/-!
# Perimeter excess from noninterval line sections

For a finite-volume Lebesgue-measurable set `s` and a unit direction `e`, let `D` be the
set of transverse points whose line sections have positive length. Every such section costs
at least two units of one-dimensional perimeter. A section that does not agree almost
everywhere with an interval costs at least four instead.

Consequently, for any null-measurable family `A` of noninterval sections,

`2 volume D + 2 volume A ≤ perimeter volume ⊤ s`.

The weighted version retains the transverse divergence pairing in the joint slicing inequality.
It localizes the extra cost to `A`, giving
`(2 ∫⁻_{y ∈ D} ENNReal.ofReal √(1 - ‖φ y‖²) + 2 ∫⁻_{y ∈ A} ENNReal.ofReal √(1 - ‖φ y‖²)) +`
`ENNReal.ofReal (∫ div φ · L) ≤ P(s)` for every transverse test vector field `φ` with `‖φ‖ ≤ 1`
(`TauCeti.two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`).
Taking `A = ∅` shows that the slicing supremum `TauCeti.slicingSup e s` — the supremum of
`TauCeti.slicingFunctional e s φ` over such `φ` — is at most `P(s)`
(`MeasureTheory.NullMeasurableSet.slicingSup_le_perimeter`).

Replacing `φ` by `(1 - τ) • φ` with `0 ≤ τ ≤ 1` scales the divergence pairing `∫ div φ · L` by
`1 - τ` while keeping the square-root weight `√(1 - ‖(1 - τ) • φ‖²)` bounded below by both
`(1 - τ) √(1 - ‖φ‖²)` (on `D`) and `√(2 τ - τ²)` (on `A`), yielding
`ENNReal.ofReal (1 - τ) * slicingSup e s + 2 * ENNReal.ofReal √(2 τ - τ²) * volume A ≤ P(s)`
(`MeasureTheory.NullMeasurableSet.one_sub_mul_slicingSup_add_two_mul_sqrt_mul_volume_le_perimeter`).
Optimizing over `τ ∈ [0, 1]` yields the Pythagorean noninterval excess inequality
`(slicingSup e s)² + 4 |A|² ≤ P(s)²`
(`MeasureTheory.NullMeasurableSet.slicingSup_sq_add_four_mul_volume_sq_le_perimeter_sq`).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 and §3.11, for one-dimensional variation and slicing.
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2, for the interval-section condition.
-/

public section

open MeasureTheory Set TestFunction TopologicalSpace
open scoped ENNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weighted perimeters of line sections pay twice for every positive-length section and
an additional two for each section in a null-measurable family `A` of noninterval sections.
The weight is arbitrary and nonnegative; no measurability assumption on it is needed. -/
theorem two_mul_setLIntegral_add_two_mul_setLIntegral_le_lintegral_mul_perimeter_lineSection
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (e : E) (he : ‖e‖ = 1) {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    (w : (ℝ ∙ e)ᗮ → ℝ≥0∞) :
    2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}, w y) +
        2 * (∫⁻ y in A, w y) ≤
      ∫⁻ y : (ℝ ∙ e)ᗮ, w y * perimeter volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} := by
  let D := {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}}
  have hD : NullMeasurableSet D volume :=
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_volume_lineSection e he hs)
  have hpoint : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      D.indicator (fun _ ↦ (2 : ℝ≥0∞)) y + A.indicator (fun _ ↦ (2 : ℝ≥0∞)) y ≤
        perimeter volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} := by
    filter_upwards [ae_nullMeasurableSet_lineSection e he hs,
      ae_volume_lineSection_lt_top e he hs hfin, hbad] with y hym hyfin hybad
    by_cases hyA : y ∈ A
    · have hfour := Real.four_le_perimeter hym hyfin.ne (hybad hyA)
      have htwo : D.indicator (fun _ ↦ (2 : ℝ≥0∞)) y ≤ 2 := by
        by_cases hyD : y ∈ D <;> simp [hyD]
      calc
        _ ≤ 2 + 2 := add_le_add htwo (by simp [hyA])
        _ = 4 := by norm_num
        _ ≤ _ := hfour
    · by_cases hyD : y ∈ D
      · simpa [hyA, hyD] using Real.two_le_perimeter hym hyD.ne' hyfin.ne
      · simp [hyA, hyD]
  calc
    _ = (∫⁻ y, D.indicator (fun y ↦ 2 * w y) y) +
        ∫⁻ y, A.indicator (fun y ↦ 2 * w y) y := by
      rw [lintegral_indicator₀ hD, lintegral_indicator₀ hA,
        lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ∫⁻ y, D.indicator (fun y ↦ 2 * w y) y +
        A.indicator (fun y ↦ 2 * w y) y := le_lintegral_add _ _
    _ ≤ _ := lintegral_mono_ae (hpoint.mono fun y hy ↦ by
      have hm := mul_le_mul_left hy (w y)
      by_cases hyD : y ∈ D <;> by_cases hyA : y ∈ A <;>
        simp_all [mul_add, mul_comm])

/-- A localized strengthening of the joint slicing inequality. The transverse test field
retains the pairing with section lengths, while each noninterval section in `A` contributes
an extra `2 √(1 - ‖φ‖²)` to the lower bound for the ambient perimeter. -/
theorem two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (e : E) (he : ‖e‖ = 1) {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    (2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
      2 * (∫⁻ y in A, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2))) +
      ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
        volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≤ perimeter volume ⊤ s :=
  (add_le_add
    (two_mul_setLIntegral_add_two_mul_setLIntegral_le_lintegral_mul_perimeter_lineSection
      hs hfin e he hA hbad (fun y ↦ ENNReal.ofReal √(1 - ‖φ y‖ ^ 2))) le_rfl).trans
    (lintegral_mul_perimeter_lineSection_add_ofReal_integral_le hs hfin e he φ hφ)

/-- The perimeter bounds twice the transverse measure of positive-length sections plus twice
the measure of any null-measurable family of noninterval sections. This extended inequality
also applies when the ambient perimeter is infinite. -/
theorem two_mul_volume_add_two_mul_volume_le_perimeter_of_noninterval_lineSection
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞)
    (e : E) (he : ‖e‖ = 1) {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    2 * volume {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}} +
        2 * volume A ≤ perimeter volume ⊤ s := by
  have h := two_mul_setLIntegral_add_two_mul_setLIntegral_le_lintegral_mul_perimeter_lineSection
    hs hfin e he hA hbad (fun _ ↦ 1)
  simpa using h.trans (by simpa using lintegral_perimeter_lineSection_le hs hfin e he)

/-- The joint slicing functional on a transverse test vector field `φ ∈ 𝓓(⊤, (ℝ ∙ e)ᗮ)`,
combining the weighted transverse measure of positive-length line sections of `s` along `e` with
the divergence pairing against section lengths. -/
noncomputable def slicingFunctional (e : E) (s : Set E)
    (φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ)) : ℝ≥0∞ :=
  2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
      ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
    ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
      volume.real {t : ℝ | (y : E) + t • e ∈ s})

/-- Evaluation lemma for `TauCeti.slicingFunctional`. -/
theorem slicingFunctional_def (e : E) (s : Set E)
    (φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ)) :
    slicingFunctional e s φ =
      2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
          ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) :=
  (rfl)

/-- **The slicing supremum.** The `ℝ≥0∞`-supremum of `TauCeti.slicingFunctional e s φ` over
transverse test vector fields `φ ∈ 𝓓(⊤, (ℝ ∙ e)ᗮ)` satisfying `∀ y, ‖φ y‖ ≤ 1`. -/
noncomputable def slicingSup (e : E) (s : Set E) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1), slicingFunctional e s φ

/-- Evaluation lemma for `TauCeti.slicingSup`. -/
theorem slicingSup_def (e : E) (s : Set E) :
    slicingSup e s =
      ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1), slicingFunctional e s φ :=
  (rfl)

/-- Introduction lemma for `TauCeti.slicingSup`: every transverse test field `φ` with
`∀ y, ‖φ y‖ ≤ 1` satisfies `TauCeti.slicingFunctional e s φ ≤ TauCeti.slicingSup e s`. -/
theorem slicingFunctional_le_slicingSup {e : E} {s : Set E}
    (φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    slicingFunctional e s φ ≤ slicingSup e s :=
  le_iSup₂_of_le φ hφ le_rfl

/-- Characterization of upper bounds on `TauCeti.slicingSup`: `slicingSup e s ≤ c` if and only
if `TauCeti.slicingFunctional e s φ ≤ c` for every `φ` with `∀ y, ‖φ y‖ ≤ 1`. -/
theorem slicingSup_le_iff {e : E} {s : Set E} {c : ℝ≥0∞} :
    slicingSup e s ≤ c ↔
      ∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), (∀ y, ‖φ y‖ ≤ 1) → slicingFunctional e s φ ≤ c :=
  iSup₂_le_iff

/-- Elimination lemma for `TauCeti.slicingSup`: to bound `slicingSup e s ≤ c`, it suffices to
bound `TauCeti.slicingFunctional e s φ ≤ c` for every `φ` with `∀ y, ‖φ y‖ ≤ 1`. -/
theorem slicingSup_le {e : E} {s : Set E} {c : ℝ≥0∞}
    (h : ∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ),
      (∀ y, ‖φ y‖ ≤ 1) → slicingFunctional e s φ ≤ c) :
    slicingSup e s ≤ c :=
  slicingSup_le_iff.2 h

end TauCeti

section
open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace MeasureTheory.NullMeasurableSet

/-- **The slicing lower bound for perimeter, as a supremum.** For a null-measurable set `s` of
finite volume and a unit vector `e`, `TauCeti.slicingSup e s ≤ P(s)`. -/
theorem slicingSup_le_perimeter {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1) :
    slicingSup e s ≤ perimeter volume ⊤ s :=
  slicingSup_le fun φ hφ ↦ le_trans (by simp [slicingFunctional_def])
    (two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter hs hfin e he
      (A := ∅) nullMeasurableSet_empty (.of_forall fun _ h ↦ h.elim) φ hφ)

/-- The slicing bound at the shrunken field `(1 - τ) • φ`: for `0 ≤ τ ≤ 1`, any test field
`φ` with `∀ y, ‖φ y‖ ≤ 1`, and any family `A` whose sections for almost every `y ∈ A` do not
almost everywhere agree with any order-connected set, `(1 - τ)` times
`TauCeti.slicingFunctional e s φ`, plus `2 √(2 τ - τ²) |A|`, is at most `P(s)`. -/
theorem one_sub_mul_slicingFunctional_add_two_mul_sqrt_mul_volume_le_perimeter
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ENNReal.ofReal (1 - τ) * slicingFunctional e s φ +
      2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A ≤ perimeter volume ⊤ s := by
  have hc₀ : 0 ≤ 1 - τ := by linarith
  have hψ : ∀ y, ‖((1 - τ) • φ) y‖ ≤ 1 := fun y ↦ by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hc₀]
    nlinarith [norm_nonneg (φ y), hφ y]
  have hw : ∀ y, ‖((1 - τ) • φ) y‖ = (1 - τ) * ‖φ y‖ := fun y ↦ by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hc₀]
  set B : Set (ℝ ∙ e)ᗮ := {y : (ℝ ∙ e)ᗮ |
    ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I}
  have hB : NullMeasurableSet B volume := nullMeasurableSet_noninterval_lineSection hs hfin e he
  have hAB : volume A ≤ volume B := measure_mono_ae hbad
  have h := two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter
    hs hfin e he hB (.of_forall fun _ ↦ id) ((1 - τ) • φ) hψ
  have hD : ENNReal.ofReal (1 - τ) *
      ∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2) ≤
      ∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖((1 - τ) • φ) y‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul hc₀, hw]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_one_sub_mul_sq hτ₀ hτ₁ (norm_nonneg _) (hφ y)).1
  have hB' : ENNReal.ofReal √(2 * τ - τ ^ 2) * volume B ≤
      ∫⁻ y in B, ENNReal.ofReal √(1 - ‖((1 - τ) • φ) y‖ ^ 2) := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun y ↦ ?_
    rw [hw]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_one_sub_mul_sq hτ₀ hτ₁ (norm_nonneg _) (hφ y)).2
  have hdiv : ENNReal.ofReal (1 - τ) * ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
      volume.real {t : ℝ | (y : E) + t • e ∈ s}) =
      ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM ((1 - τ) • φ) y *
        volume.real {t : ℝ | (y : E) + t • e ∈ s}) := by
    simp only [map_smul, smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ENNReal.ofReal_mul hc₀]
  calc _ = 2 * (ENNReal.ofReal (1 - τ) *
          ∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
            ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        2 * (ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A) +
        ENNReal.ofReal (1 - τ) * ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) := by
        rw [slicingFunctional_def]; ring
    _ ≤ 2 * (ENNReal.ofReal (1 - τ) *
          ∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
            ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        2 * (ENNReal.ofReal √(2 * τ - τ ^ 2) * volume B) +
        ENNReal.ofReal (1 - τ) * ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) := by gcongr
    _ ≤ _ := by rw [hdiv]; gcongr
    _ ≤ _ := h

/-- The supremum slicing bound with noninterval excess: for `0 ≤ τ ≤ 1` and any family `A` whose
sections for almost every `y ∈ A` do not almost everywhere agree with any order-connected set,
`(1 - τ)` times `TauCeti.slicingSup e s` plus `2 √(2 τ - τ²) |A|` is at most `P(s)`. -/
theorem one_sub_mul_slicingSup_add_two_mul_sqrt_mul_volume_le_perimeter
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ENNReal.ofReal (1 - τ) * slicingSup e s +
      2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A ≤ perimeter volume ⊤ s := by
  rcases eq_or_ne (perimeter volume ⊤ s) ⊤ with hPtop | hPfin
  · simp [hPtop]
  have h0 := hs.one_sub_mul_slicingFunctional_add_two_mul_sqrt_mul_volume_le_perimeter
    hfin e he hbad hτ₀ hτ₁ 0 (fun y ↦ by simp [zero_apply])
  have hb : 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A ≤ perimeter volume ⊤ s :=
    le_trans le_add_self h0
  rcases eq_or_lt_of_le hτ₁ with rfl | hτ₁'
  · simpa only [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add] using hb
  have hb_top : 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hPfin hb
  have ha₀ : ENNReal.ofReal (1 - τ) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hτ₁')).ne'
  rw [← tsub_add_cancel_of_le hb]
  gcongr
  refine ENNReal.mul_le_of_le_div' (slicingSup_le fun φ hφ ↦ ?_)
  rw [ENNReal.le_div_iff_mul_le (.inl ha₀) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ENNReal.le_sub_of_add_le_right hb_top
    (hs.one_sub_mul_slicingFunctional_add_two_mul_sqrt_mul_volume_le_perimeter
      hfin e he hbad hτ₀ hτ₁ φ hφ)

/-- Convert a scaled `ℝ≥0∞` excess family `(1 - τ) a + 2 √(2 τ - τ²) b ≤ c` for finite `a, b, c`
into the Pythagorean inequality `a² + 4 b² ≤ c²`. -/
private theorem sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le {a b c : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      ENNReal.ofReal (1 - τ) * a + 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * b ≤ c) :
    a ^ 2 + 4 * b ^ 2 ≤ c ^ 2 := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  have hreal : (a : ℝ) ^ 2 + 4 * (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by
    have hsq : (a : ℝ) ^ 2 + (2 * (b : ℝ)) ^ 2 ≤ (c : ℝ) ^ 2 := by
      refine (TauCeti.sq_add_sq_le_sq_iff_forall_mul_add_mul_le a.coe_nonneg
        (by positivity) c.coe_nonneg).2 fun c' s' hc0 hs'0 hcs ↦ ?_
      have hc1 : c' ≤ 1 := by nlinarith [sq_nonneg s']
      have hlt := h (sub_nonneg.2 hc1) (by linarith)
      have h1 : 1 - (1 - c') = c' := by ring
      have h2 : 2 * (1 - c') - (1 - c') ^ 2 = s' ^ 2 := by linarith
      rw [h1, h2, Real.sqrt_sq hs'0, ENNReal.ofReal_eq_coe_nnreal hc0,
        ENNReal.ofReal_eq_coe_nnreal hs'0] at hlt
      norm_cast at hlt
      have hltR : c' * (a : ℝ) + 2 * s' * (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hlt
      linarith
    linarith
  norm_cast

/-- **Pythagorean noninterval excess in the slicing supremum.** For any null-measurable set `s` of
finite volume, a unit vector `e`, and any family `A ⊆ (ℝ ∙ e)ᗮ` of line sections of `s` along `e`
that, for almost every `y ∈ A`, do not agree almost everywhere with any order-connected set,
`TauCeti.slicingSup e s ^ 2 + 4 * volume A ^ 2 ≤ perimeter volume ⊤ s ^ 2`. -/
theorem slicingSup_sq_add_four_mul_volume_sq_le_perimeter_sq
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    slicingSup e s ^ 2 + 4 * volume A ^ 2 ≤ perimeter volume ⊤ s ^ 2 := by
  set P := perimeter volume ⊤ s
  set P₀ := slicingSup e s
  rcases eq_or_ne P ⊤ with hPtop | hPfin
  · simp [hPtop]
  have hP₀_le : P₀ ≤ P := hs.slicingSup_le_perimeter hfin e he
  have hP₀_fin : P₀ ≠ ⊤ := ne_top_of_le_ne_top hPfin hP₀_le
  have h2A : 2 * volume A ≤ P := by
    have h1 := hs.one_sub_mul_slicingSup_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he hbad
      (τ := 1) zero_le_one le_rfl
    rw [show (2 : ℝ) * 1 - 1 ^ 2 = 1 by norm_num] at h1
    simp only [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, Real.sqrt_one,
      ENNReal.ofReal_one, mul_one] at h1
    exact h1
  have hA_fin : volume A ≠ ⊤ := fun htop ↦
    hPfin (top_unique (by rwa [htop, ENNReal.mul_top (by norm_num)] at h2A))
  exact sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le hP₀_fin hA_fin hPfin
    fun hτ0 hτ1 ↦ hs.one_sub_mul_slicingSup_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he hbad
      hτ0 hτ1

end MeasureTheory.NullMeasurableSet
end
