/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.Excess
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.BoundedVariation.Slicing.Measurability

/-!
# Equality in the joint slicing inequality forces interval sections

Let `s` be a finite-volume Lebesgue-measurable set and `e` a unit direction. Write
`L y = |{t | y + t • e ∈ s}|` for the lengths of the line sections over the orthogonal hyperplane
`(ℝ ∙ e)ᗮ`, and `D = {y | 0 < L y}`. For a test vector field `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1`, the
joint slicing inequality and the one-dimensional bound `P ≥ 2` for sections of positive length give

`2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · L ≤ P(s)`,

so the supremum of the left side over all such `φ` is at most `P(s)`
(`TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`). This supremum depends on
`s` only through the section lengths `L`, which Steiner symmetrization along `e` preserves; it is
the total variation of the measure `(2 · 1_D, DL)` on the hyperplane.

This file proves the quantitative Pythagorean noninterval excess bound and the equality case:
each noninterval section in a family `A` costs an extra `2 √(1 - ‖φ‖²)` in the slicing bound
(`TauCeti.two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`).
Replacing `φ` by `(1 - τ) • φ` with `0 ≤ τ ≤ 1` multiplies the slicing functional by `1 - τ`
while keeping a uniform transverse bonus `2 √(2 τ - τ²) |A|`. Optimizing over `τ ∈ [0, 1]` yields
`(iSup)² + 4 |A|² ≤ P(s)²`
(`MeasureTheory.NullMeasurableSet.iSup_sq_add_four_mul_volume_sq_le_perimeter_sq`).
When `P(s)` is finite and at most this supremum, cancelling `P(s)²` forces `|A| = 0`, so almost
every line section of `s` agrees almost everywhere with an interval
(`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_iSup`).

In the rigidity argument for the isoperimetric inequality this is applied to a set with the
same perimeter as its Steiner symmetral. The Steiner symmetral has perimeter equal to the supremum
above, giving both the Pythagorean Steiner excess inequality and interval-section rigidity.

## References

* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2 and Theorem A, for the interval-section
  condition in the equality case of Steiner's inequality.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 14, for the
  slicing bound in Steiner's inequality.
-/

public section

open MeasureTheory Set TestFunction Filter
open scoped ENNReal Distributions Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The slicing lower bound for perimeter, as a supremum.** For a null-measurable set `s` of
finite volume and a unit vector `e`, the supremum over test vector fields `φ` on `(ℝ ∙ e)ᗮ` with
`‖φ‖ ≤ 1` of `2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · L` is at most `P(s)`, where `L` gives the lengths of
the line sections of `s` along `e` and `D = {L > 0}`. -/
theorem iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1) :
    ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
        2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
          ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≤ perimeter volume ⊤ s :=
  iSup₂_le fun φ hφ ↦ le_trans (by simp)
    (two_mul_setLIntegral_add_two_mul_setLIntegral_add_ofReal_integral_le_perimeter hs hfin e he
      (A := ∅) nullMeasurableSet_empty (.of_forall fun _ h ↦ h.elim) φ hφ)

/-- Shrinking a field of norm at most one by the factor `1 - τ` keeps the shrunken slicing weight
`√(1 - ((1 - τ) * ‖φ‖)^2)` above both `(1 - τ) √(1 - ‖φ‖²)` and `√(2 * τ - τ ^ 2)`. -/
private theorem le_sqrt_one_sub_mul_sq {τ r : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) :
    (1 - τ) * √(1 - r ^ 2) ≤ √(1 - ((1 - τ) * r) ^ 2) ∧
      √(2 * τ - τ ^ 2) ≤ √(1 - ((1 - τ) * r) ^ 2) := by
  have hc₀ : 0 ≤ 1 - τ := by linarith
  constructor
  · calc (1 - τ) * √(1 - r ^ 2) = √((1 - τ) ^ 2) * √(1 - r ^ 2) := by rw [Real.sqrt_sq hc₀]
      _ = √((1 - τ) ^ 2 * (1 - r ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ √(1 - ((1 - τ) * r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  · exact Real.sqrt_le_sqrt
      (by have : ((1 - τ) * r) ^ 2 ≤ (1 - τ) ^ 2 := by
            nlinarith [mul_le_of_le_one_right hc₀ hr₁, mul_nonneg hc₀ hr₀]
          linarith)

/-- The slicing bound at the shrunken field `(1 - τ) • φ`: for `0 ≤ τ ≤ 1`, any test field
`φ` with `∀ y, ‖φ y‖ ≤ 1`, and any family `A` whose sections for almost every `y ∈ A` do not
almost everywhere agree with any order-connected set, `(1 - τ)` times the slicing functional at
`φ`, plus `2 √(2 τ - τ²) |A|`, is at most `P(s)`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.one_sub_mul_add_two_mul_sqrt_mul_volume_le_perimeter
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ENNReal.ofReal (1 - τ) *
        (2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
          ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s})) +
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
    exact ENNReal.ofReal_le_ofReal (le_sqrt_one_sub_mul_sq hτ₀ hτ₁ (norm_nonneg _) (hφ y)).1
  have hB' : ENNReal.ofReal √(2 * τ - τ ^ 2) * volume B ≤
      ∫⁻ y in B, ENNReal.ofReal √(1 - ‖((1 - τ) • φ) y‖ ^ 2) := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun y ↦ ?_
    rw [hw]
    exact ENNReal.ofReal_le_ofReal (le_sqrt_one_sub_mul_sq hτ₀ hτ₁ (norm_nonneg _) (hφ y)).2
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
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) := by ring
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
`(1 - τ)` times the slicing supremum plus `2 √(2 τ - τ²) |A|` is at most `P(s)`. -/
theorem
    _root_.MeasureTheory.NullMeasurableSet.one_sub_mul_iSup_add_two_mul_sqrt_mul_volume_le_perimeter
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ENNReal.ofReal (1 - τ) *
        (⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
          2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
            ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
          ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
            volume.real {t : ℝ | (y : E) + t • e ∈ s})) +
      2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * volume A ≤ perimeter volume ⊤ s := by
  have : Nonempty {φ : 𝓓(⊤, (ℝ ∙ e)ᗮ) // ∀ y : (ℝ ∙ e)ᗮ, ‖φ y‖ ≤ 1} :=
    ⟨⟨0, fun y ↦ by simp [zero_apply]⟩⟩
  rw [iSup_subtype', ENNReal.mul_iSup, ENNReal.iSup_add]
  exact iSup_le fun φ ↦ hs.one_sub_mul_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he
    hbad hτ₀ hτ₁ φ.val φ.property

/-- Convert a scaled `ℝ≥0∞` excess family `(1 - τ) a + 2 √(2 τ - τ²) b ≤ c` for finite `a, b, c`
into the Pythagorean inequality `a² + 4 b² ≤ c²`. -/
private theorem sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le {a b c : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      ENNReal.ofReal (1 - τ) * a + 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * b ≤ c) :
    a ^ 2 + 4 * b ^ 2 ≤ c ^ 2 := by
  have hreal : a.toReal ^ 2 + 4 * b.toReal ^ 2 ≤ c.toReal ^ 2 := by
    have hsq : a.toReal ^ 2 + (2 * b.toReal) ^ 2 ≤ c.toReal ^ 2 := by
      refine (sq_add_sq_le_sq_iff_forall_mul_add_mul_le ENNReal.toReal_nonneg (by positivity)
        ENNReal.toReal_nonneg).2 fun c' s' hc0 hs'0 hcs ↦ ?_
      have hc1 : c' ≤ 1 := by nlinarith [sq_nonneg s']
      have hlt := ENNReal.toReal_mono hc (h (sub_nonneg.2 hc1) (by linarith))
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hb),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hlt
      have h1 : 1 - (1 - c') = c' := by ring
      have h2 : 2 * (1 - c') - (1 - c') ^ 2 = s' ^ 2 := by linarith
      rw [h1, h2, Real.sqrt_sq hs'0, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hs'0] at hlt
      linarith
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ENNReal.ofReal_toReal hc] at hof
  exact hof

/-- **Pythagorean noninterval excess in the slicing supremum.** For any null-measurable set `s` of
finite volume, a unit vector `e`, and any family `A ⊆ (ℝ ∙ e)ᗮ` of line sections of `s` along `e`
that, for almost every `y ∈ A`, do not agree almost everywhere with any order-connected set, the
square of the slicing supremum plus `4 |A|²` is at most `P(s)²`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.iSup_sq_add_four_mul_volume_sq_le_perimeter_sq
    {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (e : E) (he : ‖e‖ = 1)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    (⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
        2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
          ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s})) ^ 2 +
      4 * volume A ^ 2 ≤ perimeter volume ⊤ s ^ 2 := by
  set P := perimeter volume ⊤ s
  set P₀ := ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
    2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
      ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
    ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
      volume.real {t : ℝ | (y : E) + t • e ∈ s})
  rcases eq_or_ne P ⊤ with hPtop | hPfin
  · simp [hPtop]
  have hP₀_le : P₀ ≤ P := iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter hs hfin e he
  have hP₀_fin : P₀ ≠ ⊤ := ne_top_of_le_ne_top hPfin hP₀_le
  have h2A : 2 * volume A ≤ P := by
    have h1 := hs.one_sub_mul_iSup_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he hbad
      (τ := 1) zero_le_one le_rfl
    rwa [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, mul_one, one_pow,
      show (2 : ℝ) - 1 = 1 by ring, Real.sqrt_one, ENNReal.ofReal_one, mul_one] at h1
  have hA_fin : volume A ≠ ⊤ := fun htop ↦
    hPfin (top_unique (by rwa [htop, ENNReal.mul_top (by norm_num)] at h2A))
  exact sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le hP₀_fin hA_fin hPfin
    fun hτ0 hτ1 ↦ hs.one_sub_mul_iSup_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he hbad
      hτ0 hτ1

/-- **Equality in the joint slicing inequality forces interval sections.** Let `s` be a
null-measurable set of finite volume and finite perimeter and `e` a unit vector. If `P(s)` is at
most the supremum over test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1` of
`2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · L`, where `L` gives the lengths of the line sections of `s` along `e`
and `D = {L > 0}`, then almost every line section `{t | y + t • e ∈ s}` agrees almost everywhere
with an interval. By `TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter` the
hypothesis is equivalent to equality. -/
theorem ae_lineSection_ordConnected_of_perimeter_le_iSup {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    (e : E) (he : ‖e‖ = 1)
    (h : perimeter volume ⊤ s ≤ ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
      2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
      ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
        volume.real {t : ℝ | (y : E) + t • e ∈ s})) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∃ I : Set ℝ, I.OrdConnected ∧ {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I := by
  set A := {y : (ℝ ∙ e)ᗮ | ∀ I : Set ℝ, I.OrdConnected →
    ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I}
  have hle : perimeter volume ⊤ s ^ 2 + 4 * volume A ^ 2 ≤ perimeter volume ⊤ s ^ 2 + 0 := by
    simpa only [add_zero] using
      (add_le_add (pow_le_pow_left' h 2) le_rfl).trans
        (hs.iSup_sq_add_four_mul_volume_sq_le_perimeter_sq hfin e he (.of_forall fun _ ↦ id))
  have h4 : 4 * volume A ^ 2 ≤ 0 :=
    (WithTop.add_le_add_iff_left (ENNReal.pow_ne_top hP)).1 hle
  have hA0 : volume A = 0 := by simpa using h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with y hy
  simpa [A] using hy

end TauCeti
