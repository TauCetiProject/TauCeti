/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Area.Tent

/-!
# Atoms of the tent space `T¹₂`

Let `X` be a pseudometric space with a measure `μ`. A function `F` on `X × ℝ` is a **`T¹₂`-atom**
(`TauCeti.IsTentAtom`) if it is a.e. strongly measurable for `dμ dt / t` on the upper half-space
`X × (0, ∞)` (`MeasureTheory.Measure.upperHalfSpaceMeasure`), and there is a ball `B` such that `F`
vanishes a.e. outside the tent `T(B) = {(y, t) | 0 < t ∧ B(y, t) ⊆ B}` (`Set.tent`) and
`∫ ‖F‖ₑ² dμ dt / t ≤ μ(B)⁻¹`.

The tent space `T¹₂` consists of the measurable functions `F` whose area functional `A(F)` of
aperture `1` (`MeasureTheory.Measure.areaFunctional`) is integrable. The area functional `A_α(F)` of
aperture `α ≤ 1` of an atom has integral at most `1` if `μ` is finite on balls and `X` is second
countable with measurable open sets, so atoms lie in `T¹₂`; this needs no doubling condition.
Another convention takes the Carleson box `B × (0, r)` over `B = B(c, r)` in place of the tent
`T(B)`. If moreover `μ` is doubling with constant `D`, then for `α ≤ 1` the area functional `A_α(F)`
of such a function has integral at most `D^(1/2)`. For every doubling measure an a.e. strongly
measurable function supported in the box is an atom in the sense of this file as soon as
`D ∫ ‖F‖ₑ² dμ dt / t ≤ μ(B)⁻¹`.

## Main definition

* `TauCeti.IsTentAtom`: the atoms of `T¹₂`.

## Main results

* `TauCeti.isTentAtom_iff`, `TauCeti.isTentAtom_zero_iff`, `TauCeti.isTentAtom_congr_ae`,
  `TauCeti.IsTentAtom.mono_ae`: characterizations, and the comparison of `F` and `G` by `‖F ·‖ₑ`.
* `TauCeti.IsTentAtom.lintegral_areaFunctional_le_one`: the area functional of an atom of any
  aperture `α ≤ 1` has integral at most `1`.
* `TauCeti.IsTentAtom.memLp_areaFunctional`: the area functional of an atom of any aperture lies in
  `L^p` for every `p ≤ 2`; for `p = 1` this says that atoms lie in `T¹₂`.
* `TauCeti.IsDoubling.lintegral_areaFunctional_le_rpow_of_carlesonBox`: the bound `D^(1/2)` for the
  normalization by Carleson boxes.
* `TauCeti.IsDoubling.isTentAtom_of_carlesonBox`: a function supported in the Carleson box over
  `B(c, r)` with `D ∫ ‖F‖ₑ² dμ dt / t ≤ μ(B(c, r))⁻¹` is an atom.
* `TauCeti.IsTentAtom.lintegral_enorm_mul_enorm_le`: the pairing of an atom with a function `G` is
  at most `D * ‖ν_G‖_C^(1/2)`, where `‖ν_G‖_C` is the Carleson norm of `‖G‖ₑ² dμ dt / t`.
* `TauCeti.isTentAtom_indicator_ball_prod_Ioo`: the constant `e` on `B(c, r / 2) × (r / 4, r / 2)`,
  extended by zero, is an atom if `‖e‖ₑ ≤ μ(B(c, r))⁻¹`.
* `TauCeti.exists_isTentAtom_not_ae_eq_zero`: there are real-valued atoms that are not a.e. zero.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal NNReal

namespace TauCeti

variable {X E E' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A function `F` on `X × ℝ` is a **`T¹₂`-atom** with respect to `μ` if it is a.e. strongly
measurable for `μ.upperHalfSpaceMeasure`, which is `dμ dt / t` on `X × (0, ∞)`, and there is a ball
`B(c, r)`, `r > 0`, such that `‖F ·‖ₑ` vanishes a.e. outside the tent over `B(c, r)` and the
integral of `‖F ·‖ₑ²` is at most `μ(B(c, r))⁻¹`. -/
structure IsTentAtom [TopologicalSpace E] [ENorm E] (F : X × ℝ → E) (μ : Measure X) : Prop where
  /-- An atom is a.e. strongly measurable for `dμ dt / t`. -/
  aestronglyMeasurable : AEStronglyMeasurable F μ.upperHalfSpaceMeasure
  /-- An atom is supported in the tent over a ball and is normalized by the measure of that ball. -/
  exists_ball : ∃ (c : X) (r : ℝ), 0 < r ∧
    (∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent (ball c r) → ‖F p‖ₑ = 0) ∧
      ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ (μ (ball c r))⁻¹

section Basic

variable [TopologicalSpace E] [ENorm E] [TopologicalSpace E'] [ENorm E'] {F : X × ℝ → E}

/-- Unfolding lemma for `TauCeti.IsTentAtom`. -/
theorem isTentAtom_iff :
    IsTentAtom F μ ↔ AEStronglyMeasurable F μ.upperHalfSpaceMeasure ∧
      ∃ (c : X) (r : ℝ), 0 < r ∧
        (∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent (ball c r) → ‖F p‖ₑ = 0) ∧
          ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ (μ (ball c r))⁻¹ :=
  ⟨fun h => ⟨h.aestronglyMeasurable, h.exists_ball⟩, fun ⟨hF, hB⟩ => ⟨hF, hB⟩⟩

/-- If `F` is a `T¹₂`-atom, `G` is a.e. strongly measurable, and `‖G ·‖ₑ ≤ ‖F ·‖ₑ` holds
`μ.upperHalfSpaceMeasure`-almost everywhere, then `G` is a `T¹₂`-atom. The values of `F` and `G` may
lie in different spaces. -/
theorem IsTentAtom.mono_ae (hF : IsTentAtom F μ) {G : X × ℝ → E'}
    (hG : AEStronglyMeasurable G μ.upperHalfSpaceMeasure)
    (h : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, ‖G p‖ₑ ≤ ‖F p‖ₑ) : IsTentAtom G μ := by
  obtain ⟨-, c, r, hr, hsupp, hint⟩ := hF
  refine ⟨hG, c, r, hr, ?_, (lintegral_mono_ae ?_).trans hint⟩
  · filter_upwards [h, hsupp] with p hp hs hpT
    exact nonpos_iff_eq_zero.1 (hp.trans_eq (hs hpT))
  · filter_upwards [h] with p hp using pow_le_pow_left₀ zero_le hp 2

/-- Being a `T¹₂`-atom depends only on the `μ.upperHalfSpaceMeasure`-almost everywhere equivalence
class of the function. -/
theorem isTentAtom_congr_ae {G : X × ℝ → E} (h : F =ᵐ[μ.upperHalfSpaceMeasure] G) :
    IsTentAtom F μ ↔ IsTentAtom G μ :=
  ⟨fun hF => hF.mono_ae (hF.aestronglyMeasurable.congr h) (h.mono fun _ hp => by rw [hp]),
    fun hG => hG.mono_ae (hG.aestronglyMeasurable.congr h.symm) (h.mono fun _ hp => by rw [hp])⟩

/-- The zero function is a `T¹₂`-atom if and only if the space is nonempty. -/
@[simp]
theorem isTentAtom_zero_iff {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] :
    IsTentAtom (0 : X × ℝ → E) μ ↔ Nonempty X :=
  ⟨fun h => let ⟨c, _⟩ := h.exists_ball; ⟨c⟩,
    fun ⟨c⟩ => ⟨aestronglyMeasurable_zero, c, 1, one_pos, by simp, by simp⟩⟩

/-- **Atoms from Carleson boxes.** Let `μ` be a doubling measure with constant `D`, and let `F` be
a.e. strongly measurable for `μ.upperHalfSpaceMeasure`. If `‖F ·‖ₑ` vanishes a.e. outside the
Carleson box over `B(c, r)`, and `D` times the integral of `‖F ·‖ₑ²` is at most `μ(B(c, r))⁻¹`, then
`F` is a `T¹₂`-atom. For `r > 0` one can take the ball `B(c, 2 * r)`; for `r ≤ 0` the box is empty
and `F` vanishes a.e. -/
theorem IsDoubling.isTentAtom_of_carlesonBox {D : ℝ≥0} (hD : IsDoubling μ D)
    (hF : AEStronglyMeasurable F μ.upperHalfSpaceMeasure) {c : X} {r : ℝ}
    (hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ carlesonBox c r → ‖F p‖ₑ = 0)
    (hint : (D : ℝ≥0∞) * ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ (μ (ball c r))⁻¹) :
    IsTentAtom F μ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [carlesonBox_eq_empty_of_nonpos hr] at hsupp
    exact ((isTentAtom_zero_iff (E := ℝ)).2 ⟨c⟩).mono_ae hF
      (hsupp.mono fun p hp => (hp (notMem_empty p)).trans_le zero_le)
  refine ⟨hF, c, 2 * r, by positivity, hsupp.mono fun p hp hpT =>
    hp fun h => hpT (carlesonBox_subset_tent_ball c r h), ENNReal.le_inv_iff_mul_le.2 ?_⟩
  refine (mul_le_mul' le_rfl (hD.measure_ball_two_mul_le c r)).trans ?_
  rw [mul_left_comm, ← mul_assoc]
  exact ENNReal.le_inv_iff_mul_le.1 hint

end Basic

section Bounds

variable [OpensMeasurableSpace X]

/-- **The area functional of an atom.** Let `X` be second countable with measurable open sets, let
`μ` be finite on balls, and let `α ≤ 1`. Then the area functional of aperture `α` of every
`T¹₂`-atom has integral at most `1`. -/
theorem IsTentAtom.lintegral_areaFunctional_le_one [TopologicalSpace E] [ENorm E]
    [SecondCountableTopology X] {F : X × ℝ → E} (hF : IsTentAtom F μ)
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {α : ℝ} (hα : α ≤ 1) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤ 1 := by
  obtain ⟨-, c, r, -, hsupp, hint⟩ := hF
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (Measure.lintegral_areaFunctional_le_mul_measure_rpow hfin hα hsupp).trans ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ h0]
  exact ENNReal.rpow_le_one (ENNReal.le_inv_iff_mul_le.1 hint) h0

/-- **Atoms lie in `T¹₂`.** Let `X` be second countable with measurable open sets, and let `μ` be
finite on balls. Then the area functional of every aperture `α` of every `T¹₂`-atom lies in `L^p(μ)`
for every `p ≤ 2`. The case `p = 1`, `hF.memLp_areaFunctional hfin α one_le_two`, says that atoms
lie in `T¹₂`. For `α ≤ 1` the integral of the area functional is at most `1`, by
`TauCeti.IsTentAtom.lintegral_areaFunctional_le_one`. -/
theorem IsTentAtom.memLp_areaFunctional [TopologicalSpace E] [ENorm E] [SecondCountableTopology X]
    {F : X × ℝ → E} (hF : IsTentAtom F μ) (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) (α : ℝ)
    {p : ℝ≥0∞} (hp : p ≤ 2) : MemLp (μ.areaFunctional α F) p μ := by
  obtain ⟨-, c, r, -, hsupp, hint⟩ := hF
  refine Measure.memLp_areaFunctional_of_tent hfin α isBounded_ball hsupp ?_ hp
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
  · -- The tent over a null ball is a null set, so `F` vanishes almost everywhere.
    have hT : μ.upperHalfSpaceMeasure (tent (ball c r)) = 0 :=
      measure_mono_null (tent_subset_prod _) (by simp [h0])
    have hF0 : ∀ᵐ q ∂μ.upperHalfSpaceMeasure, ‖F q‖ₑ ^ 2 = 0 := by
      filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hT] with q hq hqT
      simp [hq hqT]
    simp [lintegral_eq_zero_of_ae_eq_zero hF0]
  · exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 h0) hint

/-- **The area functional of an atom normalized by a Carleson box.** Let open subsets of `X` be
measurable, let `μ` be a locally finite doubling measure with constant `D`, and let `α ≤ 1`. If
`‖F ·‖ₑ` vanishes a.e. outside the Carleson box over `B(c, r)` and the integral of `‖F ·‖ₑ²` is at
most `μ(B(c, r))⁻¹`, both for `μ.upperHalfSpaceMeasure`, then the area functional of `F` of aperture
`α` has integral at most `D^(1/2)`. The function `F` need not be measurable. -/
theorem IsDoubling.lintegral_areaFunctional_le_rpow_of_carlesonBox [ENorm E]
    [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D)
    {F : X × ℝ → E} {α : ℝ} (hα : α ≤ 1) {c : X} {r : ℝ}
    (hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ carlesonBox c r → ‖F p‖ₑ = 0)
    (hint : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤ (μ (ball c r))⁻¹) :
    ∫⁻ x, μ.areaFunctional α F x ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (hD.lintegral_areaFunctional_le_of_carlesonBox hα hsupp).trans
    (mul_le_of_le_one_right' ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ h0]
  exact ENNReal.rpow_le_one (ENNReal.le_inv_iff_mul_le.1 hint) h0

/-- **The pairing of an atom with a function in `T^∞₂`.** Let open subsets of `X` be measurable, and
let `μ` be a locally finite doubling measure with constant `D`. Let `F` be a `T¹₂`-atom and let
`‖G ·‖ₑ` be a.e. measurable for `μ.upperHalfSpaceMeasure`. Then the integral of `‖F ·‖ₑ * ‖G ·‖ₑ` is
at most `D * ‖ν_G‖_C^(1/2)`, where `‖ν_G‖_C` is the Carleson norm of the measure
`μ.squareFunctionMeasure G` with density `‖G ·‖ₑ²`. -/
theorem IsTentAtom.lintegral_enorm_mul_enorm_le [TopologicalSpace E] [ContinuousENorm E] [ENorm E']
    [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D)
    {F : X × ℝ → E} (hF : IsTentAtom F μ) {G : X × ℝ → E'}
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      D * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) := by
  obtain ⟨hFm, c, r, -, hsupp, hint⟩ := hF
  set N := (μ.squareFunctionMeasure G).carlesonNorm μ
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      ≤ (∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
          (D * N ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) :=
        hD.lintegral_enorm_mul_enorm_le_of_tent hFm.eNorm hG hsupp
    _ = D * N ^ (1 / 2 : ℝ) *
          ((∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) * μ (ball c r)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h0]
        ring
    _ ≤ D * N ^ (1 / 2 : ℝ) := mul_le_of_le_one_right'
        (ENNReal.rpow_le_one (ENNReal.le_inv_iff_mul_le.1 hint) h0)

end Bounds

section Example

/-- Let `S` be a measurable subset of the tent over a ball `B(c, r)`, and let `‖e‖ₑ²` times
the `μ.upperHalfSpaceMeasure`-measure of `S` be at most `μ(B(c, r))⁻¹`. Then the function that is
`e` on `S` and zero elsewhere is a `T¹₂`-atom. -/
theorem isTentAtom_indicator_const [TopologicalSpace E] [ESeminormedAddMonoid E] {S : Set (X × ℝ)}
    {c : X} {r : ℝ} (hST : S ⊆ tent (ball c r)) (hS : MeasurableSet S) {e : E}
    (he : ‖e‖ₑ ^ 2 * μ.upperHalfSpaceMeasure S ≤ (μ (ball c r))⁻¹) :
    IsTentAtom (S.indicator fun _ => e) μ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, tent_empty, subset_empty_iff] at hST
    rw [hST, indicator_empty']
    exact isTentAtom_zero_iff.2 ⟨c⟩
  refine ⟨aestronglyMeasurable_const.indicator₀ hS.nullMeasurableSet, c, r, hr,
    ae_of_all _ fun p hp => by rw [indicator_of_notMem fun h => hp (hST h), eNorm_zero], ?_⟩
  have h : (fun p => ‖S.indicator (fun _ => e) p‖ₑ ^ 2) = S.indicator fun _ => ‖e‖ₑ ^ 2 :=
    comp_indicator_const e (fun y => ‖y‖ₑ ^ 2) (by simp)
  rwa [h, lintegral_indicator_const hS]

/-- Let open subsets of `X` be measurable, and let `‖e‖ₑ ≤ μ(B(c, r))⁻¹`. Then the function that is
`e` on `B(c, r / 2) × (r / 4, r / 2)` and zero elsewhere is a `T¹₂`-atom. -/
theorem isTentAtom_indicator_ball_prod_Ioo [OpensMeasurableSpace X] [TopologicalSpace E]
    [ESeminormedAddMonoid E] {c : X} {r : ℝ} {e : E} (he : ‖e‖ₑ ≤ (μ (ball c r))⁻¹) :
    IsTentAtom ((ball c (r / 2) ×ˢ Ioo (r / 4) (r / 2)).indicator fun _ => e) μ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 (show r / 2 ≤ 0 by linarith), empty_prod, indicator_empty']
    exact isTentAtom_zero_iff.2 ⟨c⟩
  refine isTentAtom_indicator_const (c := c) (r := r) ?_
    (measurableSet_ball.prod measurableSet_Ioo) ?_
  · have h := carlesonBox_subset_tent_ball c (r / 2)
    rw [carlesonBox_def, mul_div_cancel₀ r two_ne_zero] at h
    exact (prod_mono_right (Ioo_subset_Ioo_left (by positivity))).trans h
  · have hlog : ENNReal.ofReal (Real.log 2) ≤ 1 :=
      ENNReal.ofReal_le_one.2 ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
    have h := μ.upperHalfSpaceMeasure_prod_Ioo_mul (ball c (r / 2))
      (by positivity : 0 < r / 4) two_pos
    rw [show 2 * (r / 4) = r / 2 by ring] at h
    rw [h, sq, mul_assoc]
    refine (mul_le_of_le_one_right' ?_).trans he
    refine (mul_le_mul' he (mul_le_mul'
      (measure_mono (ball_subset_ball (half_le_self hr.le))) hlog)).trans ?_
    rw [mul_one]
    exact ENNReal.inv_mul_le_one _

/-- **Nonzero atoms.** Let open subsets of `X` be measurable, let `B(c, r)` have finite measure,
and let `B(c, r / 2)` have positive measure. Then there is a real-valued `T¹₂`-atom that is not
`μ.upperHalfSpaceMeasure`-almost everywhere zero. -/
theorem exists_isTentAtom_not_ae_eq_zero [OpensMeasurableSpace X] {c : X} {r : ℝ}
    (hpos : μ (ball c (r / 2)) ≠ 0) (hfin : μ (ball c r) ≠ ∞) :
    ∃ F : X × ℝ → ℝ, IsTentAtom F μ ∧ ¬ F =ᵐ[μ.upperHalfSpaceMeasure] 0 := by
  have hr : 0 < r := not_le.1 fun h =>
    hpos (by rw [ball_eq_empty.2 (show r / 2 ≤ 0 by linarith), measure_empty])
  have hr0 : μ (ball c r) ≠ 0 := fun h =>
    hpos (measure_mono_null (ball_subset_ball (half_le_self hr.le)) h)
  have he : ((μ (ball c r))⁻¹).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 hfin, ENNReal.inv_ne_top.2 hr0⟩
  refine ⟨_, isTentAtom_indicator_ball_prod_Ioo (c := c) (r := r)
    (e := ((μ (ball c r))⁻¹).toReal) ?_, ?_⟩
  · rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · have h := μ.upperHalfSpaceMeasure_prod_Ioo_mul (ball c (r / 2))
      (by positivity : 0 < r / 4) two_pos
    rw [show 2 * (r / 4) = r / 2 by ring] at h
    rw [indicator_ae_eq_zero, Function.support_const he, inter_univ, h]
    exact mul_ne_zero hpos (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'

end Example

end TauCeti
