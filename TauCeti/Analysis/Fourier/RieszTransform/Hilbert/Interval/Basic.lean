/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Interval projections and the Hilbert transform

The Fourier projections onto nondegenerate bounded intervals have a common multiplier norm.
For `1 ≤ p ≤ ∞`, this norm lies between half the Hilbert multiplier norm and that norm,
for arbitrary complex Banach fibres. Norms take values in the extended nonnegative reals,
so the comparisons also apply when no bounded extension exists.

These estimates relate sharp frequency localization to the Hilbert transform and allow a
bound for even one nondegenerate bounded interval projection to control the Hilbert transform.
The projections onto a single point and onto all of `ℝ` are zero and the identity, so they give no
such control.

The projection symbols of all intervals, described as order-connected subsets of `ℝ`, are almost
everywhere limits of symbols of bounded open intervals
(`Set.OrdConnected.exists_ae_tendsto_intervalProjectionSymbol`). This extends the upper estimate
from bounded open intervals to all intervals: if the Hilbert transform is bounded by `C` on
`Lᵖ(ℝ; X)`, then so is the projection onto every order-connected set
(`TauCeti.FourierMultiplierBound.indicator_ordConnected_id`). If it is bounded by `C` on `Lᵖ(ℝ; X)`
or on `Lᵖ(ℝ; Y)`, then the symbol equal to an operator `A : X → Y` on such a set and to zero
elsewhere has Fourier multiplier bound `‖A‖ C`
(`TauCeti.FourierMultiplierBound.indicator_ordConnected_const`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.1, pp. 192–193.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The operator-valued symbol of the Fourier projection onto the open interval `(a,b)`.
Changing endpoint values does not change the associated multiplier. -/
def intervalProjectionSymbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a b : ℝ) : ℝ → X →L[ℂ] X :=
  (Ioo a b).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)

/-- The interval symbol is the indicator of the open interval with values in the operators. -/
theorem intervalProjectionSymbol_def (a b : ℝ) :
    intervalProjectionSymbol X a b =
      (Ioo a b).indicator fun _ ↦ ContinuousLinearMap.id ℂ X := (rfl)

/-- The interval projection symbol agrees almost everywhere with the indicator of the compact
interval with the same endpoints. -/
theorem intervalProjectionSymbol_ae_eq_indicator_Icc (a b : ℝ) :
    intervalProjectionSymbol X a b =ᵐ[volume]
      (Icc a b).indicator fun _ ↦ ContinuousLinearMap.id ℂ X := by
  rw [intervalProjectionSymbol_def]
  exact indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc

/-- The interval symbol is the identity on the interval and zero elsewhere. -/
@[simp]
theorem intervalProjectionSymbol_apply (a b ξ : ℝ) :
    intervalProjectionSymbol X a b ξ =
      if a < ξ ∧ ξ < b then ContinuousLinearMap.id ℂ X else 0 := by
  simp only [intervalProjectionSymbol, indicator, mem_Ioo]

/-- Applying the interval symbol to a function restricts it to the open interval. -/
theorem intervalProjectionSymbol_apply_eq_indicator (a b : ℝ) (g : ℝ → X) :
    (fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) = (Ioo a b).indicator g := by
  ext ξ
  by_cases hξ : ξ ∈ Ioo a b <;> simp [intervalProjectionSymbol, hξ]

/-- Composing an operator with the interval symbol restricts the constant operator
family to the open interval. -/
theorem comp_intervalProjectionSymbol_eq_indicator
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (a b : ℝ) (A : X →L[ℂ] Y) :
    (fun ξ ↦ A.comp (intervalProjectionSymbol X a b ξ)) =
      (Ioo a b).indicator (fun _ ↦ A) := by
  simpa only [intervalProjectionSymbol, ContinuousLinearMap.comp_id] using
    (comp_indicator_const (s := Ioo a b) (ContinuousLinearMap.id ℂ X) A.comp A.comp_zero)

/-- The scalar interval symbol applied to one is the characteristic function of the interval. -/
theorem intervalProjectionSymbol_apply_one (a b ξ : ℝ) :
    intervalProjectionSymbol ℂ a b ξ 1 = if a < ξ ∧ ξ < b then 1 else 0 := by
  rw [intervalProjectionSymbol_apply]
  split_ifs <;> simp

/-- The scalar interval symbol recovers the operator symbol on every complex normed fibre. -/
theorem intervalProjectionSymbol_one_smul_id (a b ξ : ℝ) :
    intervalProjectionSymbol ℂ a b ξ 1 • ContinuousLinearMap.id ℂ X =
      intervalProjectionSymbol X a b ξ := by
  rw [intervalProjectionSymbol_apply_one, intervalProjectionSymbol_apply]
  split_ifs <;> simp

/-- An empty interval has zero projection symbol. -/
@[simp]
theorem intervalProjectionSymbol_eq_zero {a b : ℝ} (hab : b ≤ a) :
    intervalProjectionSymbol X a b = 0 := by
  funext ξ
  simp [intervalProjectionSymbol, Ioo_eq_empty_of_le hab]

/-- Pulling an interval symbol back by an invertible affine map transports its endpoints.
A negative slope reverses their order. -/
theorem intervalProjectionSymbol_comp_affine (a b c d ξ : ℝ) (hc : c ≠ 0) :
    intervalProjectionSymbol X a b (c * ξ + d) =
      intervalProjectionSymbol X
        (if 0 < c then (a - d) / c else (b - d) / c)
        (if 0 < c then (b - d) / c else (a - d) / c) ξ := by
  rcases hc.lt_or_gt with hc | hc
  · simp only [intervalProjectionSymbol_apply, hc.not_gt, ↓reduceIte,
      div_lt_iff_of_neg hc, lt_div_iff_of_neg hc]
    congr 1
    simp only [mul_comm ξ c]
    grind
  · simp only [intervalProjectionSymbol_apply, hc, ↓reduceIte,
      div_lt_iff₀ hc, lt_div_iff₀ hc]
    congr 1
    simp only [mul_comm ξ c]
    grind

/-- The interval symbol is strongly measurable in operator norm. -/
@[fun_prop]
theorem stronglyMeasurable_intervalProjectionSymbol (a b : ℝ) :
    StronglyMeasurable (intervalProjectionSymbol X a b) :=
  stronglyMeasurable_const.indicator measurableSet_Ioo

/-- The interval symbol is jointly strongly measurable in its right endpoint and frequency. -/
@[fun_prop]
theorem stronglyMeasurable_intervalProjectionSymbol_uncurry (a : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ ↦ intervalProjectionSymbol X a z.1 z.2) := by
  have hs : MeasurableSet {z : ℝ × ℝ | a < z.2 ∧ z.2 < z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  convert ((stronglyMeasurable_const (b := ContinuousLinearMap.id ℂ X)).indicator hs) using 1
  ext z
  simp only [intervalProjectionSymbol_apply, indicator_apply, mem_ofPred_eq]

/-- Interval symbols are uniformly essentially bounded and measurable on each vector. -/
theorem isFourierSymbol_intervalProjectionSymbol (a b : ℝ) :
    IsFourierSymbol volume (intervalProjectionSymbol X a b) := by
  refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [intervalProjectionSymbol_apply]
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  · exact ((ContinuousLinearMap.apply ℂ X x).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_intervalProjectionSymbol a b)).aestronglyMeasurable

/-- An interval projection is half the difference of two modulated Hilbert transforms,
multiplied by `i`. The identity holds away from the interval endpoints. -/
theorem intervalProjectionSymbol_ae_eq_smul_sub_rieszSymbol {a b : ℝ} (hab : a ≤ b) :
    intervalProjectionSymbol X a b =ᵐ[volume]
      fun ξ ↦ (Complex.I / 2) •
        (rieszSymbol (1 : ℝ) (ξ - a) • ContinuousLinearMap.id ℂ X -
          rieszSymbol (1 : ℝ) (ξ - b) • ContinuousLinearMap.id ℂ X) := by
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with ξ ha hb
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  all_goals simp only [intervalProjectionSymbol_apply, rieszSymbol_real, one_mul]
  · simp [ha.not_gt, Real.sign_of_neg (sub_neg.mpr ha),
      Real.sign_of_neg (sub_neg.mpr hb)]
  · exact (not_lt_of_ge hab (hb.trans ha)).elim
  · rw [ite_eq_left ⟨ha, hb⟩,
      Real.sign_of_pos (sub_pos.mpr ha), Real.sign_of_neg (sub_neg.mpr hb)]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_neg]
    rw [← sub_smul, smul_smul]
    norm_num [mul_sub, div_mul_eq_mul_div]
  · simp [hb.not_gt, Real.sign_of_pos (sub_pos.mpr ha),
      Real.sign_of_pos (sub_pos.mpr hb)]

/-- Signed expanding interval symbols converge pointwise in operator norm to the Hilbert
symbol, including at the origin where both sides vanish. -/
theorem tendsto_smul_sub_intervalProjectionSymbol (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ -Complex.I •
      (intervalProjectionSymbol X 0 (n + 1) ξ -
        intervalProjectionSymbol X (-(n + 1)) 0 ξ)) atTop
      (𝓝 (rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [((tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)).eventually (eventually_gt_atTop |ξ|)]
    with n hn
  have hleft : -(n + 1 : ℝ) < ξ := by linarith [neg_abs_le ξ]
  have hright : ξ < n + 1 := by linarith [le_abs_self ξ]
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · simp only [intervalProjectionSymbol_apply,
      hleft, hright, hξ, hξ.not_gt, and_true, ite_true, ite_false,
      rieszSymbol_real, Real.sign_of_neg hξ]
    simp
  · simp [intervalProjectionSymbol_apply]
  · simp only [intervalProjectionSymbol_apply,
      hright, hξ, hξ.not_gt, rieszSymbol_real, Real.sign_of_pos hξ]
    simp

variable (X) in
/-- For every order-connected subset `I` of `ℝ` there are bounded open intervals whose projection
symbols converge almost everywhere in operator norm to the symbol equal to the identity on `I` and
to zero elsewhere. -/
theorem _root_.Set.OrdConnected.exists_ae_tendsto_intervalProjectionSymbol {I : Set ℝ}
    (hI : I.OrdConnected) :
    ∃ a b : ℕ → ℝ, ∀ᵐ ξ ∂volume,
      Tendsto (fun n ↦ intervalProjectionSymbol X (a n) (b n) ξ) atTop
        (𝓝 (I.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ)) := by
  obtain ⟨a, b, hmono, rfl⟩ := hI.exists_monotone_iUnion_Icc_eq
  refine ⟨a, b, ?_⟩
  filter_upwards [ae_all_iff.2 fun n ↦
    intervalProjectionSymbol_ae_eq_indicator_Icc (X := X) (a n) (b n)] with ξ hξ
  simp only [hξ]
  exact tendsto_const_nhds.congr' (hmono.indicator_eventuallyEq_iUnion _ _ ξ).symm

/-- On integrable frequency data, an interval projection is half the difference of the
two translated Hilbert multipliers, multiplied by `i`. The identity is pointwise in space,
since the endpoint discrepancies in frequency have measure zero. -/
theorem fourierInv_intervalProjectionSymbol_eq_smul_sub {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) =
      (Complex.I / 2) •
        (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - a) • g ξ) -
          𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - b) • g ξ)) := by
  have hi (t : ℝ) : Integrable (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - t) • g ξ) := by
    refine hg.bdd_smul 1
      ((measurable_rieszSymbol (1 : ℝ)).comp (measurable_id.sub_const t)).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    simpa using norm_rieszSymbol_le (1 : ℝ) (ξ - t)
  have heq : (fun ξ ↦ intervalProjectionSymbol X a b ξ (g ξ)) =ᵐ[volume]
      (Complex.I / 2) • ((fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - a) • g ξ) -
        (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - b) • g ξ)) := by
    filter_upwards [intervalProjectionSymbol_ae_eq_smul_sub_rieszSymbol (X := X) hab]
      with ξ hξ
    rw [hξ]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.id_apply]
  rw [funext (Real.fourierInv_congr_ae heq), Real.fourierInv_const_smul,
    (hi a).fourierInv_sub (hi b)]

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A bound for one nondegenerate interval projection bounds every bounded interval projection,
including empty intervals. -/
theorem FourierMultiplierBound.intervalProjection
    {a b : ℝ} (h : FourierMultiplierBound p (intervalProjectionSymbol X a b) C)
    (hp : p ≠ 0) (hab : a < b) (c d : ℝ) :
    FourierMultiplierBound p (intervalProjectionSymbol X c d) C := by
  by_cases hcd : c < d
  swap
  · simpa only [intervalProjectionSymbol_eq_zero (le_of_not_gt hcd)] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X) (C := C))
  let r := (b - a) / (d - c)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have heq : intervalProjectionSymbol X c d =
      fun ξ ↦ intervalProjectionSymbol X a b (r * (ξ - (c - a / r))) := by
    funext ξ
    rw [intervalProjectionSymbol_apply, intervalProjectionSymbol_apply]
    have hrd : r * (d - c) = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne')
    have har : r * (a / r) = a := mul_div_cancel₀ _ hr.ne'
    have hiff : (c < ξ ∧ ξ < d) ↔
        (a < r * (ξ - (c - a / r)) ∧ r * (ξ - (c - a / r)) < b) := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
    simp only [hiff]
  apply FourierMultiplierBound.of_eLpNorm_le hp (isFourierSymbol_intervalProjectionSymbol c d)
  intro g hg hgp
  rw [heq]
  exact eLpNorm_fourierInv_symbol_comp_sub_const_le
    (fun v hv hvp ↦ eLpNorm_fourierInv_symbol_comp_smul_le
      (fun w hw hwp ↦ (h.memLp_and_eLpNorm_le hw hwp).2) hr.ne' hv hvp)
    (c - a / r) hg hgp

section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {a b : ℝ}

/-- An interval-projection bound on the input space controls a constant operator symbol
restricted to the same open interval. -/
theorem FourierMultiplierBound.indicator_Ioo_const
    (hI : FourierMultiplierBound p (intervalProjectionSymbol X a b) C) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p ((Ioo a b).indicator (fun _ ↦ A)) (‖A‖₊ * C) := by
  rw [intervalProjectionSymbol_def] at hI
  exact hI.indicator_const A

/-- An interval-projection bound on the output space controls a constant operator symbol
restricted to the same open interval. -/
theorem FourierMultiplierBound.indicator_Ioo_const_of_codomain
    (hI : FourierMultiplierBound p (intervalProjectionSymbol Y a b) C) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p ((Ioo a b).indicator (fun _ ↦ A)) (‖A‖₊ * C) := by
  rw [intervalProjectionSymbol_def] at hI
  exact hI.indicator_const_of_codomain A

end

/-- All nondegenerate bounded interval projections have the same optimal multiplier norm. -/
theorem fourierMultiplierNorm_intervalProjectionSymbol_eq {a b c d : ℝ}
    (hp : p ≠ 0) (hab : a < b) (hcd : c < d) :
    fourierMultiplierNorm p (intervalProjectionSymbol X a b) =
      fourierMultiplierNorm p (intervalProjectionSymbol X c d) := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun _ h ↦
      (h.intervalProjection hp hcd a b).norm_le
  · exact le_fourierMultiplierNorm_iff.mpr fun _ h ↦
      (h.intervalProjection hp hab c d).norm_le

/-- A Hilbert multiplier bound controls every bounded interval projection with the same
constant. No UMD or Hilbert-space hypothesis on the fibre is required. -/
theorem FourierMultiplierBound.intervalProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : ℝ) :
    FourierMultiplierBound p (intervalProjectionSymbol X a b) C := by
  by_cases hab : a < b
  swap
  · simpa only [intervalProjectionSymbol_eq_zero (le_of_not_gt hab)] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := X) (C := C))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have ht (t : ℝ) : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - t) • ContinuousLinearMap.id ℂ X) C := by
    apply FourierMultiplierBound.of_eLpNorm_le hp0
    · refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
      · calc
          _ ≤ ‖rieszSymbol (1 : ℝ) (ξ - t)‖ * ‖ContinuousLinearMap.id ℂ X‖ :=
            norm_smul_le _ _
          _ ≤ 1 * 1 := mul_le_mul
            ((norm_rieszSymbol_le (1 : ℝ) (ξ - t)).trans_eq (by simp))
            ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          Function.comp_apply, id_eq] using
          (((measurable_rieszSymbol (1 : ℝ)).comp
            (measurable_id.sub_const t)).aestronglyMeasurable.smul_const x)
    · exact fun g hg hgp ↦ eLpNorm_fourierInv_symbol_comp_sub_const_le
        (fun v hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) t hg hgp
  have hbound := (((ht a).sub (ht b) hp).smul (Complex.I / 2)).congr
    (intervalProjectionSymbol_ae_eq_smul_sub_rieszSymbol hab.le).symm
  simpa [nnNorm_div, ← two_mul, ← mul_assoc] using hbound

/-- A Hilbert multiplier bound controls the projection onto every order-connected subset of `ℝ`
with the same constant. -/
theorem FourierMultiplierBound.indicator_ordConnected_id
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) {I : Set ℝ} (hI : I.OrdConnected) :
    FourierMultiplierBound p (I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X) C := by
  obtain ⟨a, b, hlim⟩ := hI.exists_ae_tendsto_intervalProjectionSymbol X
  exact .of_ae_tendsto (zero_lt_one.trans_le hp).ne'
    (fun n ↦ (stronglyMeasurable_intervalProjectionSymbol (a n) (b n)).aestronglyMeasurable)
    (fun n ↦ h.intervalProjection_of_hilbert hp (a n) (b n))
    (hlim.mono fun _ hξ x ↦ hξ.eval_const x)

/-- If the Hilbert transform is bounded by `C` on the input or on the output space, then the symbol
equal to a fixed operator `A` on an order-connected subset of `ℝ` and to zero elsewhere has Fourier
multiplier bound `‖A‖ C`. -/
theorem FourierMultiplierBound.indicator_ordConnected_const
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) {I : Set ℝ} (hI : I.OrdConnected) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p (I.indicator fun _ ↦ A) (‖A‖₊ * C) := by
  rcases hH with hX | hY
  · exact (hX.indicator_ordConnected_id hp hI).indicator_const A
  · exact (hY.indicator_ordConnected_id hp hI).indicator_const_of_codomain A

/-- A bound for one nondegenerate interval projection controls the Hilbert transform with
twice that constant. Expanding positive and negative intervals recover the Hilbert symbol. -/
theorem FourierMultiplierBound.hilbert_of_intervalProjection {a b : ℝ}
    (h : FourierMultiplierBound p (intervalProjectionSymbol X a b) C)
    (hp : 1 ≤ p) (hab : a < b) :
    FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (C + C) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let M (n : ℕ) : ℝ → X →L[ℂ] X :=
    -Complex.I • (intervalProjectionSymbol X 0 (n + 1) -
      intervalProjectionSymbol X (-(n + 1)) 0)
  have hM (n : ℕ) : FourierMultiplierBound p (M n) (C + C) := by
    have hpos := h.intervalProjection hp0 hab 0 (n + 1)
    have hneg := h.intervalProjection hp0 hab (-(n + 1)) 0
    simpa [M] using (hpos.sub hneg hp).smul (-Complex.I)
  refine FourierMultiplierBound.of_ae_tendsto hp0
    (M := M) (fun n ↦ ?_) hM ?_
  · exact ((stronglyMeasurable_intervalProjectionSymbol 0 (n + 1)).sub
      (stronglyMeasurable_intervalProjectionSymbol (-(n + 1)) 0)).const_smul
        (-Complex.I) |>.aestronglyMeasurable
  · exact ae_of_all _ fun ξ x ↦
      ((ContinuousLinearMap.apply ℂ X x).continuous.tendsto _).comp
        (tendsto_smul_sub_intervalProjectionSymbol (X := X) ξ)

/-- The optimal norm of an interval projection is at most the Hilbert multiplier norm,
including when the latter is infinite. -/
theorem fourierMultiplierNorm_intervalProjectionSymbol_le_hilbert
    (hp : 1 ≤ p) (a b : ℝ) :
    fourierMultiplierNorm p (intervalProjectionSymbol X a b) ≤
      fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) :=
  le_fourierMultiplierNorm_iff.mpr fun _ h ↦ (h.intervalProjection_of_hilbert hp a b).norm_le

/-- Every nondegenerate interval projection has norm at least half the Hilbert multiplier
norm. Thus a finite bound on any such projection forces a bounded Hilbert multiplier. -/
theorem half_fourierMultiplierNorm_hilbert_le_intervalProjectionSymbol
    (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) / 2 ≤
      fourierMultiplierNorm p (intervalProjectionSymbol X a b) := by
  rw [ENNReal.div_le_iff' (by norm_num) (by norm_num),
    fourierMultiplierNorm_def (m := intervalProjectionSymbol X a b),
    ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  exact le_iInf fun C ↦ by
    simpa only [two_mul, ENNReal.coe_add] using
      (C.property.hilbert_of_intervalProjection hp hab).norm_le

end TauCeti
