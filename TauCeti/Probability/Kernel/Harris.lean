/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.MeasureTheory.Integral.Bochner.SMulMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Kernel.Composition.TotalVariation
import Mathlib.Probability.Kernel.Integral

/-!
# Harris's theorem

Let `P` be a Markov kernel on a measurable space `E` and let `V : E → ℝ` be measurable.
Assume the drift inequality
`∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)` for every `x`,
with `0 ≤ ρ < 1` and `0 ≤ C`. Assume `α ν ≤ P x` when `V x ≤ R`, where `α > 0`,
`ν` is a probability measure and `2 * C / (1 - ρ) < R`. Then there is a unique invariant
probability `π`. If `V` is also nonnegative, it is integrable for `π` with
`∫ V ∂π ≤ C / (1 - ρ)`. In this nonnegative case, there are constants `c` and `0 ≤ r < 1`
depending only on
`ρ`, `C`, `α` and `R` such that for every measurable `f` with `|f| ≤ 1 + V`,
`|∫ f ∂(Pⁿ x) - ∫ f ∂π| ≤ c rⁿ (1 + V x)`.

The proof uses the weight `d(x, y) = 2 + β V x + β V y`. This is the weighted distance
`d_β(x, y) = 1_{x ≠ y} (2 + β V x + β V y)` of Hairer and Mattingly without the indicator
`1_{x ≠ y}`. They give the same Lipschitz condition, since `|φ x - φ y| = 0` when `x = y`
and the condition holds on the diagonal for either weight.
For a suitable `β > 0`, applying `P` contracts the Lipschitz constant of a function with respect
to `d` by a factor `r < 1`. The laws `Pⁿ x` are then Cauchy uniformly over measurable sets, and
the limit is the invariant probability.

## References

* M. Cipollina, *MCMC*, Lean modules `MCMC.ToMathlib.Probability.Kernel.Harris` and
  `MCMC.ToMathlib.Probability.Kernel.Contraction`. See the near/far contraction and
  affine-weight centering and integration arguments.

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorems 1.2 and 1.3.
-/

public section

open MeasureTheory Set Filter Topology
open ProbabilityTheory.Kernel TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- If `V` is nonnegative and measurable and its `ENNReal.ofReal` integral under each
row `P x` is bounded by `ENNReal.ofReal (ρ * V x + C)`, then `V` is integrable under every
row. -/
theorem Kernel.integrable_of_drift (P : Kernel E E) {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ}
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) (x : E) :
    Integrable V (P x) := by
  refine ⟨hV.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)]
  exact (hdrift x).trans_lt ENNReal.ofReal_lt_top

/-- For a nonnegative measurable function `V` and nonnegative constants `ρ` and `C`,
an upper bound of `ENNReal.ofReal (ρ * V x + C)` on the `ENNReal.ofReal` integral of `V`
under every row implies the real integral bound `ρ * V x + C`. -/
theorem Kernel.integral_le_of_drift (P : Kernel E E) {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) (x : E) :
    ∫ y, V y ∂(P x) ≤ ρ * V x + C := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hV.aestronglyMeasurable]
  have hρC : 0 ≤ ρ * V x + C := by nlinarith [hV0 x]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdrift x)).trans_eq (ENNReal.toReal_ofReal hρC)

end ProbabilityTheory

namespace ProbabilityTheory

/-- Drift constant used in the Harris contraction proof, with a positive choice
when `C = 0` under the hypotheses of that proof. -/
private noncomputable def harrisK (ρ C R : ℝ) : ℝ := if C = 0 then R * (1 - ρ) / 4 else C

private theorem harrisK_pos {ρ C R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C) (hR : 2 * C / (1 - ρ) < R) :
    0 < harrisK ρ C R := by
  unfold harrisK
  split_ifs with h
  · have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hR
    positivity
  · exact lt_of_le_of_ne hC (Ne.symm h)

private theorem le_harrisK {ρ C R : ℝ} (hρ1 : ρ < 1) (hR : 2 * C / (1 - ρ) < R) :
    C ≤ harrisK ρ C R := by
  unfold harrisK
  split_ifs with h
  · rw [h]
    have hR0 : 0 < R := by simpa [h] using hR
    positivity
  · exact le_rfl

private theorem harrisK_lt {ρ C R : ℝ} (hρ1 : ρ < 1) (hR : 2 * C / (1 - ρ) < R) :
    2 * harrisK ρ C R / (1 - ρ) < R := by
  unfold harrisK
  split_ifs with h
  · have hR0 : 0 < R := by simpa [h] using hR
    have h1 : 1 - ρ ≠ 0 := by linarith
    field_simp
    nlinarith
  · exact hR

private theorem two_mul_harrisK_div_lt {ρ C R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hR : 2 * C / (1 - ρ) < R) : 2 * harrisK ρ C R / R < 1 - ρ := by
  have h := harrisK_lt hρ1 hR
  rw [div_lt_iff₀ (by linarith : 0 < 1 - ρ)] at h
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hR
  rw [div_lt_iff₀ hR0]
  linarith

/-- The weight coefficient `β = α / (2K)`. -/
private noncomputable def harrisBeta (ρ C α R : ℝ) : ℝ := α / 2 / harrisK ρ C R

/-- The contraction factor. -/
private noncomputable def harrisRate (ρ C α R : ℝ) : ℝ :=
  max (max (1 - α / 2) ρ)
    ((2 + R * harrisBeta ρ C α R * ((ρ + 2 * harrisK ρ C R / R + 1) / 2)) /
      (2 + R * harrisBeta ρ C α R))

end ProbabilityTheory

namespace ProbabilityTheory

private theorem harrisBeta_pos {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hR : 2 * C / (1 - ρ) < R) : 0 < harrisBeta ρ C α R :=
  div_pos (by linarith) (harrisK_pos hρ1 hC hR)

private theorem harrisBeta_mul_harrisK {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hR : 2 * C / (1 - ρ) < R) : harrisBeta ρ C α R * harrisK ρ C R = α / 2 := by
  unfold harrisBeta
  exact div_mul_cancel₀ _ (harrisK_pos hρ1 hC hR).ne'

private theorem harrisRate_lt_one {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) : harrisRate ρ C α R < 1 := by
  have hβ := harrisBeta_pos hρ1 hC hα hR
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hR
  unfold harrisRate
  refine max_lt (max_lt ?_ hρ1) ?_
  · linarith
  · rw [div_lt_one (by positivity)]
    have hγ : (ρ + 2 * harrisK ρ C R / R + 1) / 2 < 1 := by
      have := two_mul_harrisK_div_lt hρ1 hC hR
      rw [div_lt_one (by norm_num)]
      linarith
    have hpos : 0 < R * harrisBeta ρ C α R := mul_pos hR0 hβ
    nlinarith [mul_lt_mul_of_pos_left hγ hpos]

private theorem harrisRate_nonneg {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) : 0 ≤ harrisRate ρ C α R :=
  le_max_of_le_left (le_max_of_le_right hρ0)

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The weight `2 + β * V x + β * V y` in the Harris contraction estimate.
For nonnegative `β` and `V` it is positive even on the diagonal. -/
private def harrisWeight (β : ℝ) (V : E → ℝ) (x y : E) : ℝ := 2 + β * V x + β * V y

-- The arithmetic estimate when the two starting points have a large total weight.
private theorem harris_far_linear_le {ρ C α R s : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (hs : R ≤ s) :
    harrisBeta ρ C α R * ρ * s + 2 * harrisBeta ρ C α R * harrisK ρ C R ≤
      harrisBeta ρ C α R * ((ρ + 2 * harrisK ρ C R / R + 1) / 2) * s := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  have hK0 : 0 < K := harrisK_pos hρ1 hC hR
  set γ := (ρ + 2 * K / R + 1) / 2
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hR
  have hgap : 2 * K ≤ (γ - ρ) * R := by
    have : γ - ρ = (2 * K / R + 1 - ρ) / 2 := by ring
    rw [this]
    have : 2 * K / R ≤ 1 - ρ := (two_mul_harrisK_div_lt hρ1 hC hR).le
    have hKR : 2 * K ≤ (1 - ρ) * R := (div_le_iff₀ hR0).1 this
    have heq : (2 * K / R + 1 - ρ) / 2 * R = K + (1 - ρ) * R / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  have : (γ - ρ) * R ≤ (γ - ρ) * s := by
    apply mul_le_mul_of_nonneg_left hs
    have : ρ ≤ γ := by
      simp only [γ]
      have : 0 ≤ 2 * K / R := by positivity
      linarith
    linarith
  nlinarith [hβ0]

private theorem harris_far_le {ρ C α R L s : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (hL : 0 ≤ L) (hs : R ≤ s) :
    L * (2 + harrisBeta ρ C α R * ρ * s + 2 * harrisBeta ρ C α R * harrisK ρ C R) ≤
      harrisRate ρ C α R * L * (2 + harrisBeta ρ C α R * s) := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  set r := harrisRate ρ C α R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  set γ := (ρ + 2 * K / R + 1) / 2
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)) hR
  have hs0 : 0 ≤ s := hR0.le.trans hs
  have hγs : β * ρ * s + 2 * β * K ≤ β * γ * s := harris_far_linear_le hρ1 hC hα hR hs
  have hγ1 : γ ≤ 1 := by
    have := two_mul_harrisK_div_lt hρ1 hC hR
    simp only [γ]
    linarith
  have hfrac : 2 + β * γ * s ≤ r * (2 + β * s) := by
    have hr : (2 + R * β * γ) / (2 + R * β) ≤ r := by
      simp only [r, harrisRate, γ, β, K]
      exact le_max_right _ _
    have hden : 0 < 2 + β * s := by linarith [mul_nonneg hβ0 hs0]
    have hdenR : 0 < 2 + R * β := by positivity
    -- decreasing ratio
    have hratio : (2 + β * γ * s) / (2 + β * s) ≤
        (2 + R * β * γ) / (2 + R * β) := by
      rw [div_le_div_iff₀ hden hdenR]
      nlinarith [mul_nonneg (mul_nonneg hβ0 (sub_nonneg.2 hs)) (sub_nonneg.2 hγ1)]
    have := hratio.trans hr
    rwa [div_le_iff₀ hden] at this
  have hLsum : L * (2 + β * ρ * s + 2 * β * K) ≤
      L * (2 + β * γ * s) := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  calc L * (2 + β * ρ * s + 2 * β * K)
      ≤ L * (2 + β * γ * s) := hLsum
    _ ≤ L * (r * (2 + β * s)) := mul_le_mul_of_nonneg_left hfrac hL
    _ = r * L * (2 + β * s) := by ring

omit [MeasurableSpace E] in
private theorem harris_near_le {ρ C α R L : ℝ} (hL : 0 ≤ L)
    (hβ0 : 0 ≤ harrisBeta ρ C α R) {V : E → ℝ} (x y : E) (hx : 0 ≤ V x) (hy : 0 ≤ V y)
    (a b A : ℝ)
    (h1 : a ≤ L * (1 + harrisBeta ρ C α R * (ρ * V x + C)))
    (h2 : b ≤ L * (1 + harrisBeta ρ C α R * (ρ * V y + C)))
    (hνwge : L ≤ A) (hα : 0 < α) (hCK : C ≤ harrisK ρ C R)
    (hβK : harrisBeta ρ C α R * harrisK ρ C R = α / 2) :
    (a - α * A) + (b - α * A) ≤
      harrisRate ρ C α R * L * harrisWeight (harrisBeta ρ C α R) V x y := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  set r := harrisRate ρ C α R
  have hαw : α * L ≤ α * A := mul_le_mul_of_nonneg_left hνwge hα.le
  have hbound : (a - α * A) + (b - α * A) ≤ L * (2 * (1 - α / 2) + β * ρ * (V x + V y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hCK (mul_nonneg hL hβ0), hβK]
  have hr1 : 1 - α / 2 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrρ : ρ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  refine hbound.trans ?_
  simp only [harrisWeight]
  have hs0 : 0 ≤ V x + V y := by linarith
  nlinarith [mul_nonneg hL (sub_nonneg.2 hr1),
    mul_nonneg (mul_nonneg hL hβ0) (mul_nonneg (sub_nonneg.2 hrρ) hs0)]

private theorem integral_harrisWeight {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ}
    (hVi : Integrable V μ) (β L : ℝ) (x : E) :
    ∫ y, L * harrisWeight β V x y ∂μ = L * (2 + β * V x + β * ∫ y, V y ∂μ) := by
  unfold harrisWeight
  rw [integral_const_mul, integral_add (integrable_const _) (hVi.const_mul β),
    integral_const_mul]
  simp

omit [MeasurableSpace E] in
private theorem exists_center_of_forall_abs_sub_le_harrisWeight {V φ : E → ℝ} {β L : ℝ}
    (hlip : ∀ x y, |φ x - φ y| ≤ L * harrisWeight β V x y) :
    ∃ a, ∀ z, |φ z - a| ≤ L * (1 + β * V z) := by
  apply TauCeti.exists_forall_abs_sub_le_of_abs_sub_le_add
  intro u v
  have huv := hlip u v
  simp only [harrisWeight] at huv
  linarith

-- One step of the kernel contracts the Lipschitz constant for the weight `2 + β V x + β V y`.
private theorem abs_integral_sub_integral_le_harrisRate (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x)
    {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * harrisWeight (harrisBeta ρ C α R) V x y) (x y : E) :
    |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
      harrisRate ρ C α R * L * harrisWeight (harrisBeta ρ C α R) V x y := by
  -- Center the function and bound the centered function by a linear weight.
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  have hCK : C ≤ K := le_harrisK hρ1 hR
  let w : E → ℝ := fun z ↦ L * (1 + β * V z)
  have hw_int (μ : Measure E) [IsProbabilityMeasure μ] (h : Integrable V μ) :
      ∫ u, w u ∂μ = L + L * β * ∫ u, V u ∂μ := by
    simp only [w, integral_const_mul, integral_add (integrable_const 1) (h.const_mul β)]
    simp [mul_add, mul_assoc]
  obtain ⟨a, ha⟩ := exists_center_of_forall_abs_sub_le_harrisWeight hlip
  have hVi : ∀ z, Integrable V (P z) := fun z ↦ Kernel.integrable_of_drift P hV hV0 hdrift z
  have hwi : ∀ z, Integrable w (P z) := fun z ↦
    ((integrable_const 1).add ((hVi z).const_mul β)).const_mul L
  have hwint : ∀ z, ∫ u, w u ∂(P z) ≤ L * (1 + β * (ρ * V z + C)) := by
    intro z
    rw [hw_int _ (hVi z)]
    linarith [mul_le_mul_of_nonneg_left (P.integral_le_of_drift hV hV0 hρ0 hC hdrift z)
      (mul_nonneg hL hβ0)]
  by_cases hs : R ≤ V x + V y
  · -- far case
    have hzero (z : E) : ENNReal.ofReal (0 : ℝ) • ν ≤ P z := by
      simpa only [ENNReal.ofReal_zero, zero_smul] using (Measure.zero_le (P z))
    have hdiff : |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
        ∫ z, w z ∂(P x) + ∫ z, w z ∂(P y) := by
      simpa only [zero_mul, sub_zero] using
        (abs_integral_sub_integral_le_of_smul_le_of_ae_abs_sub_le (ν := ν) (α := 0)
          le_rfl (hzero x) (hzero y) hφ.aestronglyMeasurable hφ.aestronglyMeasurable
          (hwi x) (hwi y) (ae_of_all _ ha) (ae_of_all _ ha))
    have hsum : ∫ z, w z ∂(P x) + ∫ z, w z ∂(P y) ≤
        L * (2 + β * ρ * (V x + V y) + 2 * β * K) := by
      nlinarith [hwint x, hwint y, mul_le_mul_of_nonneg_left hCK (mul_nonneg hL hβ0)]
    have := harris_far_le hρ1 hC hα hR hL hs
    refine (hdiff.trans hsum).trans (this.trans_eq ?_)
    simp only [β, harrisWeight]; ring
  · -- near case
    obtain ⟨hxR, hyR⟩ : V x ≤ R ∧ V y ≤ R :=
      ⟨by linarith [hV0 x, hV0 y], by linarith [hV0 x, hV0 y]⟩
    have hνV : Integrable V ν :=
      (integrable_smul_measure (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top).1
        ((hVi x).mono_measure (hmin x hxR))
    have hdiff := abs_integral_sub_integral_le_of_smul_le_of_ae_abs_sub_le
      hα.le (hmin x hxR) (hmin y hyR) hφ.aestronglyMeasurable hφ.aestronglyMeasurable
      (hwi x) (hwi y) (ae_of_all _ ha) (ae_of_all _ ha)
    have hνwge : L ≤ ∫ z, w z ∂ν := by
      rw [hw_int ν hνV]
      linarith [mul_nonneg (mul_nonneg hL hβ0) (integral_nonneg (μ := ν) hV0)]
    exact hdiff.trans (harris_near_le hL hβ0 x y (hV0 x) (hV0 y) _ _ _
      (hwint x) (hwint y) hνwge hα hCK (harrisBeta_mul_harrisK hρ1 hC hR))

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Suppose a Markov kernel satisfies the drift inequality with a nonnegative measurable
function `V` and constants `0 ≤ ρ < 1` and `0 ≤ C`: the `ENNReal.ofReal` integral of `V`
under each row is at most `ENNReal.ofReal (ρ * V x + C)`. Then `V` is integrable under each
iterate `(P ^ n) x`, with integral at most `ρ ^ n * V x + C / (1 - ρ)`. -/
theorem Kernel.integrable_and_integral_pow_le_of_drift (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (n : ℕ) (x : E) :
    Integrable V ((P ^ n) x) ∧ ∫ y, V y ∂((P ^ n) x) ≤ ρ ^ n * V x + C / (1 - ρ) := by
  have hB : 0 ≤ C / (1 - ρ) := div_nonneg hC (by linarith)
  have hBρ : ρ * (C / (1 - ρ)) + C = C / (1 - ρ) := by
    have : 1 - ρ ≠ 0 := by linarith
    field_simp
    ring
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_apply]
    constructor
    · exact integrable_dirac' hV.stronglyMeasurable (by simp)
    · rw [integral_dirac' V x hV.stronglyMeasurable, pow_zero, one_mul]
      linarith
  | succ n ih =>
    have heq : (P ^ (n + 1)) x = ((P ^ n) x).bind P := by
      rw [pow_succ', Kernel.mul_def, Kernel.comp_apply]
    have hsucc : Integrable V ((P ^ (n + 1)) x) := by
      rw [heq]
      have hnonneg : ∀ z, 0 ≤ ∫ y, V y ∂(P z) := fun _ ↦ integral_nonneg hV0
      refine (Measure.integrable_bind_iff P.aemeasurable hV.aestronglyMeasurable).2
        ⟨ae_of_all _ (P.integrable_of_drift hV hV0 hdrift), ?_⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg (hV0 _)]
      refine ((integrable_const C).add (ih.1.const_mul ρ)).mono'
        (hV.stronglyMeasurable.integral_kernel (κ := P)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg z), Pi.add_apply, add_comm C]
      exact P.integral_le_of_drift hV hV0 hρ0 hC hdrift z
    refine ⟨hsucc, ?_⟩
    have hb : Integrable V (((P ^ n) x).bind P) := by rwa [← heq]
    have hout := Measure.integrable_integral_bind P.aemeasurable hb
    rw [heq, Measure.integral_bind P.aemeasurable hb]
    calc ∫ z, ∫ y, V y ∂(P z) ∂((P ^ n) x)
        ≤ ∫ z, (ρ * V z + C) ∂((P ^ n) x) :=
          integral_mono hout ((ih.1.const_mul ρ).add (integrable_const C))
            (fun z ↦ Kernel.integral_le_of_drift P hV hV0 hρ0 hC hdrift z)
      _ = ρ * (∫ z, V z ∂((P ^ n) x)) + C := by
          rw [integral_add (ih.1.const_mul ρ) (integrable_const C), integral_const_mul]
          simp
      _ ≤ ρ * (ρ ^ n * V x + C / (1 - ρ)) + C := by
          gcongr
          exact ih.2
      _ = ρ ^ (n + 1) * V x + C / (1 - ρ) := by
          rw [pow_succ]
          linarith [hBρ]

private theorem abs_integral_pow_sub_integral_pow_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x)
    {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * harrisWeight (harrisBeta ρ C α R) V x y)
    (n : ℕ) (x y : E) :
    |∫ z, φ z ∂((P ^ n) x) - ∫ z, φ z ∂((P ^ n) y)| ≤
      harrisRate ρ C α R ^ n * L * harrisWeight (harrisBeta ρ C α R) V x y := by
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Kernel.one_apply, Kernel.one_apply,
      integral_dirac' φ x hφ.stronglyMeasurable, integral_dirac' φ y hφ.stronglyMeasurable]
    simpa using hlip x y
  | succ n ih =>
    let ψ : E → ℝ := fun z ↦ ∫ w, φ w ∂((P ^ n) z)
    have hψ : Measurable ψ := (hφ.stronglyMeasurable.integral_kernel (κ := P ^ n)).measurable
    have hLn : 0 ≤ harrisRate ρ C α R ^ n * L := mul_nonneg (pow_nonneg hr n) hL
    have hstep := abs_integral_sub_integral_le_harrisRate P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
        hdrift hmin hψ hLn
      (fun a b ↦ ih a b) x y
    have hleft (v : E) :
        ∫ z, φ z ∂((P ^ (n + 1)) v) = ∫ z, ∫ w, φ w ∂((P ^ n) z) ∂(P v) := by
      have hi :=
        (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift (n + 1) v).1
      rw [pow_succ, Kernel.mul_def] at hi ⊢
      have hbound : ∀ y, |φ y| ≤ (|φ v| + L * (2 + harrisBeta ρ C α R * V v)) +
          (L * harrisBeta ρ C α R) * V y := fun y ↦ by
        have h1 := hlip y v
        have h2 : |φ y| ≤ |φ y - φ v| + |φ v| := by
          simpa using abs_add_le (φ y - φ v) (φ v)
        simp only [harrisWeight] at h1
        nlinarith
      exact Kernel.integral_comp
        (((integrable_const (|φ v| + L * (2 + harrisBeta ρ C α R * V v))).add
          (hi.const_mul (L * harrisBeta ρ C α R))).mono' hφ.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound y))
    rw [hleft x, hleft y]
    refine hstep.trans_eq ?_
    rw [pow_succ]
    ring

private theorem abs_pow_apply_real_sub_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A)
    (n : ℕ) (x y : E) :
    |((P ^ n) x).real A - ((P ^ n) y).real A| ≤
      harrisRate ρ C α R ^ n * (1 / 2) * harrisWeight (harrisBeta ρ C α R) V x y := by
  have hβ := harrisBeta_pos hρ1 hC hα hR
  have hind : ∀ μ : Measure E,
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂μ = μ.real A := by
    intro μ
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  have hval : ∀ z, 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) z ∧
      A.indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 := by
    intro z
    by_cases hz : z ∈ A <;> simp [hz]
  have hlip : ∀ a b, |A.indicator (fun _ ↦ (1 : ℝ)) a - A.indicator (fun _ ↦ (1 : ℝ)) b| ≤
      (1 / 2) * harrisWeight (harrisBeta ρ C α R) V a b := by
    intro a b
    have ha := hval a
    have hb := hval b
    have h1 := mul_nonneg hβ.le (hV0 a)
    have h2 := mul_nonneg hβ.le (hV0 b)
    unfold harrisWeight
    rw [abs_le]
    constructor <;> linarith
  have := abs_integral_pow_sub_integral_pow_le P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin
    (measurable_const.indicator hA : Measurable (A.indicator fun _ ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hlip n x y
  simpa only [hind] using this

private theorem integrable_harrisWeight {μ : Measure E} [IsFiniteMeasure μ] {V : E → ℝ}
    (hVi : Integrable V μ) (β L : ℝ) (x : E) :
    Integrable (fun y ↦ L * harrisWeight β V x y) μ := by
  unfold harrisWeight
  exact ((integrable_const _).add (hVi.const_mul β)).const_mul L

private theorem integral_pow_le_add (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (n : ℕ) (x : E) :
    ∫ y, V y ∂((P ^ n) x) ≤ V x + C / (1 - ρ) := by
  have hi := (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift n x).2
  have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have := mul_le_mul_of_nonneg_right hp (hV0 x)
  linarith

/-- The constant controlling the Cauchy estimate for the laws started at a point. -/
private noncomputable def harrisCauchy (ρ C α R : ℝ) {E : Type*} (V : E → ℝ) (x : E) : ℝ :=
  (1 / 2) * (2 + harrisBeta ρ C α R * V x + harrisBeta ρ C α R * (V x + C / (1 - ρ)))

private theorem abs_pow_apply_real_sub_pow_add_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {A : Set E}
    (hA : MeasurableSet A) (n k : ℕ) (x₀ : E) :
    |((P ^ n) x₀).real A - ((P ^ (n + k)) x₀).real A| ≤
      harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have hVint := (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift k x₀).1
  rw [Kernel.pow_add, Kernel.comp_apply,
    Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  let L := harrisRate ρ C α R ^ n * (1 / 2)
  have hL : 0 ≤ L := mul_nonneg (pow_nonneg hr n) (by norm_num)
  calc |((P ^ n) x₀).real A - ∫ y, ((P ^ n) y).real A ∂((P ^ k) x₀)|
      ≤ ∫ y, L * harrisWeight (harrisBeta ρ C α R) V x₀ y ∂((P ^ k) x₀) := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_integral_le_integral_of_ae_le
              (Kernel.IsMarkovKernel.integrable _ (P ^ n) hA).aestronglyMeasurable
              (integrable_harrisWeight hVint _ _ _) (ae_of_all _ fun y ↦ by
                simpa only [Real.norm_eq_abs] using
                  abs_pow_apply_real_sub_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift
                    hmin hA n x₀ y)
    _ = L * (2 + harrisBeta ρ C α R * V x₀ +
          harrisBeta ρ C α R * ∫ y, V y ∂((P ^ k) x₀)) := integral_harrisWeight hVint _ _ _
    _ ≤ L * (2 + harrisBeta ρ C α R * V x₀ +
          harrisBeta ρ C α R * (V x₀ + C / (1 - ρ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        have hβ := harrisBeta_pos hρ1 hC hα hR
        have := mul_le_mul_of_nonneg_left (integral_pow_le_add P hV hV0 hρ0 hρ1 hC hdrift k x₀)
          hβ.le
        linarith
    _ = harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
        simp only [L, harrisCauchy]
        ring

private theorem tendsto_harris_pow_zero {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ harrisRate ρ C α R ^ n * K) atTop (𝓝 0) := by
  have h0 := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have h1 := harrisRate_lt_one hρ1 hC hα hR
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K

private theorem exists_invariant_probability_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) (x₀ : E) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π ∧
      ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x₀).real A - π.real A| ≤
        harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
  have hc (n k : ℕ) (A : Set E) (hA : MeasurableSet A) :
      |((P ^ n : Kernel E E) ∘ₘ Measure.dirac x₀).real A -
        ((P ^ (n + k) : Kernel E E) ∘ₘ Measure.dirac x₀).real A| ≤
        harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
    simpa only [Measure.dirac_bind (Kernel.measurable _)] using
      abs_pow_apply_real_sub_pow_add_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
        hdrift hmin hA n k x₀
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    P.exists_invariant_probability_of_forall_abs_pow_comp_measureReal_sub_le
      (μ₀ := Measure.dirac x₀) (tendsto_harris_pow_zero hρ0 hρ1 hC hα hR _) hc

/-- If a Markov kernel satisfies the drift inequality with a nonnegative measurable
function `V` and constants `0 ≤ ρ < 1` and `0 ≤ C`: the `ENNReal.ofReal` integral of `V`
under each row is at most `ENNReal.ofReal (ρ * V x + C)`. Then `V` is integrable for every
invariant probability of the kernel and its integral is at most `C / (1 - ρ)`. -/
theorem Kernel.integrable_and_integral_le_of_drift_of_invariant (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    {π : Measure E} [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Integrable V π ∧ ∫ y, V y ∂π ≤ C / (1 - ρ) := by
  set B := C / (1 - ρ)
  have hB : 0 ≤ B := div_nonneg hC (by linarith)
  refine integrable_and_integral_le_of_forall_integral_min_le hV.aestronglyMeasurable
    (ae_of_all _ hV0) fun N ↦ ?_
  let W : E → ℝ := fun y ↦ min (V y) (N : ℝ)
  have hW : Measurable W := hV.min measurable_const
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦ le_min (hV0 y) (Nat.cast_nonneg N)
  have hWi (μ : Measure E) [IsFiniteMeasure μ] : Integrable W μ :=
    Integrable.of_mem_Icc 0 N hW.aemeasurable
      (ae_of_all _ fun y ↦ ⟨hW0 y, min_le_right _ _⟩)
  let F : ℕ → E → ℝ := fun n x ↦ min (ρ ^ n * V x + B) (N : ℝ)
  have hF : ∀ n, Measurable (F n) := fun n ↦
    ((hV.const_mul _).add measurable_const).min measurable_const
  have hF0 : ∀ n x, 0 ≤ F n x := fun n x ↦
    le_min (add_nonneg (mul_nonneg (pow_nonneg hρ0 n) (hV0 x)) hB) (Nat.cast_nonneg N)
  have hFi : ∀ n, Integrable (F n) π := fun n ↦
    Integrable.of_mem_Icc 0 N (hF n).aemeasurable
      (ae_of_all _ fun x ↦ ⟨hF0 n x, min_le_right _ _⟩)
  -- Dominated convergence applies because every truncated upper bound is at most N.
  have hlim : Tendsto (fun n ↦ ∫ x, F n x ∂π) atTop (𝓝 (∫ _x, min B (N : ℝ) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ))
      (fun n ↦ (hF n).aestronglyMeasurable) (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 n x)]
      exact min_le_right _ _
    · have := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (V x)).add_const B).min
        (tendsto_const_nhds (x := (N : ℝ)))
      simpa [F] using this
  have hle : ∫ y, W y ∂π ≤ ∫ _x, min B (N : ℝ) ∂π := by
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hbind : π.bind ((P ^ n : Kernel E E)) = π := hπ.pow_comp n
    have hstat : ∫ y, W y ∂π = ∫ x, ∫ y, W y ∂((P ^ n) x) ∂π := by
      rw [← Measure.integral_bind (P ^ n).aemeasurable (hWi _), hbind]
    rw [hstat]
    refine integral_mono (μ := π) ?_ (hFi n) fun x ↦ ?_
    · exact Measure.integrable_integral_bind (P ^ n).aemeasurable (hWi _)
    · have hd := integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift n x
      apply le_min
      · exact (integral_mono (hWi _) hd.1 fun y ↦ min_le_left _ _).trans hd.2
      · calc ∫ y, W y ∂((P ^ n) x) ≤ ∫ _y, (N : ℝ) ∂((P ^ n) x) :=
              integral_mono (hWi _) (integrable_const _) fun y ↦ min_le_right _ _
          _ = N := by simp
  refine hle.trans ?_
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul]
  exact min_le_left _ _

private theorem eq_of_invariant_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) (x₀ : E) {π π' : Measure E}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hπ'inv : P.Invariant π')
    (hπ : ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x₀).real A - π.real A| ≤
      harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀) : π' = π := by
  suffices h : π' = π' univ • π by simpa using h
  refine hπ'inv.eq_smul_of_tendsto_pow_apply (bound := fun _ ↦ 1)
    (fun n ↦ ae_of_all _ fun x ↦ by simp) (by simp) (fun A hA ↦ ?_)
  filter_upwards with x
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  apply tendsto_iff_dist_tendsto_zero.2
  let K := (1 / 2) * harrisWeight (harrisBeta ρ C α R) V x x₀ + harrisCauchy ρ C α R V x₀
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_harris_pow_zero hρ0 hρ1 hC hα hR K)
  rw [Real.dist_eq, ← measureReal_def, ← measureReal_def]
  calc |((P ^ n) x).real A - π.real A|
      ≤ |((P ^ n) x).real A - ((P ^ n) x₀).real A| +
          |((P ^ n) x₀).real A - π.real A| := abs_sub_le _ _ _
    _ ≤ harrisRate ρ C α R ^ n * (1 / 2) * harrisWeight (harrisBeta ρ C α R) V x x₀ +
          harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ :=
        add_le_add (abs_pow_apply_real_sub_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
            hdrift hmin hA n x x₀) (hπ n A hA)
    _ = _ := by ring

private theorem harris_exists (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨π, hπprob, hπinv, hπ⟩ := exists_invariant_probability_harris P (ν := ν) hV hV0 hρ0 hρ1 hC
      hα hR hdrift hmin x₀
  have huniq : ∀ π' : Measure E, IsProbabilityMeasure π' ∧ P.Invariant π' → π' = π :=
    fun π' hπ' ↦ by
      have := hπprob
      have := hπ'.1
      exact eq_of_invariant_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin x₀ hπ'.2 hπ
  exact ⟨π, ⟨hπprob, hπinv⟩, huniq⟩

private theorem harris_average_le {B β L r v I : ℝ} (hβ : 0 < β) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hv : 0 ≤ v) (hI : I ≤ B) (n : ℕ) :
    r ^ n * L * (2 + β * v + β * I) ≤
      (L * (2 + β + β * B)) * r ^ n * (1 + v) := by
  have hM : 0 ≤ r ^ n * L := mul_nonneg (pow_nonneg hr n) hL
  have h1 : β * I ≤ β * B := mul_le_mul_of_nonneg_left hI hβ.le
  have h3 : 0 ≤ β * B := mul_nonneg hβ.le hB
  have : 2 + β * v + β * I ≤ (2 + β + β * B) * (1 + v) := by
    nlinarith [mul_nonneg h3 hv, mul_nonneg hβ.le hv]
  calc r ^ n * L * (2 + β * v + β * I)
      ≤ r ^ n * L * ((2 + β + β * B) * (1 + v)) :=
        mul_le_mul_of_nonneg_left this hM
    _ = _ := by ring

private theorem abs_integral_pow_sub_invariant_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {π : Measure E}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : E → ℝ} (hf : Measurable f)
    (hfb : ∀ x, |f x| ≤ 1 + V x) (n : ℕ) (x : E) :
    |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤
      (max 1 (1 / harrisBeta ρ C α R) *
        (2 + harrisBeta ρ C α R + harrisBeta ρ C α R * (C / (1 - ρ)))) *
        harrisRate ρ C α R ^ n * (1 + V x) := by
  set β := harrisBeta ρ C α R
  set L := max 1 (1 / β)
  have hβ : 0 < β := harrisBeta_pos hρ1 hC hα hR
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 ≤ L := by linarith
  have hLβ : 1 ≤ L * β := by
    have h1 : 1 / β ≤ L := le_max_right _ _
    calc (1 : ℝ) = (1 / β) * β := by field_simp
      _ ≤ L * β := mul_le_mul_of_nonneg_right h1 hβ.le
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have hB : 0 ≤ C / (1 - ρ) := div_nonneg hC (by linarith)
  have hπV := integrable_and_integral_le_of_drift_of_invariant P hV hV0 hρ0 hρ1 hC hdrift hπ
  have hlip : ∀ a b, |f a - f b| ≤ L * harrisWeight β V a b := by
    intro a b
    have h1 := abs_sub (f a) (f b)
    have h2 := hfb a
    have h3 := hfb b
    have h4 := mul_le_mul_of_nonneg_right hLβ (hV0 a)
    have h5 := mul_le_mul_of_nonneg_right hLβ (hV0 b)
    unfold harrisWeight
    nlinarith
  -- Stationarity expresses the integral over the invariant measure as an average.
  have hbind : π.bind ((P ^ n : Kernel E E)) = π := hπ.pow_comp n
  have hstat : ∫ y, f y ∂π = ∫ z, ∫ y, f y ∂((P ^ n) z) ∂π := by
    have hfπ : Integrable f π :=
      ((integrable_const (1 : ℝ)).add hπV.1).mono' hf.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hfb y)
    have := Measure.integral_bind (μ := π) (P ^ n).aemeasurable (f := f) (by rw [hbind]; exact hfπ)
    rwa [hbind] at this
  let M := harrisRate ρ C α R ^ n * L
  have houter : AEStronglyMeasurable (fun z ↦ ∫ y, f y ∂((P ^ n) z)) π :=
    (hf.stronglyMeasurable.integral_kernel (κ := P ^ n)).aestronglyMeasurable
  -- Average the iterated contraction against the invariant probability.
  rw [hstat]
  calc |∫ y, f y ∂((P ^ n) x) - ∫ z, ∫ y, f y ∂((P ^ n) z) ∂π|
      ≤ ∫ z, M * harrisWeight β V x z ∂π := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_integral_le_integral_of_ae_le houter
              (integrable_harrisWeight hπV.1 _ _ _) (ae_of_all _ fun z ↦ by
                simpa only [Real.norm_eq_abs] using
                  abs_integral_pow_sub_integral_pow_le P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
                    hdrift hmin hf hL hlip n x z)
    _ = M * (2 + β * V x + β * ∫ z, V z ∂π) := integral_harrisWeight hπV.1 _ _ _
    _ ≤ (L * (2 + β + β * (C / (1 - ρ)))) * harrisRate ρ C α R ^ n * (1 + V x) :=
        harris_average_le (B := C / (1 - ρ)) hβ hL hr hB (hV0 x) hπV.2 n

/-- **Harris's ergodic theorem**, existence and uniqueness. Let `P` be a Markov kernel
and `V` measurable. Suppose `∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)`
for every `x`, with `0 ≤ ρ < 1` and `0 ≤ C`. If `α ν ≤ P x` whenever `V x ≤ R`, where
`0 < α`, `ν` is a probability measure and `2 * C / (1 - ρ) < R`, then `P` has exactly one
invariant probability. -/
theorem Kernel.existsUnique_invariant_probability_of_drift (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  have hof (t : ℝ) : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  refine harris_exists P (ν := ν) (V := fun x ↦ max (V x) 0) (hV.max measurable_const)
    (fun x ↦ le_max_right _ _) hρ0 hρ1 hC hα hR (fun x ↦ ?_)
    (fun x hx ↦ hmin x ((le_max_left _ _).trans hx))
  simp only [hof]
  exact (hdrift x).trans (ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ0) le_rfl))

universe u in
/-- **Harris's ergodic theorem**, convergence rate. Suppose a Markov kernel `P` and a
nonnegative measurable function `V` satisfy
`∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)` for every `x`,
with `0 ≤ ρ < 1` and `0 ≤ C`. Assume `α ν ≤ P x` for every `x` with `V x ≤ R`, where
`0 < α`, `ν` is a probability measure and `2 * C / (1 - ρ) < R`. Then there are
`c` and `0 ≤ r < 1` depending only on `ρ`, `C`, `α` and `R` such that
`|∫ f ∂(Pⁿ x) - ∫ f ∂π| ≤ c rⁿ (1 + V x)` for every invariant probability `π`, every
measurable `f` with `|f| ≤ 1 + V`, and all `n` and `x`. -/
theorem exists_abs_integral_pow_sub_integral_le_of_drift {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) :
    ∃ c r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ (E : Type u) [MeasurableSpace E] (P : Kernel E E) [IsMarkovKernel P]
        (ν : Measure E) [IsProbabilityMeasure ν] (V : E → ℝ),
        Measurable V → (∀ x, 0 ≤ V x) →
        (∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) →
        (∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) →
        ∀ (π : Measure E) [IsProbabilityMeasure π], P.Invariant π →
        ∀ (f : E → ℝ), Measurable f → (∀ x, |f x| ≤ 1 + V x) →
        ∀ (n : ℕ) (x : E),
          |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ c * r ^ n * (1 + V x) := by
  refine ⟨max 1 (1 / harrisBeta ρ C α R) *
      (2 + harrisBeta ρ C α R + harrisBeta ρ C α R * (C / (1 - ρ))),
    harrisRate ρ C α R, harrisRate_nonneg hρ0, harrisRate_lt_one hρ1 hC hα hR, ?_⟩
  intro E _ P _ ν _ V hV hV0 hdrift hmin π _ hπ f hf hfb n x
  exact abs_integral_pow_sub_invariant_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin
      hπ hf hfb n x

end ProbabilityTheory
