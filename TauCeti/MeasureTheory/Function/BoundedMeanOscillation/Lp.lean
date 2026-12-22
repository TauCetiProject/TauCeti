/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
-- `TauCeti.Analysis.Normed.Module.Ball` supplies `TauCeti.preimage_smul_ball_smul_norm` for the
-- dilation invariance.
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
-- `TauCeti.MeasureTheory.Integral.Average.Oscillation` supplies
-- `TauCeti.setLAverage_enorm_sub_const_rpow_eq_top` for `TauCeti.bmoSeminormLp_add_const`.
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Mean oscillation of order `p`

Let `μ` be a measure on a pseudometric space `X` and `0 < p < ∞`. The **`BMO^p` seminorm** of
`f : X → F` is the supremum over all open balls of the `p`-th order mean oscillation of `f` about
its average,

`‖f‖_{BMO^p} = sup_B (⨍_B ‖f - f_B‖ ^ p) ^ (1 / p)`, where `f_B = ⨍_B f`,

taken in `ℝ≥0∞` (`TauCeti.bmoSeminormLp`). For `p = 1` it is the BMO seminorm
`TauCeti.bmoSeminorm` (`TauCeti.bmoSeminormLp_one`). On `ℝⁿ = ι → ℝ` with the sup distance the
open balls are the open axis-parallel cubes, so this is the mean oscillation of order `p` on cubes.
These are the quantities that the John–Nirenberg inequality for adapted sequences compares across
orders, applied to the dyadic filtration rooted at a cube.

By Jensen's inequality on each ball the seminorm increases with the order: for `0 < q ≤ p`,
`‖f‖_{BMO^q} ≤ ‖f‖_{BMO^p}` (`TauCeti.bmoSeminormLp_le_bmoSeminormLp_of_exponent_le`), with no
measurability or integrability assumption on `f`; in particular `‖f‖_{BMO} ≤ ‖f‖_{BMO^p}` for
`p ≥ 1`. In the other direction, for a Banach space `F`, an additive Haar measure on `ℝⁿ`
(`n ≥ 1`) and a locally integrable `f` with `‖f‖_{BMO} ≤ M < ∞`, the John–Nirenberg inequality
bounds the average of `‖f - f_B‖ ^ p` over every cube `B` by a multiple of `M ^ p`, for every
`0 < p` (`TauCeti.setLAverage_enorm_sub_setAverage_rpow_le_of_bmoSeminorm_le`).

Like the BMO seminorm, `‖f‖_{BMO^p}` depends only on the a.e. class of `f`, vanishes on constants
and is homogeneous (for `0 < p`), is unchanged by adding a constant to an a.e. strongly
measurable `f` (for `1 ≤ p`), is invariant under translation for a right-invariant measure, and
is invariant under dilation for an additive Haar measure on a finite-dimensional real normed
space. A set that agrees a.e. with a ball, such as a half-open cube of `ℝⁿ`, satisfies the same
oscillation bound.

## Main declarations

* `TauCeti.bmoSeminormLp`: the `BMO^p` seminorm, with `TauCeti.bmoSeminormLp_le_iff` and
  `TauCeti.bmoSeminormLp_le_iff_rpow` characterizing its upper bounds.
* `TauCeti.bmoSeminormLp_one`: the order `1` is the BMO seminorm.
* `TauCeti.bmoSeminormLp_le_bmoSeminormLp_of_exponent_le`: monotonicity in the order.
* `TauCeti.bmoSeminormLp_comp_add_right`, `TauCeti.bmoSeminormLp_comp_smul`: translation and
  dilation invariance.
* `TauCeti.setLAverage_enorm_sub_setAverage_rpow_comp_smul_add_ball`: the mean oscillation on a
  single ball under an affine change of variables.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces I: Martingales and
  Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 196–199.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {f g : X → F} {a : ℝ≥0∞} {p q : ℝ}

/-- The **`BMO^p` seminorm** of `f` with respect to `μ`: the supremum, over all open balls `B`, of
the `p`-th order mean oscillation `(⨍_B ‖f - f_B‖ₑ ^ p) ^ (1 / p)` of `f` on `B` about its average
`f_B = ⨍_B f`.

It takes values in `ℝ≥0∞`, so it is defined for every `f`. It is meaningful for `0 < p`, where
balls of radius `r ≤ 0` are empty and contribute `0`, and for `p = 1` it is
`TauCeti.bmoSeminorm`. For `p ≤ 0` the value is junk: an empty ball contributes `0 ^ p⁻¹`, which
is `⊤` for `p < 0` and `1` for `p = 0`. -/
noncomputable def bmoSeminormLp (f : X → F) (p : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ), (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The defining formula of `TauCeti.bmoSeminormLp`. -/
theorem bmoSeminormLp_def (f : X → F) (p : ℝ) (μ : Measure X) :
    bmoSeminormLp f p μ =
      ⨆ (c : X) (r : ℝ), (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ := by
  simp only [bmoSeminormLp]

/-- The `p`-th order mean oscillation of `f` on any open ball is at most its `BMO^p` seminorm. -/
theorem setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp (f : X → F) (p : ℝ)
    (μ : Measure X) (c : X) (r : ℝ) :
    (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ bmoSeminormLp f p μ :=
  le_iSup₂_of_le c r le_rfl

/-- The `BMO^p` seminorm is at most `a` exactly when the `p`-th order mean oscillation of `f` on
every open ball is. -/
theorem bmoSeminormLp_le_iff :
    bmoSeminormLp f p μ ≤ a ↔
      ∀ c r, (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ a :=
  iSup₂_le_iff

/-- A bound on the `p`-th order mean oscillation of `f` on every open ball bounds its `BMO^p`
seminorm. -/
theorem bmoSeminormLp_le
    (h : ∀ c r, (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ a) :
    bmoSeminormLp f p μ ≤ a :=
  bmoSeminormLp_le_iff.2 h

/-- For `0 < p`, the `BMO^p` seminorm is at most `a` exactly when the average of `‖f - f_B‖ₑ ^ p`
over every open ball `B` is at most `a ^ p`. -/
theorem bmoSeminormLp_le_iff_rpow (hp : 0 < p) :
    bmoSeminormLp f p μ ≤ a ↔
      ∀ c r, ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ ≤ a ^ p := by
  simp only [bmoSeminormLp_le_iff, ENNReal.rpow_inv_le_iff hp]

/-- For `0 < p`, the average of `‖f - f_B‖ₑ ^ p` over any open ball `B` is at most the `p`-th power
of the `BMO^p` seminorm. -/
theorem setLAverage_enorm_sub_setAverage_rpow_le_bmoSeminormLp_rpow (hp : 0 < p) (f : X → F)
    (μ : Measure X) (c : X) (r : ℝ) :
    ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ ≤ bmoSeminormLp f p μ ^ p :=
  (bmoSeminormLp_le_iff_rpow hp).1 le_rfl c r

/-- A set `s` that agrees a.e. with an open ball, such as a half-open cube of `ℝⁿ`, has `p`-th
order mean oscillation at most the `BMO^p` seminorm. -/
theorem setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp_of_ae_eq_ball
    {s : Set X} {c : X} {r : ℝ} (hs : s =ᵐ[μ] ball c r) :
    (⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ bmoSeminormLp f p μ := by
  rw [setAverage_congr hs, setLAverage_congr hs]
  exact setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp f p μ c r

/-- The `BMO^1` seminorm is the BMO seminorm. -/
@[simp]
theorem bmoSeminormLp_one : bmoSeminormLp f 1 μ = bmoSeminorm f μ := by
  refine le_antisymm (bmoSeminormLp_le fun c r => ?_) (bmoSeminorm_le fun c r => ?_)
  · simpa using setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r
  · simpa using setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp f 1 μ c r

/-- The `BMO^p` seminorm depends only on the a.e. class of `f`. -/
theorem bmoSeminormLp_congr_ae (h : f =ᵐ[μ] g) : bmoSeminormLp f p μ = bmoSeminormLp g p μ := by
  have hball (c : X) (r : ℝ) :
      ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ =
        ⨍⁻ y in ball c r, ‖g y - ⨍ z in ball c r, g z ∂μ‖ₑ ^ p ∂μ := by
    rw [average_congr (ae_restrict_of_ae h)]
    exact laverage_congr (ae_restrict_of_ae (h.mono fun y hy => by simp only [hy]))
  simp only [bmoSeminormLp_def, hball]

/-- For `0 < p`, the `BMO^p` seminorm of a constant with values in a Banach space vanishes. -/
@[simp]
theorem bmoSeminormLp_const [CompleteSpace F] (hp : 0 < p) (b : F) :
    bmoSeminormLp (fun _ : X => b) p μ = 0 := by
  refine le_antisymm (bmoSeminormLp_le fun c r => ?_) bot_le
  rw [ENNReal.rpow_inv_le_iff hp, ENNReal.zero_rpow_of_pos hp, nonpos_iff_eq_zero]
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, laverage_zero_measure]
  rcases eq_or_ne (μ (ball c r)) ∞ with htop | htop
  · rw [setLAverage_eq, htop, ENNReal.div_top]
  simp [setAverage_const h0 htop, ENNReal.zero_rpow_of_pos hp]

/-- For `0 < p`, the `BMO^p` seminorm of the zero function vanishes. -/
@[simp]
theorem bmoSeminormLp_zero (hp : 0 < p) : bmoSeminormLp (0 : X → F) p μ = 0 := by
  simp [bmoSeminormLp_def, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]

/-- For `0 < p`, the `BMO^p` seminorm is homogeneous: `‖k • f‖_{BMO^p} = ‖k‖ₑ ‖f‖_{BMO^p}`. -/
@[simp]
theorem bmoSeminormLp_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (hp : 0 < p) (k : 𝕜) :
    bmoSeminormLp (k • f) p μ = ‖k‖ₑ * bmoSeminormLp f p μ := by
  have hball (c : X) (r : ℝ) :
      (⨍⁻ y in ball c r, ‖(k • f) y - ⨍ z in ball c r, (k • f) z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ =
        ‖k‖ₑ * (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹ := by
    have havg : ⨍ z in ball c r, (k • f) z ∂μ = k • ⨍ z in ball c r, f z ∂μ := integral_smul k f
    simp_rw [havg, Pi.smul_apply, ← smul_sub, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  simp only [bmoSeminormLp_def, hball, ENNReal.mul_iSup]

/-- The `BMO^p` seminorm of `-f` is that of `f`. -/
@[simp]
theorem bmoSeminormLp_neg : bmoSeminormLp (-f) p μ = bmoSeminormLp f p μ := by
  have hball (c : X) (r : ℝ) :
      ⨍⁻ y in ball c r, ‖(-f) y - ⨍ z in ball c r, (-f) z ∂μ‖ₑ ^ p ∂μ =
        ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ := by
    have havg : ⨍ z in ball c r, (-f) z ∂μ = -⨍ z in ball c r, f z ∂μ := integral_neg f
    simp_rw [havg, Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]
  simp only [bmoSeminormLp_def, hball]

/-- For `1 ≤ p`, the `BMO^p` seminorm of an a.e. strongly measurable function with values in a
Banach space is unchanged by adding a constant. The bound `1 ≤ p` makes a ball on which `f` is not
integrable contribute `⊤` both before and after the shift; for `p < 1` the `p`-th moments can stay
finite there, and the shift may change them. -/
@[simp]
theorem bmoSeminormLp_add_const [CompleteSpace F] (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ)
    (b : F) : bmoSeminormLp (fun y => f y + b) p μ = bmoSeminormLp f p μ := by
  have hball (c : X) (r : ℝ) :
      ⨍⁻ y in ball c r, ‖f y + b - ⨍ z in ball c r, (f z + b) ∂μ‖ₑ ^ p ∂μ =
        ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ := by
    rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
    · simp [Measure.restrict_eq_zero.2 h0]
    rcases eq_or_ne (μ (ball c r)) ∞ with hinf | hinf
    · simp [setLAverage_eq, hinf]
    have : IsFiniteMeasure (μ.restrict (ball c r)) := isFiniteMeasure_restrict.2 hinf
    by_cases hfs : IntegrableOn f (ball c r) μ
    · have havg : ⨍ z in ball c r, (f z + b) ∂μ = ⨍ z in ball c r, f z ∂μ + b := by
        have h := average_add hfs (integrable_const b)
        simp only [Pi.add_apply] at h
        rw [h, setAverage_const h0 hinf]
      simp_rw [havg, add_sub_add_right_eq_sub]
    · rw [setLAverage_enorm_sub_const_rpow_eq_top hp hf.restrict hinf hfs,
        setLAverage_enorm_sub_const_rpow_eq_top (f := fun y => f y + b) hp
          (hf.add aestronglyMeasurable_const).restrict hinf
          (fun h => hfs (integrable_add_const_iff.1 h))]
  simp only [bmoSeminormLp_def, hball]

/-- **The `BMO^p` seminorm increases with the order.** For `0 < q ≤ p`,
`‖f‖_{BMO^q} ≤ ‖f‖_{BMO^p}`: on each ball, Jensen's inequality for the convex power
`t ↦ t ^ (p / q)` compares the two mean oscillations. No measurability or integrability of `f` is
needed. -/
theorem bmoSeminormLp_le_bmoSeminormLp_of_exponent_le (hq : 0 < q) (hqp : q ≤ p) :
    bmoSeminormLp f q μ ≤ bmoSeminormLp f p μ := by
  have hp : 0 < p := hq.trans_le hqp
  refine bmoSeminormLp_le fun c r => ?_
  refine le_trans ?_ (setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp f p μ c r)
  set u : X → ℝ≥0∞ := fun y => ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ
  -- Jensen for `t ↦ t ^ (p / q)`: `(⨍ u ^ q) ^ (p / q) ≤ ⨍ (u ^ q) ^ (p / q) = ⨍ u ^ p`.
  have hJ : (⨍⁻ y in ball c r, u y ^ q ∂μ) ^ (p / q) ≤ ⨍⁻ y in ball c r, u y ^ p ∂μ := by
    have h := rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball c r))
      (u := fun y => u y ^ q) ((one_le_div hq).2 hqp)
    simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ p hq.ne'] using h
  calc (⨍⁻ y in ball c r, u y ^ q ∂μ) ^ q⁻¹
      = ((⨍⁻ y in ball c r, u y ^ q ∂μ) ^ (p / q)) ^ p⁻¹ := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (⨍⁻ y in ball c r, u y ^ p ∂μ) ^ p⁻¹ := ENNReal.rpow_le_rpow hJ (inv_nonneg.2 hp.le)

/-- For `1 ≤ p`, the BMO seminorm is at most the `BMO^p` seminorm. -/
theorem bmoSeminorm_le_bmoSeminormLp (hp : 1 ≤ p) : bmoSeminorm f μ ≤ bmoSeminormLp f p μ :=
  by simpa using bmoSeminormLp_le_bmoSeminormLp_of_exponent_le (f := f) (μ := μ) one_pos hp

end PseudoMetricSpace

section Invariance

/-! ### Translation and dilation invariance -/

variable {X Y F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {ν : Measure Y}
  {a : ℝ≥0∞} {p : ℝ}

/-- The `BMO^p` seminorm is unchanged under composition with a measurable equivalence `e` that
pushes `μ` forward to a positive finite multiple of `ν` and induces a bijection between the open
balls of `X` and of `Y` by preimage. -/
private theorem bmoSeminormLp_comp_of_map_eq_smul {e : X ≃ᵐ Y} (he : μ.map e = a • ν)
    (ha : a ≠ 0) (ha' : a ≠ ∞) (hball : ∀ c r, ∃ c' r', ball c r = e ⁻¹' ball c' r')
    (hball' : ∀ c' r', ∃ c r, ball c r = e ⁻¹' ball c' r') (f : Y → F) :
    bmoSeminormLp (f ∘ e) p μ = bmoSeminormLp f p ν := by
  -- The `p`-th order mean oscillation on `e ⁻¹' s` for `μ` is that on `s` for `ν`.
  have hosc (s : Set Y) :=
    setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul he ha ha' f s p
  refine le_antisymm (bmoSeminormLp_le fun c r => ?_) (bmoSeminormLp_le fun c' r' => ?_)
  · obtain ⟨c', r', h⟩ := hball c r
    simp only [Function.comp_apply, h, hosc]
    exact setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp f p ν c' r'
  · obtain ⟨c, r, h⟩ := hball' c' r'
    have := setLAverage_enorm_sub_setAverage_rpow_rpow_inv_le_bmoSeminormLp (f ∘ e) p μ c r
    simpa only [Function.comp_apply, h, hosc] using this

/-- The `BMO^p` seminorm is invariant under translation for a right-invariant measure. -/
@[simp]
theorem bmoSeminormLp_comp_add_right {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant] (f : G → F) (b : G) :
    bmoSeminormLp (fun x => f (x + b)) p μ = bmoSeminormLp f p μ :=
  bmoSeminormLp_comp_of_map_eq_smul (e := MeasurableEquiv.addRight b) (a := 1)
    (by simpa using map_add_right_eq_self μ b) one_ne_zero ENNReal.one_ne_top
    (fun c r => ⟨c + b, r, by simp [preimage_add_right_ball]⟩)
    (fun c' r' => ⟨c' - b, r', by simp [preimage_add_right_ball]⟩) f

/-- The `BMO^p` seminorm is invariant under dilation `x ↦ t • x`, `t ≠ 0`, for an additive Haar
measure on a finite-dimensional real normed space. -/
@[simp]
theorem bmoSeminormLp_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (f : E → F) {t : ℝ} (ht : t ≠ 0) :
    bmoSeminormLp (fun x => f (t • x)) p μ = bmoSeminormLp f p μ := by
  refine bmoSeminormLp_comp_of_map_eq_smul (e := MeasurableEquiv.smul₀ t ht)
    (Measure.map_addHaar_smul μ ht) (by simp [ht]) ENNReal.ofReal_ne_top
    (fun c r => ⟨t • c, ‖t‖ * r, by
      rw [MeasurableEquiv.coe_smul₀]
      exact (preimage_smul_ball_smul_norm c (norm_pos_iff.2 ht) r).symm⟩)
    (fun c' r' => ⟨t⁻¹ • c', ‖t⁻¹‖ * r', ?_⟩) f
  rw [MeasurableEquiv.coe_smul₀, Set.preimage_smul₀ ht, smul_ball (inv_ne_zero ht)]

/-- **Mean oscillations of order `p` under an affine change of variables.** For an additive Haar
measure on a finite-dimensional real normed space and `t ≠ 0`, the `p`-th order mean oscillation of
`x ↦ f (t • x + b)` on the ball `B(c, ρ)` is that of `f` on its image `B(t • c + b, ‖t‖ ρ)`. -/
theorem setLAverage_enorm_sub_setAverage_rpow_comp_smul_add_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] (f : E → F) (p : ℝ) {t : ℝ}
    (ht : t ≠ 0) (b c : E) (ρ : ℝ) :
    ⨍⁻ y in ball c ρ, ‖f (t • y + b) - ⨍ z in ball c ρ, f (t • z + b) ∂μ‖ₑ ^ p ∂μ =
      ⨍⁻ y in ball (t • c + b) (‖t‖ * ρ),
        ‖f y - ⨍ z in ball (t • c + b) (‖t‖ * ρ), f z ∂μ‖ₑ ^ p ∂μ := by
  -- Translate by `b`, which preserves `μ`, then dilate by `t`, which rescales it by a constant.
  have htr := setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul
    (e := MeasurableEquiv.addRight b) (a := 1) (by simpa using map_add_right_eq_self μ b)
    one_ne_zero ENNReal.one_ne_top f (ball (t • c + b) (‖t‖ * ρ)) p
  have hdil := setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul
    (e := MeasurableEquiv.smul₀ t ht) (Measure.map_addHaar_smul μ ht) (by simp [ht])
    ENNReal.ofReal_ne_top (fun y => f (y + b)) (ball (t • c) (‖t‖ * ρ)) p
  simp only [MeasurableEquiv.coe_addRight, preimage_add_right_ball, add_sub_cancel_right] at htr
  simp only [MeasurableEquiv.coe_smul₀, preimage_smul_ball_smul_norm c (norm_pos_iff.2 ht) ρ]
    at hdil
  rw [hdil, htr]

end Invariance

end TauCeti
