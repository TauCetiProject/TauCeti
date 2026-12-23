/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation

/-!
# Truncated moments

Multiplying a squared norm by `min (c * ‖f x‖) 1` gives an integrable weight when `f` has a
finite second moment and `c ≥ 0`. Its integral tends to zero as `c` tends to zero from above.

For a real integrable function `g`, the excess `∫ (|g| - K)⁺` of `|g|` over a level `K` tends to
zero as `K → ∞`. Since `|g| ≤ (|g| - K)⁺ + K`, it controls the integral of `|g ∘ φ|` over a set
`B` by `∫ (|g| - K)⁺ + K P(B)` when `φ` carries `P` to the law of `g`: the integrals of a fixed
law over sets of vanishing mass are uniformly small.

The *truncated second moment* of a measure `μ` on `ℝ` is `L₀ x = ∫_{[-x, x]} y² dμ`. It is
nondecreasing when `μ` is finite on compacts, and it increases to the second moment `∫⁻ y² dμ`,
which may be infinite.

## Main definitions

* `TauCeti.truncSecondMoment μ x`: the truncated second moment `∫_{[-x, x]} y² dμ`.

## Main results

* `TauCeti.monotone_truncSecondMoment`, `TauCeti.tendsto_ofReal_truncSecondMoment`: the
  truncated second moment is nondecreasing and increases to the second moment `∫⁻ y² dμ`.
* `TauCeti.tendsto_truncSecondMoment_of_lintegral_ne_top`,
  `TauCeti.tendsto_truncSecondMoment_atTop`: the truncated second moment tends to the second
  moment when that is finite, and to `∞` otherwise.
* `TauCeti.truncSecondMoment_map_sub`: the truncated second moment of a translate.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.Integrable

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α}
  {f : α → E}

private theorem norm_sq_mul_min_mul_one_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ‖r ^ 2 * min (c * r) 1‖ ≤ r ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)

/-- For a nonnegative scale, the truncated squared norm is integrable when the squared norm is
integrable. -/
theorem norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * min (c * ‖f x‖) 1) μ := by
  have hm : AEMeasurable (fun x ↦ ‖f x‖) μ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h.aemeasurable.sqrt
  exact h.mono' (h.aestronglyMeasurable.mul
    ((aemeasurable_const.mul hm).min aemeasurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc)

/-- The integral of the truncated squared norm tends to zero as the nonnegative scale tends
to zero. Integrability of the squared norm suffices. -/
theorem tendsto_integral_norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    Tendsto (fun c : ℝ ↦ ∫ x, ‖f x‖ ^ 2 * min (c * ‖f x‖) 1 ∂μ)
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have hc : ∀ᶠ c : ℝ in 𝓝[Set.Ici 0] 0, 0 ≤ c := self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ ‖f x‖ ^ 2)
    (hc.mono fun _ hc' ↦ (h.norm_sq_mul_min_mul_one hc').aestronglyMeasurable)
    (hc.mono fun _ hc' ↦ Eventually.of_forall fun x ↦
      norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc') h
    (Eventually.of_forall fun x ↦ by
      have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun c : ℝ ↦ c) (𝓝[Set.Ici 0] 0) (𝓝 0))
      simpa using ((ht.mul_const ‖f x‖).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (‖f x‖ ^ 2))
  simpa using hlim

end MeasureTheory.Integrable

namespace MeasureTheory

/-- **Excess over a level.** The excess `∫ (|g| - K)⁺` of an integrable real function `g` over
the level `K` tends to zero as `K → ∞`. -/
theorem Integrable.tendsto_integral_max_abs_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun K : ℝ ↦ ∫ x, max (|g x| - K) 0 ∂μ) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (memLp_one_iff_integrable.2 hg).tendsto_integral_max_norm_sub_rpow one_ne_zero
      ENNReal.one_ne_top

/-- **Integral over a set, bounded by the excess over a level.** If `φ` carries a finite measure
`P` to `ν` and `g` is `ν`-integrable, then the integral of `|g ∘ φ|` over a set `B` is at most
the excess `∫ (|g| - K)⁺ dν` of `|g|` over the level `K` plus `K` times the mass of `B`. -/
theorem MeasurePreserving.setIntegral_abs_comp_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure α} {φ : Ω → α}
    (hφ : MeasurePreserving φ P ν) {g : α → ℝ} (hg : Integrable g ν) (B : Set Ω) (K : ℝ) :
    ∫ x in B, |g (φ x)| ∂P ≤ ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
  have : IsFiniteMeasure ν := hφ.map_eq ▸ inferInstance
  have hgφ : Integrable (fun x ↦ g (φ x)) P := hφ.integrable_comp_of_integrable hg
  have hex : Integrable (fun y ↦ max (|g y| - K) 0) ν :=
    (hg.abs.sub (integrable_const K)).sup (integrable_zero _ _ _)
  have hexφ : Integrable (fun x ↦ max (|g (φ x)| - K) 0) P :=
    hφ.integrable_comp_of_integrable hex
  calc ∫ x in B, |g (φ x)| ∂P
      ≤ ∫ x in B, (max (|g (φ x)| - K) 0 + K) ∂P :=
        setIntegral_mono hgφ.abs.integrableOn (hexφ.add (integrable_const K)).integrableOn
          fun x ↦ by linarith [le_max_left (|g (φ x)| - K) 0]
    _ = ∫ x in B, max (|g (φ x)| - K) 0 ∂P + K * P.real B := by
        rw [integral_add hexφ.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ x, max (|g (φ x)| - K) 0 ∂P + K * P.real B :=
        add_le_add_left (setIntegral_le_integral hexφ (.of_forall fun x ↦ le_max_right _ _)) _
    _ = ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
        rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
          (by rw [hφ.map_eq]; exact hex.aestronglyMeasurable)]

end MeasureTheory

namespace TauCeti

open Set MeasureTheory

open scoped ENNReal

/-- The **truncated second moment** `x ↦ ∫_{[-x, x]} y² dμ` of a measure `μ` on `ℝ`; it is `0`
for `x < 0`. -/
noncomputable def truncSecondMoment (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-x) x, y ^ 2 ∂μ

variable {μ : Measure ℝ}

/-- Unfolding `TauCeti.truncSecondMoment`. -/
theorem truncSecondMoment_def (μ : Measure ℝ) (x : ℝ) :
    truncSecondMoment μ x = ∫ y in Icc (-x) x, y ^ 2 ∂μ :=
  (rfl)

/-- The truncated second moment vanishes at negative levels, where the window is empty. -/
@[simp]
theorem truncSecondMoment_of_neg (μ : Measure ℝ) {x : ℝ} (hx : x < 0) :
    truncSecondMoment μ x = 0 := by
  rw [truncSecondMoment_def, Icc_eq_empty_of_lt (by linarith), Measure.restrict_empty,
    integral_zero_measure]

/-- The truncated second moment is nonnegative. -/
theorem truncSecondMoment_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ truncSecondMoment μ x :=
  integral_nonneg fun y ↦ sq_nonneg y

/-- A positive truncated second moment at `b` is the integral of an integrable function: `y²` is
integrable on `[-b, b]`. -/
theorem integrableOn_sq_Icc_of_truncSecondMoment_pos {b : ℝ} (hb : 0 < truncSecondMoment μ b) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ :=
  Integrable.of_integral_ne_zero (by rw [← truncSecondMoment_def]; exact hb.ne')

/-- The truncated second moment is nondecreasing up to any `b` at which `y²` is integrable on
`[-b, b]`. -/
theorem truncSecondMoment_le_of_integrableOn {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    truncSecondMoment μ a ≤ truncSecondMoment μ b :=
  setIntegral_mono_set hb (Eventually.of_forall fun y ↦ sq_nonneg y)
    (Eventually.of_forall fun _ hy ↦ Icc_subset_Icc (neg_le_neg hab) hab hy)

/-- The truncated second moment is nondecreasing. -/
theorem monotone_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Monotone (truncSecondMoment μ) := fun _ _ hab ↦
  truncSecondMoment_le_of_integrableOn hab
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)

/-- The truncated second moment as a lower Lebesgue integral. -/
theorem ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    ENNReal.ofReal (truncSecondMoment μ x) = ∫⁻ y in Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ sq_nonneg y)

/-- The truncated second moment increases to the second moment `∫⁻ y² dμ`, which may be
infinite. -/
theorem tendsto_ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun x ↦ ENNReal.ofReal (truncSecondMoment μ x)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ)) := by
  have hmono : Monotone fun x : ℝ ↦ Icc (-x) x := fun _ _ hab ↦ Icc_subset_Icc (neg_le_neg hab) hab
  have hU : ⋃ x : ℝ, Icc (-x) x = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨|y|, abs_le.1 le_rfl⟩
  have := tendsto_measure_iUnion_atTop (μ := μ.withDensity fun y ↦ ENNReal.ofReal (y ^ 2)) hmono
  rw [hU, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  refine this.congr fun x ↦ ?_
  rw [Function.comp_apply, withDensity_apply _ measurableSet_Icc, ofReal_truncSecondMoment]

/-- With finite second moment, the truncated second moment converges to the second moment. -/
theorem tendsto_truncSecondMoment_of_lintegral_ne_top
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ∞) :
    Tendsto (truncSecondMoment μ) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ).toReal) := by
  have h0 : 0 ≤ᵐ[μ] fun y : ℝ ↦ y ^ 2 := Eventually.of_forall fun y ↦ sq_nonneg y
  have hi : Integrable (fun y : ℝ ↦ y ^ 2) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal h0).2 h2.lt_top⟩
  have hU : ⋃ x : ℝ, Icc (-x) x = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨|y|, abs_le.1 le_rfl⟩
  have := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc)
    (fun _ _ hab ↦ Icc_subset_Icc (neg_le_neg hab) hab)
    (hi.integrableOn (s := ⋃ x : ℝ, Icc (-x) x))
  rwa [hU, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop)] at this

/-- With infinite second moment, the truncated second moment tends to `∞`. -/
theorem tendsto_truncSecondMoment_atTop [IsFiniteMeasureOnCompacts μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) : Tendsto (truncSecondMoment μ) atTop atTop :=
  ENNReal.tendsto_ofReal_nhds_top.1 (h2 ▸ tendsto_ofReal_truncSecondMoment)

/-- The truncated second moment of a translate: the image of `μ` under `y ↦ y - c` has truncated
second moment `∫_{[c - x, c + x]} (y - c)² dμ`. -/
theorem truncSecondMoment_map_sub (μ : Measure ℝ) (c x : ℝ) :
    truncSecondMoment (μ.map (· - c)) x = ∫ y in Icc (c - x) (c + x), (y - c) ^ 2 ∂μ := by
  have he : MeasurableEmbedding (· - c : ℝ → ℝ) := (MeasurableEquiv.subRight c).measurableEmbedding
  rw [truncSecondMoment_def, he.setIntegral_map, preimage_sub_const_Icc, neg_add_eq_sub,
    add_comm x c]

end TauCeti
