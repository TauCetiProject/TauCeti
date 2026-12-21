/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Kolmogorov's inequality for weak-type `(1, 1)` functions

If an a.e. measurable function `g : α → ℝ≥0∞` satisfies the weak-type `(1, 1)` tail bound
`t * μ {x | t < g x} ≤ c` for every `t : ℝ≥0∞`, then for every exponent `0 < δ < 1` and every
set `s`,

`∫⁻ x in s, g x ^ δ ∂μ ≤ (1 - δ)⁻¹ * c ^ δ * μ s ^ (1 - δ)`.

The proof splits the layer-cake integral (`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`)
at `a = (c / μ s).toReal`, bounding `μ.restrict s {g > t}` by `μ s` on `(0, a]` and by `c / t`
on `(a, ∞)`.

## Main results

* `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le`: Kolmogorov's inequality on the whole space.
* `TauCeti.setLIntegral_rpow_le_of_mul_meas_lt_le`: Kolmogorov's inequality on any set `s`.
* `TauCeti.setLIntegral_enorm_rpow_le_of_mul_meas_lt_le`: the `ENorm`-valued form for
  `g : α → F`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Exercise 1.1.12.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter I.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α F : Type*} [MeasurableSpace α]

/-- If `t * μ {x | t < g x} ≤ 0` for all `t : ℝ≥0∞`, then `g =ᵐ[μ] 0`. -/
private lemma ae_eq_zero_of_mul_meas_lt_le_zero {μ : Measure α} {g : α → ℝ≥0∞}
    (hweak : ∀ t : ℝ≥0∞, t * μ {x | t < g x} ≤ 0) : g =ᵐ[μ] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {a | ¬g a = (0 : α → ℝ≥0∞) a} = ⋃ n : ℕ, {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < g x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Pi.zero_apply]
    constructor
    · intro hx
      rcases eq_or_ne (g x) ∞ with htop | hfin
      · exact ⟨0, by simp [htop]⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (g x).toReal⁻¹
        refine ⟨n, ?_⟩
        have hgx : 0 < (g x).toReal := ENNReal.toReal_pos hx hfin
        have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast (n + 1),
          ← ENNReal.ofReal_inv_of_pos hn1, ENNReal.ofReal_lt_ofReal_iff hgx,
          inv_lt_comm₀ hn1 hgx]
        exact hn.trans (by push_cast; linarith)
    · rintro ⟨n, hn⟩ h0
      simp [h0] at hn
  rw [hsub]
  refine measure_iUnion_null fun n ↦ ?_
  have hpos : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hle := hweak ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left hpos

/-- Lower part of the layer-cake split on `(0, a]`:
`δ * ∫⁻ t in (0, a], μ {g > t} * t ^ (δ - 1) ≤ μ univ * a ^ δ`. -/
private lemma kolmogorov_lower_part {μ : Measure α} {g : α → ℝ≥0∞} {δ a : ℝ}
    (hδ0 : 0 < δ) (ha : 0 < a) :
    ENNReal.ofReal δ *
      ∫⁻ t in Ioc 0 a, μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1)) ≤
      μ univ * ENNReal.ofReal (a ^ δ) := by
  calc ENNReal.ofReal δ *
        ∫⁻ t in Ioc 0 a, μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1))
      ≤ ENNReal.ofReal δ * ∫⁻ t in Ioc 0 a, μ univ * ENNReal.ofReal (t ^ (δ - 1)) := by
          gcongr with t
          exact subset_univ _
    _ = μ univ * (ENNReal.ofReal δ * ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ (δ - 1))) := by
          rw [lintegral_const_mul _ (by fun_prop)]; ring
    _ = μ univ * ENNReal.ofReal (a ^ δ) := by
          congr 1
          have hint : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 1)) (Ioc 0 a) volume := by
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
            exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun t : ℝ ↦ t ^ (δ - 1) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact Real.rpow_nonneg ht.1.le _
          rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
            ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by linarith)),
            sub_add_cancel, Real.zero_rpow hδ0.ne', sub_zero,
            ← ENNReal.ofReal_mul hδ0.le, mul_div_cancel₀ _ hδ0.ne']

/-- Upper part of the layer-cake split on `(a, ∞)`:
`δ * ∫⁻ t in (a, ∞), μ {g > t} * t ^ (δ - 1) ≤ c * (δ / (1 - δ) * a ^ (δ - 1))`. -/
private lemma kolmogorov_upper_part {μ : Measure α} {g : α → ℝ≥0∞} {δ a : ℝ} {c : ℝ≥0∞}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hweak : ∀ t : ℝ≥0∞, t * μ {x | t < g x} ≤ c) :
    ENNReal.ofReal δ *
      ∫⁻ t in Ioi a, μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1)) ≤
      c * ENNReal.ofReal (δ / (1 - δ) * a ^ (δ - 1)) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have hpt : ∀ t ∈ Ioi a,
      μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1)) ≤
        c * ENNReal.ofReal (t ^ (δ - 2)) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have hmt : μ {x | ENNReal.ofReal t < g x} ≤ c / ENNReal.ofReal t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hweak (ENNReal.ofReal t)
    calc μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1))
        ≤ c / ENNReal.ofReal t * ENNReal.ofReal (t ^ (δ - 1)) := by gcongr
      _ = c * (ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (δ - 1))) := by
          rw [div_eq_mul_inv, mul_assoc, ENNReal.ofReal_inv_of_pos ht0]
      _ = c * ENNReal.ofReal (t ^ (δ - 2)) := by
          congr 1
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), ← Real.rpow_neg_one,
            ← Real.rpow_add ht0]
          congr 2; ring
  calc ENNReal.ofReal δ *
        ∫⁻ t in Ioi a, μ {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (δ - 1))
      ≤ ENNReal.ofReal δ * ∫⁻ t in Ioi a, c * ENNReal.ofReal (t ^ (δ - 2)) := by
          exact mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)) _
    _ = c * (ENNReal.ofReal δ * ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (δ - 2))) := by
          rw [lintegral_const_mul _ (by fun_prop)]; ring
    _ = c * ENNReal.ofReal (δ / (1 - δ) * a ^ (δ - 1)) := by
          congr 1
          rw [lintegral_ofReal_rpow_Ioi_of_lt (by linarith : δ - 2 < -1) ha,
            ← ENNReal.ofReal_mul hδ0.le]
          congr 1
          have hsub2 : δ - 2 + 1 = δ - 1 := by ring
          rw [hsub2]
          have hne : 1 - δ ≠ 0 := h1δ.ne'
          have hne' : δ - 1 ≠ 0 := by linarith
          field_simp
          ring

/-- Algebraic combination of the lower and upper layer-cake bounds at `a = C / M`. -/
private lemma kolmogorov_combine_real {M C δ : ℝ} (hM : 0 < M) (hC : 0 < C) (hδ1 : δ < 1) :
    M * (C / M) ^ δ + C * (δ / (1 - δ) * (C / M) ^ (δ - 1)) =
      (1 - δ)⁻¹ * C ^ δ * M ^ (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have ha1 : M * (C / M) ^ δ = C ^ δ * M ^ (1 - δ) := by
    rw [Real.div_rpow hC.le hM.le, ← mul_div_assoc, mul_comm M, mul_div_assoc,
      Real.rpow_sub hM, Real.rpow_one]
  have ha2 : C * (C / M) ^ (δ - 1) = C ^ δ * M ^ (1 - δ) := by
    have hC1 : C * C ^ (δ - 1) = C ^ δ := by
      calc C * C ^ (δ - 1) = C ^ (1 : ℝ) * C ^ (δ - 1) := by rw [Real.rpow_one]
        _ = C ^ (1 + (δ - 1)) := (Real.rpow_add hC _ _).symm
        _ = C ^ δ := by ring_nf
    rw [Real.div_rpow hC.le hM.le, ← mul_div_assoc, hC1, div_eq_mul_inv,
      ← Real.rpow_neg hM.le, neg_sub]
  have hsum : (1 : ℝ) + δ / (1 - δ) = (1 - δ)⁻¹ := by
    have hne : 1 - δ ≠ 0 := h1δ.ne'
    field_simp; ring
  calc M * (C / M) ^ δ + C * (δ / (1 - δ) * (C / M) ^ (δ - 1))
      = M * (C / M) ^ δ + δ / (1 - δ) * (C * (C / M) ^ (δ - 1)) := by ring
    _ = (1 + δ / (1 - δ)) * (C ^ δ * M ^ (1 - δ)) := by rw [ha1, ha2]; ring
    _ = (1 - δ)⁻¹ * C ^ δ * M ^ (1 - δ) := by rw [hsum]; ring

/-- **Kolmogorov's inequality.** If `0 < δ < 1` and `g : α → ℝ≥0∞` is a.e. measurable with
`t * μ {x | t < g x} ≤ c` for all `t : ℝ≥0∞`, then

`∫⁻ x, g x ^ δ ∂μ ≤ (1 - δ)⁻¹ * c ^ δ * μ univ ^ (1 - δ)`. -/
theorem lintegral_rpow_le_of_mul_meas_lt_le {μ : Measure α} {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {c : ℝ≥0∞}
    (hweak : ∀ t : ℝ≥0∞, t * μ {x | t < g x} ≤ c) :
    ∫⁻ x, g x ^ δ ∂μ ≤
      ENNReal.ofReal (1 - δ)⁻¹ * c ^ δ * μ univ ^ (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  rcases eq_or_ne c 0 with rfl | hc0
  · have hzero_pow : (fun x ↦ g x ^ δ) =ᵐ[μ] 0 :=
      (ae_eq_zero_of_mul_meas_lt_le_zero hweak).mono fun _ hx ↦ by
        simp [hx, ENNReal.zero_rpow_of_pos hδ0]
    rw [lintegral_congr_ae hzero_pow]
    simp
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμ0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
    simp [this]
  rcases eq_or_ne c ∞ with rfl | hc_top
  · have hμ_pow : μ univ ^ (1 - δ) ≠ 0 := by
      rcases eq_or_ne (μ univ) ∞ with htop | hfin
      · rw [htop, ENNReal.top_rpow_of_pos h1δ]; exact ENNReal.top_ne_zero
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμ0) hfin).ne'
    rw [ENNReal.top_rpow_of_pos hδ0,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 h1δ)).ne', ENNReal.top_mul hμ_pow]
    exact le_top
  rcases eq_or_ne (μ univ) ∞ with hμ_top | hμ_top
  · rw [hμ_top, ENNReal.top_rpow_of_pos h1δ, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 h1δ)).ne'
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hc_top).ne'
  -- Main case: `0 < c < ∞` and `0 < μ univ < ∞`. Split the layer-cake integral at `a = c / μ univ`.
  set M : ℝ := (μ univ).toReal
  set C : ℝ := c.toReal
  have hM : 0 < M := ENNReal.toReal_pos hμ0 hμ_top
  have hC : 0 < C := ENNReal.toReal_pos hc0 hc_top
  have ha : 0 < C / M := div_pos hC hM
  have hM_eq : μ univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hμ_top).symm
  have hC_eq : c = ENNReal.ofReal C := (ENNReal.ofReal_toReal hc_top).symm
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hg hδ0,
    ← Ioc_union_Ioi_eq_Ioi ha.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, mul_add]
  refine (add_le_add (kolmogorov_lower_part hδ0 ha)
    (kolmogorov_upper_part hδ0 hδ1 ha hweak)).trans_eq ?_
  rw [hM_eq, hC_eq, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_pos hC, ENNReal.ofReal_rpow_of_pos hM,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    kolmogorov_combine_real hM hC hδ1]

/-- **Kolmogorov's inequality on a set.** For any set `s`, `0 < δ < 1`, and `g : α → ℝ≥0∞`
a.e. measurable on `s` with `t * μ {x | t < g x} ≤ c` for all `t : ℝ≥0∞`,

`∫⁻ x in s, g x ^ δ ∂μ ≤ (1 - δ)⁻¹ * c ^ δ * μ s ^ (1 - δ)`. -/
theorem setLIntegral_rpow_le_of_mul_meas_lt_le {μ : Measure α} {s : Set α} {g : α → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict s)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {c : ℝ≥0∞}
    (hweak : ∀ t : ℝ≥0∞, t * μ {x | t < g x} ≤ c) :
    ∫⁻ x in s, g x ^ δ ∂μ ≤
      ENNReal.ofReal (1 - δ)⁻¹ * c ^ δ * μ s ^ (1 - δ) := by
  have h := lintegral_rpow_le_of_mul_meas_lt_le (μ := μ.restrict s) hg hδ0 hδ1 (c := c) fun t ↦
    (mul_le_mul_right (Measure.restrict_le_self _) t).trans (hweak t)
  simpa only [Measure.restrict_apply_univ] using h

/-- **Kolmogorov's inequality on a set for `ENorm`-valued functions.** -/
theorem setLIntegral_enorm_rpow_le_of_mul_meas_lt_le [ENorm F] {μ : Measure α} {s : Set α}
    {g : α → F} (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) (μ.restrict s)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {c : ℝ≥0∞} (hweak : ∀ t : ℝ≥0∞, t * μ {x | t < ‖g x‖ₑ} ≤ c) :
    ∫⁻ x in s, ‖g x‖ₑ ^ δ ∂μ ≤
      ENNReal.ofReal (1 - δ)⁻¹ * c ^ δ * μ s ^ (1 - δ) :=
  setLIntegral_rpow_le_of_mul_meas_lt_le hg hδ0 hδ1 hweak

end TauCeti
