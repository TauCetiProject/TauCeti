/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium
import TauCeti.Analysis.Matrix.ConfluentVandermonde.Hadamard
import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.Probability.Independence.InfinitePi

/-!
# The equilibrium measure of a circle and of a closed disc

The normalized arc-length measure `circleMeasure c r` on the circle of center `c` and radius
`|r|` is the image of `(2π)⁻¹` times Lebesgue measure on `(0, 2π]` under `circleMap c r`. It is
an equilibrium measure both of the circle `sphere c |r|` and of the closed disc `closedBall c |r|`.
For `r ≠ 0` its logarithmic potential is `-log (max ‖z - c‖ |r|)` at every `z ∈ ℂ` and its
logarithmic energy is `-log |r|`.

## Main definitions

* `MeasureTheory.circleMeasure c r`: the normalized arc-length measure on the circle of center
  `c` and radius `|r|`; it is a probability measure for every `r`
  (`MeasureTheory.isProbabilityMeasure_circleMeasure`).

## Main statements

* `MeasureTheory.circleMeasure_compl_sphere` and `MeasureTheory.circleMeasure_singleton`: the
  measure is carried by the circle and, for `r ≠ 0`, has no atoms.
* `measurableEmbedding_domRestrict_circleMap`: for `r ≠ 0`, `circleMap c r` restricted to
  `(0, 2π]` is a measurable embedding.
* `MeasureTheory.aestronglyMeasurable_circleMeasure_iff` and
  `MeasureTheory.integrable_circleMeasure_iff`: measurability and integrability against
  `circleMeasure c r` are those of the composition with `circleMap c r` on `(0, 2π]`.
* `MeasureTheory.integral_circleMeasure`: integrals against `circleMeasure c r` are circle
  averages.
* `MeasureTheory.ProbabilityMeasure.logPotential_circleMeasure`: the potential
  `-log (max ‖z - c‖ |r|)`.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_circleMeasure`: the energy `-log |r|`.
* `MeasureTheory.ProbabilityMeasure.neg_log_le_logarithmicEnergy`: every probability measure
  carried by a closed disc of radius `R` has logarithmic energy at least `-log R`.
* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_circleMeasure`: `circleMeasure c r` is
  an equilibrium measure of the circle and of the closed disc, for every `r`.

## Implementation notes

The potential is Jensen's formula `TauCeti.circleAverage_log_norm_sub_const_eq_log_max`. The
lower bound on the energy avoids Frostman's theorem: for `n` points of a closed disc of radius `R`,
Hadamard's inequality for the Vandermonde determinant
(`Matrix.prod_prod_norm_sub_le_pow_mul_sqrt_pow`) bounds `∑_{i < j} log ‖z j - z i‖` by
`N log R + n log √n`, with `N = n (n - 1) / 2` pairs. Integrating this bound against the infinite
product of copies of `ν`, whose two-dimensional marginals are `ν ⊗ ν`, gives
`∫∫ log ‖z - w‖ dν dν ≤ log R + log n / (n - 1)` for every `n ≥ 2`.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*,
  Springer, 2019, Proposition 4.6.4, p. 180 (the circle) and Theorem 4.6.7, p. 183 (the disc).
-/

public section

noncomputable section

open Filter Finset Metric Real Topology
open scoped ENNReal

namespace MeasureTheory

/-- The normalized arc-length measure on the circle of center `c` and radius `|r|`: the image
of `(2π)⁻¹` times Lebesgue measure on `(0, 2π]` under `circleMap c r`. -/
def circleMeasure (c : ℂ) (r : ℝ) : Measure ℂ :=
  ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r)

/-- Defining formula for `MeasureTheory.circleMeasure`. -/
theorem circleMeasure_def (c : ℂ) (r : ℝ) :
    circleMeasure c r =
      ENNReal.ofReal (2 * π)⁻¹ • (volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r) := by
  rw [circleMeasure]

/-- `circleMeasure c r` is a probability measure for every `r`. -/
instance isProbabilityMeasure_circleMeasure (c : ℂ) (r : ℝ) :
    IsProbabilityMeasure (circleMeasure c r) := by
  constructor
  rw [circleMeasure_def, smul_apply,
    Measure.map_apply (continuous_circleMap c r).measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- `circleMeasure c r` is carried by the circle `sphere c |r|`. -/
theorem circleMeasure_compl_sphere (c : ℂ) (r : ℝ) : circleMeasure c r (sphere c |r|)ᶜ = 0 := by
  have hpre : circleMap c r ⁻¹' sphere c |r| = Set.univ :=
    Set.eq_univ_of_forall (circleMap_mem_sphere' c r)
  rw [circleMeasure_def, smul_apply,
    Measure.map_apply (continuous_circleMap c r).measurable isClosed_sphere.measurableSet.compl,
    Set.preimage_compl, hpre, Set.compl_univ, measure_empty, smul_zero]

/-- For `r ≠ 0`, the restriction of `circleMap c r` to `(0, 2π]` is a measurable embedding. -/
theorem _root_.measurableEmbedding_domRestrict_circleMap (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding ((Set.Ioc 0 (2 * π)).domRestrict (circleMap c r)) := by
  refine (continuous_circleMap c r).continuousOn.measurableEmbedding measurableSet_Ioc ?_
  simpa [Set.uIoc_of_le two_pi_pos.le] using
    injOn_circleMap_of_abs_sub_le (c := c) (a := 0) (b := 2 * π) hr
      (by simp [abs_of_pos two_pi_pos])

/-- For `r ≠ 0`, `circleMeasure c r` has no atoms. -/
theorem circleMeasure_singleton (c : ℂ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    circleMeasure c r {z} = 0 := by
  have hinj : (Set.Ioc 0 (2 * π)).InjOn (circleMap c r) :=
    Set.injOn_iff_injective.mpr (measurableEmbedding_domRestrict_circleMap c hr).injective
  have hsub : (circleMap c r ⁻¹' {z} ∩ Set.Ioc 0 (2 * π)).Subsingleton := fun x hx y hy ↦
    hinj hx.2 hy.2 ((Set.mem_singleton_iff.mp hx.1).trans (Set.mem_singleton_iff.mp hy.1).symm)
  rw [circleMeasure_def, smul_apply,
    Measure.map_apply (continuous_circleMap c r).measurable (measurableSet_singleton z),
    Measure.restrict_apply (measurableSet_singleton z |>.preimage
      (continuous_circleMap c r).measurable), hsub.measure_zero, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] {c : ℂ} {r : ℝ} {f : ℂ → E}

/-- A function is a.e. strongly measurable for `circleMeasure c r` if and only if its composition
with `circleMap c r` is a.e. strongly measurable for Lebesgue measure on `(0, 2π]`. -/
theorem aestronglyMeasurable_circleMeasure_iff :
    AEStronglyMeasurable f (circleMeasure c r) ↔
      AEStronglyMeasurable (fun θ ↦ f (circleMap c r θ)) (volume.restrict (Set.Ioc 0 (2 * π))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 : circleMap c 0 = fun _ ↦ c := circleMap_zero_radius c
    simp only [circleMeasure_def, h0, Measure.map_const]
    exact iff_of_true ((aestronglyMeasurable_dirac.smul_measure _).smul_measure _)
      aestronglyMeasurable_const
  have hs : MeasurableSet (Set.Ioc 0 (2 * π)) := measurableSet_Ioc
  have he := measurableEmbedding_domRestrict_circleMap c hr
  rw [Set.domRestrict_eq] at he
  -- Pass to the subtype `(0, 2π]`, on which `circleMap c r` is a measurable embedding.
  have hiff : AEStronglyMeasurable f ((volume.restrict (Set.Ioc 0 (2 * π))).map (circleMap c r)) ↔
      AEStronglyMeasurable (fun θ ↦ f (circleMap c r θ)) (volume.restrict (Set.Ioc 0 (2 * π))) := by
    rw [← map_comap_subtypeVal hs, Measure.map_map (continuous_circleMap c r).measurable
      measurable_subtypeVal, he.aestronglyMeasurable_map_iff,
      (MeasurableEmbedding.subtypeVal hs).aestronglyMeasurable_map_iff]
    -- Both sides are about `f ∘ circleMap c r ∘ Subtype.val`, up to the bracketing of `∘`.
    rfl
  rw [circleMeasure_def, ← hiff]
  exact ⟨fun h ↦ h.mono_ac (Measure.absolutelyContinuous_smul (by positivity)),
    fun h ↦ h.smul_measure _⟩

/-- A function is integrable for `circleMeasure c r` if and only if it is circle integrable. -/
theorem integrable_circleMeasure_iff :
    Integrable f (circleMeasure c r) ↔ CircleIntegrable f c r := by
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  by_cases hf : AEStronglyMeasurable f (circleMeasure c r)
  · rw [circleMeasure_def,
      integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
    exact integrable_map_measure (hf.mono_ac (Measure.absolutelyContinuous_smul (by positivity)))
      (continuous_circleMap c r).aemeasurable
  · exact iff_of_false (fun h ↦ hf h.1) fun h ↦ hf (aestronglyMeasurable_circleMeasure_iff.mpr h.1)

/-- Integrals against `circleMeasure c r` are circle averages. -/
theorem integral_circleMeasure [NormedSpace ℝ E] :
    ∫ z, f z ∂circleMeasure c r = circleAverage f c r := by
  by_cases hf : AEStronglyMeasurable f (circleMeasure c r)
  · rw [circleMeasure_def] at hf ⊢
    rw [integral_smul_measure, integral_map (continuous_circleMap c r).aemeasurable
      (hf.mono_ac (Measure.absolutelyContinuous_smul (by positivity))), circleAverage_def,
      intervalIntegral.integral_of_le two_pi_pos.le, ENNReal.toReal_ofReal (by positivity)]
  · rw [integral_undef fun h ↦ hf h.1, circleAverage.integral_undef fun h ↦ hf
      (integrable_circleMeasure_iff.mpr h).1]

namespace ProbabilityMeasure

/-- **The potential of the circle measure.** For `r ≠ 0`, the logarithmic potential of
`circleMeasure c r` at `z` is `-log (max ‖z - c‖ |r|)`: it equals `-log |r|` on the closed disc
`closedBall c |r|` and the potential `-log ‖z - c‖` of the point mass at `c` outside it. -/
theorem logPotential_circleMeasure (c : ℂ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    logPotential ⟨circleMeasure c r, inferInstance⟩ z =
      ((-Real.log (max ‖z - c‖ |r|) : ℝ) : EReal) := by
  have hint : Integrable (fun y ↦ Real.log ‖y - z‖) (circleMeasure c r) :=
    integrable_circleMeasure_iff.mpr (by fun_prop)
  have hdist (y : ℂ) : dist z y = ‖y - z‖ := by rw [dist_comm, Complex.dist_eq]
  have hne : ∀ᵐ y ∂circleMeasure c r, dist z y ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (circleMeasure_singleton c hr z)] with y hy
    exact dist_ne_zero.mpr (Ne.symm hy)
  rw [logPotential_eq_integral ⟨circleMeasure c r, inferInstance⟩ z
    (by simpa only [coe_mk, hdist] using hint) hne]
  simp only [coe_mk, hdist, integral_neg]
  rw [integral_circleMeasure,
    TauCeti.circleAverage_log_norm_sub_const_eq_log_max, max_comm, norm_sub_rev]

/-- **The energy of the circle measure.** For `r ≠ 0`, the logarithmic energy of
`circleMeasure c r` is `-log |r|`. -/
theorem logarithmicEnergy_circleMeasure (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    logarithmicEnergy ⟨circleMeasure c r, inferInstance⟩ =
      ((-Real.log |r| : ℝ) : EReal) := by
  set σ : ProbabilityMeasure ℂ := ⟨circleMeasure c r, inferInstance⟩
  have hσ : ∀ᵐ x ∂(σ : Measure ℂ), x ∈ sphere c |r| := ae_iff.mpr (circleMeasure_compl_sphere c r)
  set a : ℝ := min (-diam (sphere c |r|)) (-Real.log |r|)
  have ha : ∀ᵐ p ∂(σ.prod σ).toMeasure, (a : EReal) ≤ -ENNReal.log (edist p.1 p.2) :=
    (ae_prod_neg_diam_le_neg_log_edist isBounded_sphere hσ).mono fun p hp ↦
      (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans hp
  have hU : ∀ᵐ x ∂(σ : Measure ℂ),
      (σ.logPotential x - a).toENNReal = ENNReal.ofReal (-Real.log |r| - a) := by
    filter_upwards [hσ] with x hx
    rw [logPotential_circleMeasure c hr x, mem_sphere_iff_norm.mp hx, max_self, ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
  rw [logarithmicEnergy_eq_lintegral_logPotential_sub_add σ ha, lintegral_congr_ae hU,
    lintegral_const, measure_univ, mul_one, EReal.coe_ennreal_ofReal,
    max_eq_left (sub_nonneg.mpr (min_le_right _ _)), ← EReal.coe_add, sub_add_cancel]

/-- Integrating Hadamard's bound for the Vandermonde determinant: if `ν` is an atomless probability
measure carried by `closedBall c R` with `log ‖z - w‖` integrable for `ν ⊗ ν`, then for every `n`,
`N * ∫∫ log ‖z - w‖ ≤ N * log R + n * log √n`, where `N = ∑ i : Fin n, #(Ioi i)` is the number of
pairs. -/
private theorem card_mul_integral_log_dist_le {ν : Measure ℂ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c : ℂ} {R : ℝ} (hν : ∀ᵐ x ∂ν, x ∈ closedBall c R)
    (hint : Integrable (fun p : ℂ × ℂ ↦ Real.log (dist p.1 p.2)) (ν.prod ν)) (n : ℕ) :
    (∑ i : Fin n, #(Ioi i) : ℝ) * ∫ p, Real.log (dist p.1 p.2) ∂ν.prod ν ≤
      (∑ i : Fin n, #(Ioi i) : ℝ) * Real.log R + n * Real.log √n := by
  set P := Measure.infinitePi fun _ : ℕ ↦ ν
  have hm : Measurable fun p : ℂ × ℂ ↦ Real.log (dist p.1 p.2) := by fun_prop
  -- Two distinct coordinates of the infinite product are distributed as `ν ⊗ ν`.
  have hpair (i j : Fin n) (hij : j ∈ Ioi i) :
      MeasurePreserving (fun x : ℕ → ℂ ↦ (x j, x i)) P (ν.prod ν) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod (Fin.val_injective.ne (mem_Ioi.mp hij).ne')⟩
  have hterm (i j : Fin n) (hij : j ∈ Ioi i) :
      Integrable (fun x : ℕ → ℂ ↦ Real.log ‖x j - x i‖) P ∧
        ∫ x, Real.log ‖x j - x i‖ ∂P = ∫ p, Real.log (dist p.1 p.2) ∂ν.prod ν := by
    simp_rw [← Complex.dist_eq]
    exact ⟨((hpair i j hij).integrable_comp hm.aestronglyMeasurable).mpr hint,
      by rw [← (hpair i j hij).map_eq, integral_map (by fun_prop) hm.aestronglyMeasurable]⟩
  have hbound : ∀ᵐ x ∂P, ∑ i : Fin n, ∑ j ∈ Ioi i, Real.log ‖x j - x i‖ ≤
      (∑ i : Fin n, #(Ioi i) : ℝ) * Real.log R + n * Real.log √n := by
    have hball : ∀ᵐ x ∂P, ∀ k, x k ∈ closedBall c R := ae_all_iff.mpr fun k ↦
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) k).quasiMeasurePreserving.ae hν
    filter_upwards [TauCeti.Probability.ae_injective_infinitePi (fun _ : ℕ ↦ ν), hball]
      with x hx hxb
    have hne (i : Fin n) (j : Fin n) (hij : j ∈ Ioi i) : ‖x j - x i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.ne (Fin.val_injective.ne (mem_Ioi.mp hij).ne')))
    have hpos : 0 < ∏ i : Fin n, ∏ j ∈ Ioi i, ‖x j - x i‖ :=
      prod_pos fun i _ ↦ prod_pos fun j hj ↦ (norm_nonneg _).lt_of_ne' (hne i j hj)
    have hle := Matrix.prod_prod_norm_sub_le_pow_mul_sqrt_pow (fun i : Fin n ↦ x i)
      fun i ↦ mem_closedBall_iff_norm.mp (hxb i)
    have h0 := (hpos.trans_le hle).ne'
    calc ∑ i : Fin n, ∑ j ∈ Ioi i, Real.log ‖x j - x i‖
        = Real.log (∏ i : Fin n, ∏ j ∈ Ioi i, ‖x j - x i‖) := by
          rw [Real.log_prod fun i _ ↦ prod_ne_zero_iff.mpr (hne i)]
          exact sum_congr rfl fun i _ ↦ (Real.log_prod (hne i)).symm
      _ ≤ Real.log (R ^ (∑ i : Fin n, #(Ioi i)) * √n ^ n) := Real.log_le_log hpos hle
      _ = _ := by
          rw [Real.log_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), Real.log_pow,
            Real.log_pow]
          push_cast
          ring
  have hint' : Integrable (fun x : ℕ → ℂ ↦ ∑ i : Fin n, ∑ j ∈ Ioi i, Real.log ‖x j - x i‖) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ (hterm i j hj).1
  have hF : ∫ x, ∑ i : Fin n, ∑ j ∈ Ioi i, Real.log ‖x j - x i‖ ∂P =
      (∑ i : Fin n, #(Ioi i) : ℝ) * ∫ p, Real.log (dist p.1 p.2) ∂ν.prod ν := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ (hterm i j hj).1]
    simp_rw [integral_finsetSum _ fun j hj ↦ (hterm _ j hj).1]
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl fun j hj ↦ (hterm i j hj).2, sum_const, nsmul_eq_mul]
  rw [← hF]
  exact (integral_mono_ae hint' (integrable_const _) hbound).trans_eq (by simp)

/-- **The energy on a closed disc.** Every probability measure carried by the closed disc
`closedBall c R` has logarithmic energy at least `-log R`. -/
theorem neg_log_le_logarithmicEnergy {ν : ProbabilityMeasure ℂ} {c : ℂ} {R : ℝ}
    (hν : (ν : Measure ℂ) (closedBall c R)ᶜ = 0) :
    ((-Real.log R : ℝ) : EReal) ≤ ν.logarithmicEnergy := by
  by_cases htop : ν.logarithmicEnergy = ⊤
  · simp [htop]
  have hνK : ∀ᵐ x ∂(ν : Measure ℂ), x ∈ closedBall c R := ae_iff.mpr hν
  have := ν.nullSingletonClass_of_logarithmicEnergy_ne_top htop
  have hint := ν.integrable_log_dist_of_logarithmicEnergy_ne_top isBounded_closedBall hνK htop
  have hne : ∀ᵐ p ∂(ν.prod ν).toMeasure, dist p.1 p.2 ≠ 0 := by
    rw [toMeasure_prod]
    filter_upwards [Measure.ae_fst_ne_snd_prod (ν : Measure ℂ) (ν : Measure ℂ)] with p hp
    exact dist_ne_zero.mpr hp
  rw [ν.logarithmicEnergy_eq_integral hint hne, integral_neg, EReal.coe_le_coe_iff,
    neg_le_neg_iff]
  rw [toMeasure_prod] at hint ⊢
  have hlim : Tendsto (fun n : ℕ ↦ Real.log R + Real.log n / (n - 1)) atTop
      (𝓝 (Real.log R)) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add this
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have h := card_mul_integral_log_dist_le hνK hint n
  -- The number of pairs is `n (n - 1) / 2`.
  have hN : 2 * (∑ i : Fin n, #(Ioi i) : ℝ) = n * (n - 1) := by
    have hcard : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
      simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
      rw [sum_range_reflect (fun i ↦ i) n, sum_range_id]
    rw [← Nat.cast_sum, hcard, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_pred (by omega)]
    ring
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.log_sqrt (Nat.cast_nonneg n)] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ hn1]
  generalize ∫ p, Real.log (dist p.1 p.2) ∂(ν : Measure ℂ).prod (ν : Measure ℂ) = J at h ⊢
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < n)
  linear_combination 2 * h - (J - Real.log R) * hN

/-- **The equilibrium measure of a circle and of a closed disc.** The normalized arc-length
measure `circleMeasure c r` is an equilibrium measure both of the circle `sphere c |r|` and of the
closed disc `closedBall c |r|`. For `r ≠ 0` its energy is `-log |r|`
(`MeasureTheory.ProbabilityMeasure.logarithmicEnergy_circleMeasure`); for `r = 0` both sets are
`{c}`, carrying only the point mass at `c`, of energy `⊤`. -/
theorem isEquilibriumMeasure_circleMeasure (c : ℂ) (r : ℝ) :
    IsEquilibriumMeasure (sphere c |r|) ⟨circleMeasure c r, inferInstance⟩ ∧
      IsEquilibriumMeasure (closedBall c |r|) ⟨circleMeasure c r, inferInstance⟩ := by
  have hsub : (closedBall c |r|)ᶜ ⊆ (sphere c |r|)ᶜ :=
    Set.compl_subset_compl.mpr sphere_subset_closedBall
  have hσ : (circleMeasure c r) (closedBall c |r|)ᶜ = 0 :=
    measure_mono_null hsub (circleMeasure_compl_sphere c r)
  have hle (ν : ProbabilityMeasure ℂ) (hν : (ν : Measure ℂ) (closedBall c |r|)ᶜ = 0) :
      logarithmicEnergy ⟨circleMeasure c r, inferInstance⟩ ≤ ν.logarithmicEnergy := by
    rcases eq_or_ne r 0 with rfl | hr
    · -- Every probability measure carried by `closedBall c 0 = {c}` has an atom at `c`.
      have htop (μ : ProbabilityMeasure ℂ) (hμ : (μ : Measure ℂ) (closedBall c |0|)ᶜ = 0) :
          μ.logarithmicEnergy = ⊤ := by
        rw [abs_zero, closedBall_zero, prob_compl_eq_zero_iff (measurableSet_singleton c)] at hμ
        exact μ.logarithmicEnergy_eq_top_of_atom (hμ ▸ one_ne_zero)
      rw [htop ν hν, htop ⟨circleMeasure c 0, inferInstance⟩ hσ]
    · exact (logarithmicEnergy_circleMeasure c hr).trans_le (neg_log_le_logarithmicEnergy hν)
  exact ⟨isEquilibriumMeasure_iff.mpr ⟨circleMeasure_compl_sphere c r,
      fun ν hν ↦ hle ν (measure_mono_null hsub hν)⟩, isEquilibriumMeasure_iff.mpr ⟨hσ, hle⟩⟩

end ProbabilityMeasure

end MeasureTheory
