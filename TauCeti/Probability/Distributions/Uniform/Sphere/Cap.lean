/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Spherical caps and ball growth of the uniform measure on the sphere

In every dimension `d`, the uniform probability on the unit sphere assigns to a cap of height
`h > 0` a mass of at most a constant times `h ^ ((d - 1) / 2)`. Consequently every closed ball
of radius `ρ`, with arbitrary centre in the ambient space, meets the sphere in mass at most
a constant times `ρ ^ (d - 1)`. Together with the decay of the Fourier transform, this gives the
hypotheses on the surface measure used in Fourier restriction estimates.

## Main results

* `TauCeti.Probability.uniformSphereMeasure_cap_le`: the mass of a spherical cap.
* `TauCeti.Probability.uniformSphereMeasure_closedBall_le`: ball growth of the uniform measure.
* `TauCeti.Probability.exists_toSphere_closedBall_le`: ball growth of the surface measure.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VIII, §3.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem uniformSphereMeasure_cap_le_of_le_one (hd : 2 ≤ Module.finrank ℝ E)
    {η : E} (hη : ‖η‖ = 1) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    uniformSphereMeasure E {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫} ≤
      ENNReal.ofReal
        ((polarConstant (Module.finrank ℝ E) *
          (2 : ℝ) ^ |((Module.finrank ℝ E : ℝ) - 3) / 2| /
          (((Module.finrank ℝ E : ℝ) - 1) / 2) + 1) *
          h ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  set d := Module.finrank ℝ E
  set p : ℝ := ((d : ℝ) - 3) / 2
  set c := polarConstant d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : -1 < p := by dsimp [p]; linarith
  have hc : 0 < c := polarConstant_pos hd
  have hmeas : Measurable (fun y : sphere (0 : E) 1 ↦ ⟪η, (y : E)⟫) := by fun_prop
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Ici (1 - h)))
    (map_inner_uniformSphereMeasure_eq_withDensity (E := E) hd hη)
  rw [Measure.map_apply hmeas measurableSet_Ici, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici] at hmap
  have hpre : {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫} =
      (fun y : sphere (0 : E) 1 ↦ ⟪η, (y : E)⟫) ⁻¹' Ici (1 - h) := by
    ext y; rfl
  rw [hpre, hmap]
  let K : ℝ := c * (2 : ℝ) ^ |p|
  have hK : 0 ≤ K := by positivity
  calc
    ∫⁻ t in Ici (1 - h) ∩ Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (c * (1 - t ^ 2) ^ p)
      ≤ ∫⁻ t in Ici (1 - h) ∩ Ioo (-1 : ℝ) 1,
          ENNReal.ofReal K * ENNReal.ofReal ((1 - t) ^ p) := by
        refine setLIntegral_mono' (measurableSet_Ici.inter measurableSet_Ioo) fun t ht ↦ ?_
        rw [← ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        dsimp [K]
        rw [mul_assoc]
        have ht' : 1 - h ≤ t := ht.1
        have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith, ht.2.2⟩
        have hcomp : (1 - t ^ 2) ^ p ≤ (2 : ℝ) ^ |p| * (1 - t) ^ p :=
          rpow_le_two_rpow_abs_mul (x := 1 - t) (y := 1 - t ^ 2)
            (by nlinarith [mul_nonneg ht0.1 (sub_nonneg.2 ht0.2.le), ht0.2])
            (by nlinarith [sq_nonneg (1 - t)])
        exact mul_le_mul_of_nonneg_left hcomp hc.le
    _ ≤ ∫⁻ t in Ico (1 - h) 1,
          ENNReal.ofReal K * ENNReal.ofReal ((1 - t) ^ p) :=
        lintegral_mono_set fun t ht ↦ ⟨ht.1, ht.2.2⟩
    _ = ENNReal.ofReal K * ∫⁻ t in Ioo (1 - h) 1,
          ENNReal.ofReal ((1 - t) ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    _ ≤ ENNReal.ofReal ((c * (2 : ℝ) ^ |p| / (((d : ℝ) - 1) / 2) + 1) *
          h ^ (((d : ℝ) - 1) / 2)) := by
        rw [lintegral_ofReal_sub_rpow_Ioo hp (show 1 - h ≤ 1 by linarith), sub_sub_cancel,
            ← ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        rw [show p + 1 = ((d : ℝ) - 1) / 2 by dsimp [p]; ring, add_mul, one_mul]
        dsimp [K]
        exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))

private theorem uniformSphereMeasure_cap_le_of_pos (hd : 2 ≤ Module.finrank ℝ E)
    {η : E} (hη : ‖η‖ = 1)
    {h : ℝ} (hh : 0 < h) :
    uniformSphereMeasure E {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫} ≤
      ENNReal.ofReal
        ((polarConstant (Module.finrank ℝ E) *
          (2 : ℝ) ^ |((Module.finrank ℝ E : ℝ) - 3) / 2| /
          (((Module.finrank ℝ E : ℝ) - 1) / 2) + 1) *
          h ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  rcases le_or_gt h 1 with hh1 | hh1
  · exact uniformSphereMeasure_cap_le_of_le_one hd hη hh hh1
  · have hd' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    set d := Module.finrank ℝ E
    set p : ℝ := ((d : ℝ) - 3) / 2
    set c := polarConstant d
    have hc : 0 < c := polarConstant_pos hd
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := E)
        (lt_of_lt_of_le (by decide : 0 < 2) hd)
    have hα : 0 < ((d : ℝ) - 1) / 2 := by linarith
    have hcoef : 0 ≤ c * (2 : ℝ) ^ |p| / (((d : ℝ) - 1) / 2) := by positivity
    calc uniformSphereMeasure E {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫}
        ≤ uniformSphereMeasure E univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal ((c * (2 : ℝ) ^ |p| / (((d : ℝ) - 1) / 2) + 1) *
            h ^ (((d : ℝ) - 1) / 2)) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hone : 1 ≤ h ^ (((d : ℝ) - 1) / 2) := Real.one_le_rpow hh1.le hα.le
          nlinarith

/-- **Mass of a spherical cap.** In any dimension `d`, for a unit vector `η` and any `h : ℝ`, the
uniform measure of the cap of points `y` with `1 - h ≤ ⟪η, y⟫` is at most a constant depending
only on `d` times `h ^ ((d - 1) / 2)`. For `h < 0` the cap is empty. -/
theorem uniformSphereMeasure_cap_le {η : E} (hη : ‖η‖ = 1) (h : ℝ) :
    uniformSphereMeasure E {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫} ≤
      ENNReal.ofReal
        ((polarConstant (Module.finrank ℝ E) *
          (2 : ℝ) ^ |((Module.finrank ℝ E : ℝ) - 3) / 2| /
          (((Module.finrank ℝ E : ℝ) - 1) / 2) + 1) *
          h ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  rcases lt_or_ge (Module.finrank ℝ E) 2 with hd | hd
  · rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | h1
    · have : Subsingleton E := Module.finrank_zero_iff.mp h0
      simp
    · have h1' : Module.finrank ℝ E = 1 := by omega
      have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
      simp only [h1', Nat.cast_one, sub_self, zero_div, div_zero, Real.rpow_zero, zero_add,
        mul_one, ENNReal.ofReal_one]
      exact prob_le_one
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hempty : {y : sphere (0 : E) 1 | 1 - h ≤ ⟪η, (y : E)⟫} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have := real_inner_le_norm η (y : E)
      rw [hη, norm_eq_of_mem_sphere y, one_mul] at this
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  · set d := Module.finrank ℝ E
    set K : ℝ := polarConstant d * (2 : ℝ) ^ |((d : ℝ) - 3) / 2| / (((d : ℝ) - 1) / 2) + 1
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hα : 0 < ((d : ℝ) - 1) / 2 := by linarith
    have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (K * ε ^ (((d : ℝ) - 1) / 2))) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_rpow_const hα.le))
    have ht : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (K * ε ^ (((d : ℝ) - 1) / 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal (K * (0 : ℝ) ^ (((d : ℝ) - 1) / 2)))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (measure_mono ?_).trans (uniformSphereMeasure_cap_le_of_pos hd hη hε)
    intro y hy
    have hε' : (0 : ℝ) < ε := Set.mem_Ioi.1 hε
    simp only [mem_ofPred_eq, sub_zero] at hy ⊢
    linarith
  · exact uniformSphereMeasure_cap_le_of_pos hd hη hpos

/-- **Ball growth of the uniform sphere measure.** In any dimension `d`, the uniform measure of
the points of the unit sphere in a closed ball of radius `ρ` about any point of the ambient
space is at most a constant depending only on `d` times `ρ ^ (d - 1)`. -/
theorem uniformSphereMeasure_closedBall_le (x : E) (ρ : ℝ) :
    uniformSphereMeasure E {y : sphere (0 : E) 1 | (y : E) ∈ closedBall x ρ} ≤
      ENNReal.ofReal
        ((polarConstant (Module.finrank ℝ E) *
          (2 : ℝ) ^ |((Module.finrank ℝ E : ℝ) - 3) / 2| /
          (((Module.finrank ℝ E : ℝ) - 1) / 2) + 1) *
          (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
          ρ ^ (Module.finrank ℝ E - 1)) := by
  set S : Set (sphere (0 : E) 1) := {y | (y : E) ∈ closedBall x ρ}
  rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · rw [hS, measure_empty]
    exact bot_le
  · have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hy₀)
    have hnorm : ∀ y : sphere (0 : E) 1, ‖(y : E)‖ = 1 := fun y ↦ norm_eq_of_mem_sphere y
    have hsub : S ⊆ {y : sphere (0 : E) 1 | 1 - 2 * ρ ^ 2 ≤ ⟪(y₀ : E), (y : E)⟫} := by
      intro y hy
      have hdist : ‖(y₀ : E) - (y : E)‖ ≤ 2 * ρ := by
        have h₀ : ‖(y₀ : E) - x‖ ≤ ρ := by simpa [S, dist_eq_norm] using hy₀
        have h₁ : ‖(y : E) - x‖ ≤ ρ := by simpa [S, dist_eq_norm] using hy
        calc ‖(y₀ : E) - (y : E)‖ = ‖((y₀ : E) - x) - ((y : E) - x)‖ := by congr 1; abel
          _ ≤ ‖(y₀ : E) - x‖ + ‖(y : E) - x‖ := norm_sub_le _ _
          _ ≤ 2 * ρ := by linarith
      have hsq : ‖(y₀ : E) - (y : E)‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist 2
      rw [norm_sub_sq_real, hnorm, hnorm] at hsq
      dsimp only [mem_ofPred_eq]
      nlinarith
    refine (measure_mono hsub).trans
      ((uniformSphereMeasure_cap_le (hnorm y₀) (2 * ρ ^ 2)).trans_eq ?_)
    congr 1
    set d := Module.finrank ℝ E
    have hd : 1 ≤ d := by
      have : Nontrivial E := ⟨⟨(y₀ : E), 0, fun h ↦ by
        simpa [h] using norm_eq_of_mem_sphere y₀⟩⟩
      exact Module.finrank_pos
    have hpow : (2 * ρ ^ 2) ^ (((d : ℝ) - 1) / 2) =
        (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * ρ ^ (d - 1) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ρ 2,
        ← Real.rpow_mul hρ, ← Real.rpow_natCast ρ (d - 1)]
      congr 2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hpow]
    ring

/-- **Ball growth of surface measure.** In any dimension `d`, the surface measure of the unit
sphere assigns to every closed ambient ball of radius `ρ` mass at most a constant times
`ρ ^ (d - 1)`, independently of the centre. -/
theorem exists_toSphere_closedBall_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) (ρ : ℝ),
      ((volume : Measure E).toSphere {y : sphere (0 : E) 1 | (y : E) ∈ closedBall x ρ}) ≤
        ENNReal.ofReal (C * ρ ^ (Module.finrank ℝ E - 1)) := by
  rcases lt_or_ge (Module.finrank ℝ E) 2 with hd | hd
  · set M : ℝ := ((volume : Measure E).toSphere univ).toReal
    refine ⟨M, ENNReal.toReal_nonneg, fun x ρ ↦ ?_⟩
    set S : Set (sphere (0 : E) 1) := {y | (y : E) ∈ closedBall x ρ}
    rcases S.eq_empty_or_nonempty with hS | ⟨y₀, _⟩
    · rw [hS, measure_empty]
      exact bot_le
    · have : Nontrivial E := ⟨⟨(y₀ : E), 0, fun h ↦ by
        simpa [h] using norm_eq_of_mem_sphere y₀⟩⟩
      have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
      have hd1 : Module.finrank ℝ E - 1 = 0 := by omega
      rw [hd1, pow_zero, mul_one]
      dsimp only [M]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (subset_univ _)
  set d := Module.finrank ℝ E
  let A : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
  let B : ℝ := (polarConstant d * (2 : ℝ) ^ |((d : ℝ) - 3) / 2| / (((d : ℝ) - 1) / 2) + 1) *
    (2 : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 < A := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by linarith)
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    have := polarConstant_pos hd
    have : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
    dsimp [B]
    positivity
  refine ⟨A * B, mul_nonneg hA.le hB, fun x ρ ↦ ?_⟩
  rcases lt_or_ge ρ 0 with hρ | hρ
  · have hempty : {y : sphere (0 : E) 1 | (y : E) ∈ closedBall x ρ} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_closedBall, mem_empty_iff_false, iff_false, not_le]
      exact hρ.trans_le dist_nonneg
    rw [hempty, measure_empty]
    exact bot_le
  have hb := uniformSphereMeasure_closedBall_le (E := E) x ρ
  rw [uniformSphereMeasure_apply] at hb
  have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.2 hA).ne'
  have := (ENNReal.div_le_iff hA0 ENNReal.ofReal_ne_top).1 hb
  refine this.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [B]
  ring

end TauCeti.Probability
