/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure

/-!
# Uniqueness and nonuniqueness for truncated Hamburger moments

The moments of the symmetric law on ±1 through degree four determine the measure.
For the uniform law on the unit interval even the moments through degree five admit
infinitely many solutions. The three-point Gauss–Legendre rule and Lebesgue measure
give the endpoints of a family distinguished by the sixth moment.
-/

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The moments `1, 0, 1, 0, 1` have a unique representing measure. -/
example :
    ∃! μ : Measure ℝ, RepresentsUpTo μ (fun k => if Even k then 1 else 0) 4 := by
  let m : ℕ → ℝ := fun k => if Even k then 1 else 0
  have h := ((represents_dirac (-1)).add (represents_dirac 1)).smul
    (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
  have hm : (1 / 2 : ℝ) • ((fun k : ℕ => (-1 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k) = m := by
    funext k
    simp [m, smul_eq_mul, neg_one_pow_eq_ite]
    split <;> norm_num
  rw [ENNReal.toReal_ofReal (by norm_num), hm] at h
  have hd : (hankelMatrix m 3).det = 0 := by
    apply Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 2)
    ext j
    simp [m, hankelMatrix_apply, Nat.even_add]
  refine ⟨_, h.representsUpTo 4, fun ν hν => ?_⟩
  exact eq_of_representsUpTo_of_not_posDef (k := 2) (fun hp => hp.det_pos.ne' hd)
    hν (h.representsUpTo _)

/-- Infinitely many measures agree with Lebesgue measure on the unit interval
through degree five, hence also for the degree-four truncated problem. -/
example (d : ℕ) (hd : d ≤ 5) :
    {μ : Measure ℝ | RepresentsUpTo μ (fun k => 1 / (k + 1 : ℝ)) d}.Infinite := by
  let m : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hu : Represents μ m := by
    refine represents_iff.mpr fun k => ⟨(continuous_id.pow k).integrableOn_Icc, ?_⟩
    dsimp only [μ, m]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  -- The three-point Gauss rule has sixth moment 57/400 instead of 1/7.
  let ν := ENNReal.ofReal (5 / 18) • (Measure.dirac (1 / 2 - Real.sqrt 15 / 10) +
    Measure.dirac (1 / 2 + Real.sqrt 15 / 10)) +
    ENNReal.ofReal (4 / 9) • Measure.dirac (1 / 2 : ℝ)
  have hg : RepresentsUpTo ν (fun k => if k = 6 then 57 / 400 else m k) 6 := by
    have h := (((represents_dirac (1 / 2 - Real.sqrt 15 / 10)).add
      (represents_dirac (1 / 2 + Real.sqrt 15 / 10))).smul
        (c := ENNReal.ofReal (5 / 18)) ENNReal.ofReal_ne_top).add
      ((represents_dirac (1 / 2)).smul (c := ENNReal.ofReal (4 / 9)) ENNReal.ofReal_ne_top)
    refine representsUpTo_iff.mpr fun k hk => ⟨h.integrable_pow k, ?_⟩
    dsimp only [ν]
    rw [h.integral_pow]
    have hs (n : ℕ) : Real.sqrt 15 ^ (2 * n) = 15 ^ n := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    interval_cases k <;> norm_num [m, smul_eq_mul] <;> ring_nf <;>
      norm_num [show Real.sqrt 15 ^ 4 = 15 ^ 2 from hs 2,
        show Real.sqrt 15 ^ 6 = 15 ^ 3 from hs 3, Real.sq_sqrt]
  let f (t : ℝ) := ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      RepresentsUpTo (f t) (fun k => t * m k + (1 - t) *
        (if k = 6 then 57 / 400 else m k)) 6 := by
    have h := ((hu.representsUpTo 6).smul (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top).add
      (hg.smul (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top)
    rwa [ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)] at h
  refine Set.infinite_of_injOn_mapsTo (f := f) ?_ ?_ (Set.Icc_infinite zero_lt_one)
  · intro s hs t ht heq
    have h := (hf s hs).integral_pow (le_refl 6)
    rw [heq, (hf t ht).integral_pow (le_refl 6)] at h
    norm_num [m] at h
    linarith
  · intro t ht
    refine representsUpTo_iff.mpr fun k hk => ⟨(hf t ht).integrable_pow (by omega), ?_⟩
    rw [(hf t ht).integral_pow (by omega), ite_eq_right (by omega)]
    dsimp only [m]
    ring

end TauCeti
