/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The convex function of the Jensen–Shannon divergence

The Jensen–Shannon divergence of weight `a ∈ [0, 1]` compares two measures through the function
`x ↦ a x log x - (a x + 1 - a) log (a x + 1 - a)` of their density. This file computes its first two
derivatives, deduces that it is convex, and compares it with the functions
`x ↦ b x + 1 - b - x ^ b` of the Hellinger integrals of order `b ∈ (0, 1)`.

Both functions vanish at `1` together with their derivatives, so an inequality between second
derivatives gives the same inequality between the functions. The second derivatives are
`a (1 - a) / (x (a x + 1 - a))` and `b (1 - b) x ^ (b - 2)`, and the weighted inequality between
the arithmetic and the geometric mean gives the largest value of their quotient.

## Main definitions

* `TauCeti.jensenShannonFun`: the function above.

## Main results

* `TauCeti.hasDerivAt_jensenShannonFun`, `TauCeti.hasDerivAt_deriv_jensenShannonFun`: its first two
  derivatives.
* `TauCeti.convexOn_jensenShannonFun`: it is convex on `[0, ∞)`.
* `TauCeti.jensenShannonFun_le`: the comparison with the Hellinger functions.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
files `Statlib/Divergence/JensenShannon/Basic.lean`, section `JensenShannonFun`, and
`Statlib/Divergence/JensenShannon/Hellinger.lean`, for the comparison of second derivatives, by
Rémy Degenne.

## References

* H.-C. Cheng, C. Hirche, C. Rouzé, *Sample complexity of locally differentially private quantum
  hypothesis testing*, arXiv:2406.18658, Lemma 3.7, for the comparison.
-/

public section

open Real Set

namespace TauCeti

variable {a b x : ℝ}

/-- The function `x ↦ a x log x - (a x + (1 - a)) log (a x + (1 - a))`, of which the Jensen–Shannon
divergence of weight `a` is the `f`-divergence. -/
noncomputable def jensenShannonFun (a x : ℝ) : ℝ :=
  a * (x * log x) - (a * x + (1 - a)) * log (a * x + (1 - a))

/-- The defining formula of the Jensen–Shannon function. -/
theorem jensenShannonFun_def (a x : ℝ) :
    jensenShannonFun a x = a * (x * log x) - (a * x + (1 - a)) * log (a * x + (1 - a)) :=
  (rfl)

/-- The Jensen–Shannon function vanishes at `1`. -/
@[simp]
theorem jensenShannonFun_one (a : ℝ) : jensenShannonFun a 1 = 0 := by
  simp [jensenShannonFun_def]

/-- The Jensen–Shannon function is continuous on the whole line. -/
@[fun_prop]
theorem continuous_jensenShannonFun (a : ℝ) : Continuous (jensenShannonFun a) := by
  have h : Continuous fun x : ℝ ↦ (a * x + (1 - a)) * log (a * x + (1 - a)) :=
    continuous_mul_log.comp (by fun_prop)
  exact (continuous_mul_log.const_mul a).sub h

private lemma mul_add_one_sub_pos (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    0 < a * x + (1 - a) := by
  rcases ha0.eq_or_lt with rfl | ha0
  · simp
  · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hx) (sub_nonneg.mpr ha1)

private lemma hasDerivAt_mul_add_one_sub (a x : ℝ) :
    HasDerivAt (fun y ↦ a * y + (1 - a)) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const (1 - a)

/-- The first derivative of the Jensen–Shannon function. -/
theorem hasDerivAt_jensenShannonFun (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (jensenShannonFun a) (a * log x - a * log (a * x + (1 - a))) x := by
  have hm := mul_add_one_sub_pos ha0 ha1 hx
  have h := ((hasDerivAt_mul_log hx.ne').const_mul a).sub
    ((hasDerivAt_mul_log hm.ne').comp x (hasDerivAt_mul_add_one_sub a x))
  exact h.congr_deriv (by ring)

/-- The second derivative of the Jensen–Shannon function. -/
theorem hasDerivAt_deriv_jensenShannonFun (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    HasDerivAt (fun y ↦ a * log y - a * log (a * y + (1 - a)))
      (a * (1 - a) / (x * (a * x + (1 - a)))) x := by
  have hm := mul_add_one_sub_pos ha0 ha1 hx
  have h := ((hasDerivAt_log hx.ne').const_mul a).sub
    (((hasDerivAt_mul_add_one_sub a x).log hm.ne').const_mul a)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The Jensen–Shannon function of weight `a ∈ [0, 1]` is convex on `[0, ∞)`. -/
theorem convexOn_jensenShannonFun (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ConvexOn ℝ (Ici 0) (jensenShannonFun a) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (f' := fun x ↦ a * log x - a * log (a * x + (1 - a)))
    (f'' := fun x ↦ a * (1 - a) / (x * (a * x + (1 - a))))
    (continuous_jensenShannonFun a).continuousOn ?_ ?_ ?_ <;> rw [interior_Ici] <;> intro x hx
  · exact (hasDerivAt_jensenShannonFun ha0 ha1 hx).hasDerivWithinAt
  · exact (hasDerivAt_deriv_jensenShannonFun ha0 ha1 hx).hasDerivWithinAt
  · exact div_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1))
      (mul_pos hx (mul_add_one_sub_pos ha0 ha1 hx)).le

/-- The comparison of second derivatives behind `jensenShannonFun_le`, a case of the weighted
inequality between the arithmetic and the geometric mean. -/
private lemma div_mul_le_mul_rpow (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hx : 0 < x) :
    a * (1 - a) / (x * (a * x + (1 - a))) ≤
      (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) * (b * (1 - b) * x ^ (b - 2)) := by
  have ha1' : 0 < 1 - a := sub_pos.2 ha1
  have hb1' : 0 < 1 - b := sub_pos.2 hb1
  have hm := mul_add_one_sub_pos ha0.le ha1.le hx
  have hamgm : (a * x / (1 - b)) ^ (1 - b) * ((1 - a) / b) ^ b ≤ a * x + (1 - a) := by
    have h := geom_mean_le_arith_mean2_weighted hb1'.le hb0.le
      (div_nonneg (mul_nonneg ha0.le hx.le) hb1'.le) (div_nonneg ha1'.le hb0.le)
      (sub_add_cancel 1 b)
    rwa [mul_div_cancel₀ _ hb1'.ne', mul_div_cancel₀ _ hb0.ne'] at h
  have hsplit {y : ℝ} (hy : 0 < y) : y ^ (1 - b) * y ^ b = y := by
    rw [← rpow_add hy, sub_add_cancel, rpow_one]
  have hxpow : x ^ (b - 2) * x * x ^ (1 - b) = 1 := by
    nth_rw 2 [← rpow_one x]
    rw [← rpow_add hx, ← rpow_add hx, show b - 2 + 1 + (1 - b) = 0 by ring, rpow_zero]
  rw [div_le_iff₀ (mul_pos hx hm)]
  calc a * (1 - a)
      = (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) * (b * (1 - b) * x ^ (b - 2)) *
          (x * ((a * x / (1 - b)) ^ (1 - b) * ((1 - a) / b) ^ b)) := by
        rw [div_rpow (mul_nonneg ha0.le hx.le) hb1'.le, div_rpow ha1'.le hb0.le,
          mul_rpow ha0.le hx.le]
        have hA := hsplit ha0
        have hA' := hsplit ha1'
        have hB := hsplit hb0
        have hB' := hsplit hb1'
        have h1 := (rpow_pos_of_pos hb0 (1 - b)).ne'
        have h2 := (rpow_pos_of_pos hb0 b).ne'
        have h3 := (rpow_pos_of_pos hb1' (1 - b)).ne'
        have h4 := (rpow_pos_of_pos hb1' b).ne'
        generalize a ^ (1 - b) = A₁ at *
        generalize a ^ b = A₂ at *
        generalize (1 - a) ^ (1 - b) = A₃ at *
        generalize (1 - a) ^ b = A₄ at *
        generalize b ^ (1 - b) = B₁ at *
        generalize b ^ b = B₂ at *
        generalize (1 - b) ^ (1 - b) = B₃ at *
        generalize (1 - b) ^ b = B₄ at *
        field_simp
        linear_combination a * (1 - a) * (B₃ * B₄ * hB + b * hB') - b * (1 - b) *
          (A₃ * A₄ * (x ^ (b - 2) * x * x ^ (1 - b)) * hA +
            a * (x ^ (b - 2) * x * x ^ (1 - b)) * hA' + a * (1 - a) * hxpow)
    _ ≤ _ := by gcongr

/-- **Comparison with the Hellinger functions.** For `a ∈ [0, 1]` and `b ∈ (0, 1)`, the
Jensen–Shannon function of weight `a` is at most a constant times the function
`x ↦ b x + (1 - b) - x ^ b`. -/
theorem jensenShannonFun_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) (hx : 0 ≤ x) :
    jensenShannonFun a x ≤ (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) *
      (b * x + (1 - b) - x ^ b) := by
  rcases ha0.eq_or_lt with rfl | ha0
  · simp [jensenShannonFun_def, hb0.ne']
  rcases ha1.eq_or_lt with rfl | ha1
  · simp [jensenShannonFun_def, (sub_pos.2 hb1).ne']
  set C := (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b)
  -- The difference is convex, and its derivative vanishes at its zero `1`.
  set d : ℝ → ℝ := fun y ↦ C * (b * y + (1 - b) - y ^ b) - jensenShannonFun a y
  set d' : ℝ → ℝ := fun y ↦ C * (b - b * y ^ (b - 1)) - (a * log y - a * log (a * y + (1 - a)))
  have hd' {y : ℝ} (hy : 0 < y) : HasDerivAt d (d' y) y :=
    (((hasDerivAt_mul_add_one_sub b y).sub (hasDerivAt_rpow_const (.inl hy.ne'))).const_mul C).sub
      (hasDerivAt_jensenShannonFun ha0.le ha1.le hy)
  have hconv : ConvexOn ℝ (Ici 0) d := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f' := d')
      (f'' := fun y ↦ C * (b * (1 - b) * y ^ (b - 2)) - a * (1 - a) / (y * (a * y + (1 - a))))
      ?_ ?_ ?_ ?_
    · exact (((by fun_prop : Continuous fun y : ℝ ↦ b * y + (1 - b)).sub
        (continuous_rpow_const hb0.le)).const_mul C |>.sub
          (continuous_jensenShannonFun a)).continuousOn
    · intro y hy
      rw [interior_Ici] at hy ⊢
      exact (hd' hy).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy ⊢
      have h := (((hasDerivAt_rpow_const (p := b - 1) (.inl hy.ne')).const_mul b).const_sub b
        |>.const_mul C).sub (hasDerivAt_deriv_jensenShannonFun ha0.le ha1.le hy)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      rw [show b - 1 - 1 = b - 2 by ring]
      ring
    · intro y hy
      rw [interior_Ici] at hy
      exact sub_nonneg.2 (div_mul_le_mul_rpow ha0 ha1 hb0 hb1 hy)
  have hmin : IsMinOn d (Ici 0) 1 := by
    refine hconv.isMinOn_of_rightDeriv_eq_zero (by simp) ?_
    rw [(hd' one_pos).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)]
    simp [d']
  have h := hmin (mem_Ici.2 hx)
  simp only [d, mem_ofPred_eq, jensenShannonFun_one, one_rpow] at h
  linarith

end TauCeti
