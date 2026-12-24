/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.Ergodic.MeasureEntropy.ToralEndomorphism

/-!
# Check: the entropy of the cat map

The characteristic polynomial of the cat map `!![2, 1; 1, 1]` is `X² - 3X + 1`, with roots
`(3 ± √5) / 2`. Only `(3 + √5) / 2` has modulus greater than one, so the toral endomorphism of the
cat map has entropy `log ((3 + √5) / 2)`, both for Haar measure
(`TauCeti.measureEntropy_toralEndomorphism_catMap`) and topologically
(`TauCeti.coverEntropy_toralEndomorphism_catMap`).
-/

public section

open MeasureTheory Polynomial

namespace TauCeti

/-- The complex characteristic roots of the cat map are `(3 + √5) / 2` and `(3 - √5) / 2`. -/
theorem aroots_charpoly_catMap :
    catMap.charpoly.aroots ℂ = {(((3 + √5) / 2 : ℝ) : ℂ), (((3 - √5) / 2 : ℝ) : ℂ)} := by
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h : catMap.charpoly.map (algebraMap ℤ ℂ) =
      (X - C (((3 + √5) / 2 : ℝ) : ℂ)) * (X - C (((3 - √5) / 2 : ℝ) : ℂ)) := by
    have hC : (C (((3 + √5) / 2 : ℝ) : ℂ) + C (((3 - √5) / 2 : ℝ) : ℂ) : ℂ[X]) = 3 ∧
        (C (((3 + √5) / 2 : ℝ) : ℂ) * C (((3 - √5) / 2 : ℝ) : ℂ) : ℂ[X]) = 1 := by
      constructor
      · rw [← C_add, show (3 : ℂ[X]) = C 3 from (map_ofNat C 3).symm]
        congr 1
        push_cast
        ring
      · rw [← C_mul, ← C_1]
        congr 1
        push_cast
        linear_combination -h5 / 4
    have hp : catMap.charpoly.map (algebraMap ℤ ℂ) = X ^ 2 - 3 * X + 1 := by
      rw [Matrix.charpoly_fin_two, det_catMap, catMap_def]
      simp [Matrix.trace_fin_two]
    rw [hp]
    linear_combination (X : ℂ[X]) * hC.1 - hC.2
  rw [aroots_def, h, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- The sum of `log ‖λ‖` over the expanding characteristic roots of the cat map is
`log ((3 + √5) / 2)`. -/
private theorem sum_log_norm_aroots_catMap :
    (((catMap.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum =
      Real.log ((3 + √5) / 2) := by
  have h2 : 2 < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 : √5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : ‖(((3 + √5) / 2 : ℝ) : ℂ)‖ = (3 + √5) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hm : ‖(((3 - √5) / 2 : ℝ) : ℂ)‖ = (3 - √5) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [aroots_charpoly_catMap, Multiset.insert_eq_cons,
    Multiset.filter_cons_of_pos _ (by rw [hp]; linarith), Multiset.filter_singleton,
    ite_eq_right (by rw [hm]; linarith), Multiset.map_cons, hp]
  simp

/-- **The entropy of the cat map for Haar measure** is `log ((3 + √5) / 2)`. -/
theorem measureEntropy_toralEndomorphism_catMap :
    measureEntropy volume (toralEndomorphism catMap) =
      ENNReal.ofReal (Real.log ((3 + √5) / 2)) := by
  rw [measureEntropy_toralEndomorphism (by simp), sum_log_norm_aroots_catMap]

/-- **The topological entropy of the cat map** is `log ((3 + √5) / 2)`, equal to its entropy for
Haar measure. -/
theorem coverEntropy_toralEndomorphism_catMap :
    Dynamics.coverEntropy (toralEndomorphism catMap) Set.univ = Real.log ((3 + √5) / 2) := by
  rw [coverEntropy_toralEndomorphism (by simp), sum_log_norm_aroots_catMap]

end TauCeti
