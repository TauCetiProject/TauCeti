/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.LagrangeBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.NumberTheory.Harmonic.Bounds

/-!
# The Lebesgue constant of the Chebyshev points

Let `ℓᵢ`, `i < n`, be the Lagrange basis polynomials of the `n` Chebyshev points
`chebyshevRoot n i = cos θᵢ`, `θᵢ = (2 i + 1) π / (2 n)`. At the endpoint `1`,
`ℓᵢ(1) = (-1) ^ i cot (θᵢ / 2) / n` (`TauCeti.eval_basis_range_chebyshevRoot_one`). So the Lebesgue
function of these points takes at `1` the value `(1 / n) ∑_{i < n} cot ((2 i + 1) π / (4 n))`
(`TauCeti.lebesgueFunction_chebyshevRoot_one`).

The point `1` is not a node, so the formula for the Lagrange basis of the Chebyshev points away
from the nodes (`TauCeti.eval_basis_range_chebyshevRoot`) and `T n (1) = 1` give
`ℓᵢ(1) = (-1) ^ i sin θᵢ / (n (1 - cos θᵢ))`; here `1` is not a node since `T n` vanishes at the
nodes. The half-angle formula
`cot (θ / 2) = sin θ / (1 - cos θ)` (`Real.cot_half`) completes the computation, and
`0 < θᵢ / 2 < π / 2` makes the cotangent positive.

This value is at least `(2/π) log n`, so the Lebesgue constant of the Chebyshev points on
`[-1, 1]` is at least `(2/π) log n`
(`TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`).
With `uᵢ = (2 i + 1) π / (4 n) ∈ (0, π/2)`, the bound `cot u ≥ 1/u - u/2`
(`Real.inv_sub_div_two_le_cot`) gives `λ(1) ≥ (4/π) ∑_{i < n} 1/(2 i + 1) - π/8`, and
`log (2 n + 1) ≤ 2 ∑_{i < n} 1/(2 i + 1)` (`TauCeti.log_add_mul_sub_log_le_mul_sum_range_inv`)
turns this into `λ(1) ≥ (2/π) log n + (2/π) log 2 - π/8`, where `(2/π) log 2 > π/8` because
`π² < 16 log 2`.

For every `n` the Lebesgue constant on `[-1, 1]` equals the Lebesgue function at `1`.
For `n > 0` this constant is also the mean of the cosecants of the node angles, since opposite
nodes have supplementary angles. Away from the nodes a cotangent formula for `λ(cos t)` gives
an upper bound of period `π / n`.

Conversely the Lebesgue constant is at most `(2/π) (log n + 3)`, hence at most `(2/π) log n + 3`
(`TauCeti.lebesgueConstant_chebyshevRoot_le`). Since it equals `λ(1)`, the bound `cot u < 1/u` on
`(0, π]` (`Real.cot_lt_inv`) gives `λ(1) ≤ (4/π) ∑_{i < n} 1/(2 i + 1)`, and that sum is at most
`(3 + log n)/2` (`TauCeti.sum_range_inv_two_mul_add_one_le`). By Lebesgue's inequality
(`TauCeti.norm_sub_interpolate_le`), the error of interpolation at these points is therefore at
most `(2/π) log n + 4` times the error of best approximation.

## Main statements

* `TauCeti.lebesgueFunction_chebyshevRoot_cos`: the cotangent formula away from the nodes.
* `TauCeti.lebesgueConstant_chebyshevRoot_eq_lebesgueFunction_one`: the maximum is attained at `1`.
* `TauCeti.lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin`: the cosecant formula.
* `TauCeti.eval_basis_range_chebyshevRoot_one`: for `i < n`,
  `ℓᵢ(1) = (-1) ^ i cot ((2 i + 1) π / (4 n)) / n`.
* `TauCeti.lebesgueFunction_chebyshevRoot_one`: the Lebesgue function of the `n` Chebyshev points
  at `1` is `(∑_{i < n} cot ((2 i + 1) π / (4 n))) / n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one`: that value is at least
  `(2/π) log n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`: the Lebesgue constant of the `n`
  Chebyshev points on `[-1, 1]` is at least `(2/π) log n`.
* `TauCeti.lebesgueConstant_chebyshevRoot_le_two_div_pi_mul_log_add_three`: it is at most
  `(2/π) (log n + 3)`.
* `TauCeti.lebesgueConstant_chebyshevRoot_le`: it is at most `(2/π) log n + 3`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes, August 17, 2011, proof of
  Theorem 3.7.2, pp. 46–47. We follow Sun's reduction of the maximum to `x = 1` using the
  cotangent identities (3.7.10)–(3.7.11). Sun lists the nodes in reverse order in (3.7.8)
  and gives the formula for `λ(1)` on p. 47. Here we prove periodicity of the upper bound
  by telescoping two shifted sums, then compare distances to the nodes in the first gap.
  Sun's Theorem 3.7.2 states the upper bound with `4` in place of `3`.
-/

public section

namespace TauCeti

open Finset Polynomial Polynomial.Chebyshev Real

/-- At the endpoint `1`, the Lagrange basis polynomial `ℓᵢ` of the `n` Chebyshev points
`chebyshevRoot n j`, `j < n`, takes the value `(-1) ^ i cot ((2 i + 1) π / (4 n)) / n`. -/
theorem eval_basis_range_chebyshevRoot_one {n i : ℕ} (hi : i < n) :
    (Lagrange.basis (range n) (chebyshevRoot n) i).eval 1 =
      (-1) ^ i * cot ((2 * i + 1) * π / (4 * n)) / n := by
  -- `1` is not a node: the nodes are zeros of `T n`, and `T n (1) = 1`.
  have hne : (1 : ℝ) ≠ chebyshevRoot n i := fun h ↦ by
    have h0 := eval_T_real_chebyshevRoot (n := n) (by omega) i
    rw [← h, T_eval_one] at h0
    exact one_ne_zero h0
  have hhalf : (2 * i + 1) * π / (4 * n) = (2 * i + 1) * π / (2 * n) / 2 := by ring
  rw [eval_basis_range_chebyshevRoot hi hne, T_eval_one, hhalf, cot_half, ← chebyshevRoot_def,
    mul_one, div_mul_eq_div_div_swap, mul_div_assoc]

/-- **The Lebesgue function of the Chebyshev points at `1`.** The Lebesgue function of the `n`
Chebyshev points `chebyshevRoot n i`, `i < n`, takes at `1` the value
`(∑_{i < n} cot ((2 i + 1) π / (4 n))) / n`. For `n = 0` both sides are `0`. -/
theorem lebesgueFunction_chebyshevRoot_one (n : ℕ) :
    lebesgueFunction (range n) (chebyshevRoot n) 1 =
      (∑ i ∈ range n, cot ((2 * i + 1) * π / (4 * n))) / n := by
  rw [lebesgueFunction_def, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  obtain ⟨hpos, hlt⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo hi
  have hcot := (cot_pos_iff_of_mem_Ioo ⟨hpos, by linarith [pi_pos]⟩).mpr hlt
  rw [eval_basis_range_chebyshevRoot_one hi, abs_div, abs_mul, abs_neg_one_pow, one_mul,
    Nat.abs_cast, abs_of_pos hcot]

/-- The Lebesgue function of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is at least
`(2/π) log n` at `1`. For `n = 0` both sides are `0`. -/
theorem two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one (n : ℕ) :
    2 / π * log n ≤ lebesgueFunction (range n) (chebyshevRoot n) 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [lebesgueFunction_empty]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- `S = ∑_{i < n} 1/(2 i + 1)` is at least `log (2 n + 1) / 2 ≥ (log 2 + log n) / 2`.
  set S := ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ with hS
  have hlog : log 2 + log n ≤ 2 * S := by
    have h := log_add_mul_sub_log_le_mul_sum_range_inv one_pos zero_le_two n
    simp only [log_one, sub_zero] at h
    rw [← log_mul two_ne_zero hn'.ne', hS]
    calc log (2 * n) ≤ log (1 + n * 2) := log_le_log (by positivity) (by linarith)
      _ ≤ 2 * ∑ i ∈ range n, ((1 : ℝ) + i * 2)⁻¹ := h
      _ = 2 * ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ := by simp only [add_comm, mul_comm]
  -- Termwise, `cot uᵢ ≥ 1/uᵢ - uᵢ/2 = (4 n/π)/(2 i + 1) - (2 i + 1) π/(8 n)`.
  have hcot : ∀ i ∈ range n, 4 * n / π * ((2 * i + 1 : ℝ))⁻¹ - (2 * i + 1) * π / (8 * n) ≤
      cot ((2 * i + 1) * π / (4 * n)) := fun i hi ↦ by
    obtain ⟨h0, h1⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo (mem_range.mp hi)
    refine le_of_eq_of_le ?_ (inv_sub_div_two_le_cot h0 h1.le)
    field_simp
    ring
  -- The first `n` odd numbers add up to `n²` (`Finset.sum_range_add_two_mul` with `D = 0`).
  have hodd : ∑ i ∈ range n, (2 * i + 1 : ℝ) = n ^ 2 := by
    have h := sum_range_add_two_mul 0 n
    simp only [zero_add] at h
    exact_mod_cast h.trans (sq n).symm
  have hsum : ∑ i ∈ range n, (4 * n / π * ((2 * i + 1 : ℝ))⁻¹ - (2 * i + 1) * π / (8 * n)) =
      4 * n / π * S - π * n / 8 := by
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, hodd, ← hS]
    field_simp
  -- `π² < 16 log 2` absorbs the constant `π/8`.
  have key : 2 * log n + π ^ 2 / 8 ≤ 4 * S := by
    nlinarith [pi_lt_d2, pi_pos, log_two_gt_d9]
  rw [lebesgueFunction_chebyshevRoot_one, le_div_iff₀ hn']
  calc 2 / π * log n * n = 2 * log n * n / π := by ring
    _ ≤ (4 * S - π ^ 2 / 8) * n / π := by gcongr; linarith
    _ = 4 * n / π * S - π * n / 8 := by field_simp
    _ ≤ ∑ i ∈ range n, cot ((2 * i + 1) * π / (4 * n)) := hsum ▸ sum_le_sum hcot

/-- **The Lebesgue constant of the Chebyshev points grows at least logarithmically.** On
`[-1, 1]`, the Lebesgue constant of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is at
least `(2/π) log n`. -/
theorem two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot (n : ℕ) :
    2 / π * log n ≤ lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) :=
  (two_div_pi_mul_log_le_lebesgueFunction_chebyshevRoot_one n).trans
    (lebesgueFunction_le_lebesgueConstant ⟨by norm_num, le_rfl⟩)

/-! ### Comparing with the endpoint

For `n > 0` and `x = cos t` away from the nodes, each basis value is proportional to the sum
of two cotangents. Taking their absolute values separately gives a bound of period `π / n`.
For `|t| < π / (2 n)` both cotangents are positive and the bound is exact.
-/

private noncomputable def shiftedCot (n i : ℕ) (t : ℝ) : ℝ :=
  cot ((chebyshevRootAngle n i + t) / 2)

private theorem shiftedCot_def (n i : ℕ) (t : ℝ) :
    shiftedCot n i t = cot ((chebyshevRootAngle n i + t) / 2) :=
  (rfl)

private noncomputable def absCotSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, |shiftedCot n i t|

private theorem absCotSum_def (n : ℕ) (t : ℝ) :
    absCotSum n t = ∑ i ∈ range n, |shiftedCot n i t| :=
  (rfl)

-- Shifting by one mesh width moves each term to its successor.
private theorem absCotSum_sub (n : ℕ) (t : ℝ) :
    absCotSum n (t + π / n) - absCotSum n t =
      |shiftedCot n n t| - |shiftedCot n 0 t| := by
  have hs (i : ℕ) : shiftedCot n i (t + π / n) = shiftedCot n (i + 1) t := by
    simp only [shiftedCot_def, chebyshevRootAngle_def, Nat.cast_add, Nat.cast_one]
    apply congrArg cot
    ring
  simp only [absCotSum_def, hs, ← sum_sub_distrib]
  exact sum_range_sub (fun i ↦ |shiftedCot n i t|) n

private theorem periodic_absCotSum_mul_abs_cos (n : ℕ) :
    Function.Periodic (fun t ↦ (absCotSum n t + absCotSum n (-t)) *
      |cos (n * t)| / (2 * n)) (π / n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Function.Periodic]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  intro t
  -- The two boundary terms cancel against those for the opposite shift.
  have he : |shiftedCot n n t| = |shiftedCot n n (-(t + π / n))| := by
    simp only [shiftedCot_def, chebyshevRootAngle_def]
    rw [← abs_neg (cot ((_ + -(t + π / n)) / 2)), ← cot_pi_sub]
    apply congrArg (fun x ↦ |cot x|)
    field_simp
    ring
  have hz : |shiftedCot n 0 t| = |shiftedCot n 0 (-(t + π / n))| := by
    simp only [shiftedCot_def, chebyshevRootAngle_def, Nat.cast_zero]
    rw [← abs_neg (cot ((_ + -(t + π / n)) / 2)), ← cot_neg]
    apply congrArg (fun x ↦ |cot x|)
    ring
  have hp := absCotSum_sub n t
  have hm := absCotSum_sub n (-(t + π / n))
  rw [he, hz] at hp
  have h : -(t + π / n) + π / n = -t := by ring
  rw [h] at hm
  have hs := (sub_eq_sub_iff_add_eq_add.mp (hp.trans hm.symm)).trans (add_comm _ _)
  have ht : (n : ℝ) * (t + π / n) = n * t + π := by field_simp
  simp only [hs, ht, cos_add_pi, abs_neg]

/-- Away from the nodes, the Lebesgue function at `cos t` is a sum of absolute values
of cotangent pairs with a common factor `|cos (n t)| / (2 n)`. -/
theorem lebesgueFunction_chebyshevRoot_cos {n : ℕ} {t : ℝ}
    (h : ∀ i ∈ range n, cos t ≠ chebyshevRoot n i) :
    lebesgueFunction (range n) (chebyshevRoot n) (cos t) =
      (∑ i ∈ range n, |cot ((chebyshevRootAngle n i + t) / 2) +
        cot ((chebyshevRootAngle n i - t) / 2)|) * |cos (n * t)| / (2 * n) := by
  rw [lebesgueFunction_def, sum_mul, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hne := h i hi
  rw [eval_basis_range_chebyshevRoot (mem_range.mp hi) hne, T_real_cos, Int.cast_natCast]
  rw [← cos_chebyshevRootAngle] at hne ⊢
  simp only [← chebyshevRootAngle_def, cot_add_div_two_add_cot_sub_div_two hne,
    abs_div, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast, abs_two]
  ring

private theorem absCotSum_mul_abs_cos_div_le (n : ℕ) (u : ℝ) :
    (absCotSum n u + absCotSum n (-u)) * |cos (n * u)| / (2 * n) ≤
      lebesgueFunction (range n) (chebyshevRoot n) 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨t, ⟨hl, hr⟩, he⟩ := (periodic_absCotSum_mul_abs_cos n).exists_mem_Ico
    (by positivity) u (-(π / (2 * n)))
  have hupp : -(π / (2 * n)) + π / n = π / (2 * n) := by ring
  rw [hupp] at hr
  have ht := abs_le.mpr ⟨hl, hr.le⟩
  rw [he]
  by_cases h : ∀ i ∈ range n, cos t ≠ chebyshevRoot n i
  · have hp (i : ℕ) (hi : i ∈ range n) (v : ℝ) (hv : |v| ≤ π / (2 * n)) :
        0 ≤ shiftedCot n i v := by
      obtain ⟨hl, hr⟩ := chebyshevRootAngle_mem_Icc (mem_range.mp hi)
      obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
      rw [shiftedCot_def, ← tan_inv_eq_cot, inv_nonneg]
      exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
    have he : absCotSum n t + absCotSum n (-t) =
        ∑ i ∈ range n, |shiftedCot n i t + shiftedCot n i (-t)| := by
      rw [absCotSum_def, absCotSum_def, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have ha := hp i hi t ht
      have hb := hp i hi (-t) (by rwa [abs_neg])
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    rw [he]
    simp only [shiftedCot_def, ← sub_eq_add_neg, ← lebesgueFunction_chebyshevRoot_cos h]
    refine lebesgueFunction_le_of_abs_sub_le fun i hi ↦ ?_
    obtain ⟨hl, hr⟩ := chebyshevRootAngle_mem_Icc (mem_range.mp hi)
    refine Set.abs_sub_left_of_mem_uIcc (Set.mem_uIcc_of_le ?_ (cos_le_one t))
    rw [← cos_chebyshevRootAngle, ← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [abs_nonneg t]) (ht.trans hl)
  push Not at h
  obtain ⟨i, _, he⟩ := h
  have hz := eval_T_real_chebyshevRoot hn.ne' i
  rw [← he, T_real_cos, Int.cast_natCast] at hz
  rw [hz, abs_zero, mul_zero, zero_div]
  exact lebesgueFunction_nonneg _

/-- The Lebesgue constant of the Chebyshev points on `[-1, 1]` is attained at `1`. -/
theorem lebesgueConstant_chebyshevRoot_eq_lebesgueFunction_one (n : ℕ) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) =
      lebesgueFunction (range n) (chebyshevRoot n) 1 := by
  refine le_antisymm ((lebesgueConstant_le_iff (lebesgueFunction_nonneg _)).2 fun x hx ↦ ?_)
    (lebesgueFunction_le_lebesgueConstant ⟨by norm_num, le_rfl⟩)
  by_cases h : ∀ i ∈ range n, x ≠ chebyshevRoot n i
  · obtain ⟨t, _, rfl⟩ := surjOn_cos hx
    rw [lebesgueFunction_chebyshevRoot_cos h]
    refine le_trans ?_ (absCotSum_mul_abs_cos_div_le n t)
    gcongr
    rw [absCotSum_def, absCotSum_def, ← sum_add_distrib]
    simp only [sub_eq_add_neg, shiftedCot_def]
    exact sum_le_sum fun _ _ ↦ abs_add_le _ _
  push Not at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [lebesgueFunction_at_node (chebyshevRoot_injOn n) hi]
  exact one_le_lebesgueFunction (chebyshevRoot_injOn n) ⟨i, hi⟩ _

/-- The Chebyshev Lebesgue constant is the mean of the cosecants of the node angles.
For the empty set of nodes both sides vanish. -/
theorem lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin (n : ℕ) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) =
      (∑ i ∈ range n, 1 / sin (chebyshevRootAngle n i)) / n := by
  rw [lebesgueConstant_chebyshevRoot_eq_lebesgueFunction_one, lebesgueFunction_chebyshevRoot_one]
  -- Pair each half-angle with the half-angle at the reflected index.
  have h := sum_range_reflect (fun i ↦ cot (chebyshevRootAngle n i / 2)) n
  rw [sum_congr rfl (fun i hi ↦ congrArg (fun x ↦ cot (x / 2))
    (chebyshevRootAngle_reflect (mem_range.mp hi)))] at h
  simp only [← one_div_sin_sub_cot, sum_sub_distrib] at h
  have hh (i : ℕ) : (2 * i + 1) * π / (4 * n) =
      chebyshevRootAngle n i / 2 := by rw [chebyshevRootAngle_def]; ring
  simp only [hh, ← one_div_sin_add_cot, sum_add_distrib] at h ⊢
  apply congrArg (· / (n : ℝ))
  linarith

/-! ### The upper bound -/

/-- **The Lebesgue constant of the Chebyshev points grows at most logarithmically.** On
`[-1, 1]`, the Lebesgue constant of the `n` Chebyshev points `chebyshevRoot n i`, `i < n`, is at
most `(2/π) (log n + 3)`. For `n = 0` there are no nodes, the left side is `0` and the right side
`6/π`. -/
theorem lebesgueConstant_chebyshevRoot_le_two_div_pi_mul_log_add_three (n : ℕ) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) ≤ 2 / π * (log n + 3) := by
  rw [lebesgueConstant_chebyshevRoot_eq_lebesgueFunction_one, lebesgueFunction_chebyshevRoot_one]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [range_zero, sum_empty, CharP.cast_eq_zero, div_zero, log_zero, zero_add]
    positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Termwise, `cot uᵢ < 1/uᵢ = (4 n/π)/(2 i + 1)` for `uᵢ = (2 i + 1) π/(4 n) ∈ (0, π/2)`.
  have hcot : ∀ i ∈ range n,
      cot ((2 * i + 1) * π / (4 * n)) ≤ 4 * n / π * ((2 * i + 1 : ℝ))⁻¹ := fun i hi ↦ by
    obtain ⟨h0, h1⟩ := two_mul_add_one_mul_pi_div_four_mul_mem_Ioo (mem_range.mp hi)
    refine (cot_lt_inv h0 (by linarith [pi_pos])).le.trans_eq ?_
    field_simp
  rw [div_le_iff₀ hn']
  calc ∑ i ∈ range n, cot ((2 * i + 1) * π / (4 * n))
      ≤ 4 * n / π * ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ := by
        rw [mul_sum]
        exact sum_le_sum hcot
    _ ≤ 4 * n / π * ((3 + log n) / 2) := by gcongr; exact sum_range_inv_two_mul_add_one_le n
    _ = 2 / π * (log n + 3) * n := by field_simp; ring

/-- **The Lebesgue constant of the Chebyshev points** on `[-1, 1]`, of the `n` points
`chebyshevRoot n i`, `i < n`, is at most `(2/π) log n + 3`. For `n = 0` there are no nodes and the
statement reads `0 ≤ 3`. -/
theorem lebesgueConstant_chebyshevRoot_le (n : ℕ) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) ≤ 2 / π * log n + 3 := by
  refine (lebesgueConstant_chebyshevRoot_le_two_div_pi_mul_log_add_three n).trans ?_
  -- The constant `6/π` is below `3` because `π > 2`.
  have h : 6 / π ≤ 3 := (div_le_iff₀ pi_pos).2 (by linarith [pi_gt_three])
  linarith [mul_add (2 / π) (log n) 3, show 2 / π * 3 = 6 / π by ring]

end TauCeti
