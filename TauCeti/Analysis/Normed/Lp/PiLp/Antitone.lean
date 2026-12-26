/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Weighted finite-product norms of tuples with decreasing lengths

Let `x₀, …, x_{n-1}` be a tuple whose lengths `‖xₖ‖` decrease, let `b ≥ 0` and `0 < q < ∞`, and
let `S` be the `ℓᵠ` norm of the weighted tuple `(k + 1) ^ (-b) xₖ`. Since the `k + 1` largest
entries all dominate the `k`-th one, each length satisfies `‖xₖ‖ ≤ S (k + 1) ^ (b - 1/q)`
(`PiLp.norm_le_norm_toLp_smul_mul_rpow_of_antitone`). For `1 ≤ r`, the `ℓʳ` norm of `x` is
therefore at most `S` times the `ℓʳ` norm of the powers `(k + 1) ^ (b - 1/q)`
(`PiLp.norm_toLp_le_norm_toLp_smul_mul_norm_toLp_rpow_of_antitone`). When these powers are
`r`-summable, this bounds an unweighted `ℓʳ` norm by a weighted `ℓᵠ` norm with a smaller
exponent, as in the proof that cotype passes to larger exponents.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of Proposition 7.1.19, pp. 68–69.
-/

public section

open scoped ENNReal

namespace PiLp

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}

/-- In a tuple of decreasing lengths whose weighted `ℓᵠ` norm with weights `(k + 1) ^ (-b)` is
`S`, the `k`-th length is at most `S (k + 1) ^ (b - 1/q)`: the `k + 1` largest entries all
dominate it. -/
theorem norm_le_norm_toLp_smul_mul_rpow_of_antitone (x : Fin n → E)
    (hx : Antitone fun k ↦ ‖x k‖) {q : ℝ≥0∞} (hq : 0 < q.toReal) {b : ℝ} (hb : 0 ≤ b)
    (k : Fin n) :
    ‖x k‖ ≤ ‖WithLp.toLp q fun j : Fin n ↦ ((((j + 1 : ℕ) : ℝ) ^ (-b) : ℝ) : 𝕜) • x j‖ *
      ((k + 1 : ℕ) : ℝ) ^ (b - q.toReal⁻¹) := by
  rw [PiLp.norm_eq_sum hq, one_div]
  simp only [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  set S := ∑ j : Fin n, (((j + 1 : ℕ) : ℝ) ^ (-b) * ‖x j‖) ^ q.toReal
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by positivity
  have h₁ : m * (m ^ (-b) * ‖x k‖) ^ q.toReal ≤ S := by
    calc
      m * (m ^ (-b) * ‖x k‖) ^ q.toReal = ∑ _j ∈ Finset.Iic k, (m ^ (-b) * ‖x k‖) ^ q.toReal := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Iic k, (((j + 1 : ℕ) : ℝ) ^ (-b) * ‖x j‖) ^ q.toReal := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Finset.mem_Iic.mp hj
        refine Real.rpow_le_rpow (by positivity)
          (mul_le_mul ?_ (hx hjk) (norm_nonneg _) (by positivity)) hq.le
        have hjk' : (j : ℕ) ≤ k := Fin.le_iff_val_le_val.1 hjk
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by simpa [m] using (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_succ hjk'))
          (neg_nonpos.2 hb)
      _ ≤ S := Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
  have h₂ : m ^ (-b) * ‖x k‖ ≤ (S / m) ^ q.toReal⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hq).2 ((le_div_iff₀' hm).2 h₁)
  calc
    ‖x k‖ = m ^ b * (m ^ (-b) * ‖x k‖) := by
      rw [← mul_assoc, ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ m ^ b * (S / m) ^ q.toReal⁻¹ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = S ^ q.toReal⁻¹ * m ^ (b - q.toReal⁻¹) := by
      rw [Real.div_rpow hS₀ hm.le, Real.rpow_sub hm]
      ring

/-- For `1 ≤ r`, the `ℓʳ` norm of a tuple of decreasing lengths is at most its weighted `ℓᵠ` norm,
with weights `(k + 1) ^ (-b)`, times the `ℓʳ` norm of the powers `(k + 1) ^ (b - 1/q)`. -/
theorem norm_toLp_le_norm_toLp_smul_mul_norm_toLp_rpow_of_antitone {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (x : Fin n → E) (hx : Antitone fun k ↦ ‖x k‖) {q : ℝ≥0∞} (hq : 0 < q.toReal) {b : ℝ}
    (hb : 0 ≤ b) :
    ‖WithLp.toLp r x‖ ≤
      ‖WithLp.toLp q fun j : Fin n ↦ ((((j + 1 : ℕ) : ℝ) ^ (-b) : ℝ) : 𝕜) • x j‖ *
        ‖WithLp.toLp r fun k : Fin n ↦ ((k + 1 : ℕ) : ℝ) ^ (b - q.toReal⁻¹)‖ :=
  norm_le_mul_of_forall_norm_le_mul fun k ↦ by
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      norm_le_norm_toLp_smul_mul_rpow_of_antitone (𝕜 := 𝕜) x hx hq hb k

end PiLp
