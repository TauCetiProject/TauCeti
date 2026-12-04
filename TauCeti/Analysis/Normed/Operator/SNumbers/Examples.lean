/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Examples of operator norms on finite `ℓᵖ` spaces

`ContinuousLinearMap.norm_id_lp` computes the norm of the coordinate identity between
finite `PiLp` spaces. The upper bound uses `PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm`;
the constant vector gives the lower bound.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

/-- The coordinate identity from finite-dimensional `ℓ^q` to `ℓ^p`, for `1 ≤ p ≤ q`, has
operator norm `(Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal)` when the index
type is nonempty. The reciprocal is zero for exponent `∞`. -/
theorem norm_id_lp {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap‖ =
      (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f := ((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
    (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap
  have hf (x : PiLp q (fun _ : ι ↦ 𝕜)) : f x = WithLp.toLp p (WithLp.ofLp x) := by
    simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv]
  have hupper : ‖f‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) :=
    f.opNorm_le_bound (Real.rpow_nonneg hcard.le _) fun x ↦ by
      rw [hf]
      exact x.norm_toLp_ofLp_le_card_rpow_mul_norm
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq (fun i ↦ norm_nonneg (x i))
  have hone (r : ℝ≥0∞) [Fact (1 ≤ r)] :
      ‖WithLp.toLp r (Function.const ι (1 : 𝕜))‖ =
        (Fintype.card ι : ℝ) ^ (1 / r.toReal) := by
    simpa only [NNReal.coe_rpow, NNReal.coe_natCast, ENNReal.toReal_div, ENNReal.toReal_one,
      norm_one, mul_one] using PiLp.norm_toLp_const' (p := r) (ι := ι) (1 : 𝕜)
  have hlower : (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) ≤ ‖f‖ := by
    let u : ι → 𝕜 := Function.const ι 1
    have h : ‖f (WithLp.toLp q u)‖ ≤ ‖f‖ * ‖WithLp.toLp q u‖ := f.le_opNorm (WithLp.toLp q u)
    rw [hf, WithLp.ofLp_toLp, hone p, hone q] at h
    rw [Real.rpow_sub hcard]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hcard _)).2 h
  exact le_antisymm hupper hlower

end ContinuousLinearMap
