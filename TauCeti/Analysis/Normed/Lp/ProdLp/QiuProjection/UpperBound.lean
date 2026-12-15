/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Norm
import TauCeti.Analysis.Normed.Lp.ProdLp.Exponent
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Upper bounds for Qiu's coordinate projection

Qiu's two-point projection has norm one when the two mixed exponents agree. For `q ≤ p`
its norm is at most `2 ^ (1 / q.toReal - 1 / p.toReal)`, including the infinite exponent.
In either order, the bound is `2 ^ |1 / p.toReal - 1 / q.toReal|`.
The diagonal estimate and the dimension factor control the upper growth of iterated
two-point mixed norms. Together with strict noncontractivity off the diagonal, the
diagonal estimate characterizes exactly when this projection is contractive.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*, J. Funct. Anal.
  263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 313–318.
-/

public section

open WithLp
open scoped ENNReal

namespace TauCeti

variable {p q : ℝ≥0∞} {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- At matching exponents, averaging one column is contractive. -/
private theorem norm_qiuProjection_apply_self_le
    (x : WithLp p (WithLp p (𝕜 × 𝕜) × WithLp p (𝕜 × 𝕜))) :
    ‖qiuProjection p p 𝕜 x‖ ≤ ‖x‖ := by
  let y := toLp p (toLp p (x.snd.fst, x.fst.snd), toLp p (x.fst.fst, x.snd.snd))
  have hy : ‖y‖ = ‖x‖ := by
    rcases p.dichotomy with rfl | hp
    · simp only [y, prod_norm_eq_sup, toLp_fst, toLp_snd]
      simp only [max_assoc, max_left_comm, max_comm]
    · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
      simp only [y, prod_norm_eq_add hp0, toLp_fst, toLp_snd, one_div]
      simp (disch := positivity) only [Real.rpow_inv_rpow]
      congr 1
      ring
  have heq : qiuProjection p p 𝕜 x = (1 / 2 : 𝕜) • (x + y) := by
    simp only [WithLp.ext_iff, Prod.ext_iff]
    constructor <;> constructor <;> simp [qiuProjection_apply, y, smul_eq_mul] <;> ring
  rw [heq, norm_smul, norm_div, norm_one, RCLike.norm_two]
  have := norm_add_le x y
  rw [hy] at this
  linarith

/-- The norm of Qiu's projection is one when the two exponents agree, including both
endpoints. -/
@[simp]
theorem norm_qiuProjection_self : ‖qiuProjection p p 𝕜‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa only [one_mul] using norm_qiuProjection_apply_self_le x
  · let x : WithLp p (WithLp p (𝕜 × 𝕜) × WithLp p (𝕜 × 𝕜)) :=
      toLp p (toLp p (0, 1), 0)
    have hx : ‖x‖ = 1 := by simp [x]
    have hTx : qiuProjection p p 𝕜 x = x := by
      simp [qiuProjection_apply, x]
    simpa only [hTx, hx, mul_one] using (qiuProjection p p 𝕜).le_opNorm x

/-- For `q ≤ p`, Qiu's projection costs at most the dimension factor for changing each
two-coordinate row from exponent `p` to exponent `q`. -/
theorem norm_qiuProjection_le_two_rpow (hqp : q ≤ p) :
    ‖qiuProjection p q 𝕜‖ ≤ 2 ^ (1 / q.toReal - 1 / p.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  let K : ℝ := 2 ^ (1 / q.toReal - 1 / p.toReal)
  have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  let z := toLp p (toLp p (ofLp x.fst), toLp p (ofLp x.snd))
  have hz : ‖z‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      (prod_mul_norm_le_mul_norm (x := z) (y := x) (c := 1) (d := 1)
        (by simpa only [z, one_mul, toLp_fst] using prod_norm_toLp_ofLp_le hq0 hqp x.fst)
        (by simpa only [z, one_mul, toLp_snd] using prod_norm_toLp_ofLp_le hq0 hqp x.snd))
  have hT : ‖qiuProjection p q 𝕜 x‖ ≤ K * ‖qiuProjection p p 𝕜 z‖ := by
    simpa only [one_mul] using
      (prod_mul_norm_le_mul_norm (x := qiuProjection p q 𝕜 x)
        (y := qiuProjection p p 𝕜 z) (c := 1) (d := K)
        (by simpa only [one_mul, qiuProjection_apply, z, toLp_fst, toLp_snd,
              ofLp_fst, ofLp_snd] using
            prod_norm_toLp_ofLp_le_two_rpow_mul_norm hq0 hqp
              (toLp p ((x.fst.fst + x.snd.fst) / 2, x.fst.snd)))
        (by simpa only [one_mul, qiuProjection_apply, z, toLp_fst, toLp_snd,
              ofLp_fst, ofLp_snd] using
            prod_norm_toLp_ofLp_le_two_rpow_mul_norm hq0 hqp
              (toLp p ((x.fst.fst + x.snd.fst) / 2, x.snd.snd))))
  exact hT.trans (mul_le_mul_of_nonneg_left
    ((norm_qiuProjection_apply_self_le z).trans hz) hK)

/-- In either order of the mixed exponents, the norm of Qiu's projection is bounded by
the distortion between the two-coordinate norms. The bound includes both endpoints. -/
theorem norm_qiuProjection_le_two_rpow_abs :
    ‖qiuProjection p q 𝕜‖ ≤ 2 ^ |1 / p.toReal - 1 / q.toReal| := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hinv {a b : ℝ≥0∞} [Fact (1 ≤ a)] (hab : a ≤ b) :
      1 / b.toReal ≤ 1 / a.toReal := by
    simpa only [one_div, ENNReal.toReal_inv] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr
        (zero_lt_one.trans_le (Fact.out : 1 ≤ a)).ne') (ENNReal.inv_le_inv.mpr hab)
  rcases le_total q p with hqp | hpq
  · rw [abs_of_nonpos (sub_nonpos.mpr (hinv hqp)), neg_sub]
    exact norm_qiuProjection_le_two_rpow hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr (hinv hpq))]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by norm_num) _)
    intro x
    let z := toLp q (ofLp x)
    have hz : ‖z‖ ≤ ‖x‖ := prod_norm_toLp_ofLp_le hp0 hpq x
    have hT : ‖qiuProjection p q 𝕜 x‖ ≤
        2 ^ (1 / p.toReal - 1 / q.toReal) * ‖qiuProjection q q 𝕜 z‖ := by
      simpa only [qiuProjection_apply, z, toLp_fst, toLp_snd, ofLp_fst, ofLp_snd] using
        prod_norm_toLp_ofLp_le_two_rpow_mul_norm hp0 hpq (qiuProjection q q 𝕜 z)
    exact hT.trans (mul_le_mul_of_nonneg_left
      ((norm_qiuProjection_apply_self_le z).trans hz) (Real.rpow_nonneg (by norm_num) _))

/-- Qiu's projection is contractive exactly on the diagonal of the mixed exponents. -/
@[simp]
theorem norm_qiuProjection_le_one_iff : ‖qiuProjection p q 𝕜‖ ≤ 1 ↔ p = q := by
  constructor
  · intro h
    by_contra hpq
    exact (one_lt_norm_qiuProjection (𝕜 := 𝕜) hpq).not_ge h
  · rintro rfl
    simp

/-- Qiu's projection has norm one exactly when the two exponents agree. -/
@[simp]
theorem norm_qiuProjection_eq_one_iff : ‖qiuProjection p q 𝕜‖ = 1 ↔ p = q := by
  constructor
  · intro h
    exact norm_qiuProjection_le_one_iff.mp h.le
  · rintro rfl
    simp

end TauCeti
