/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Nonnegative real tests for Qiu's projection

The operator norm of Qiu's two-point coordinate projection is the same over the real
and complex scalar fields. Moreover, a proposed bound can be checked using only four
nonnegative real entries. All normed mixed exponents, including the endpoints, are allowed.

Taking the modulus of each entry preserves the input mixed norm and can only increase
the output mixed norm. Consequently, scalar phases cannot improve the norm ratio. This
reduces the computation of the mixed-norm obstruction to a real optimization problem.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 313–318.
-/

public section

open WithLp
open scoped ENNReal

namespace TauCeti

variable {p q : ℝ≥0∞} {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Replacing the four entries by their moduli can only increase the output mixed norm
of Qiu's projection. The comparison on the right is entirely over the real scalars. -/
theorem norm_qiuProjection_le_norm_nonneg
    {x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))} :
    ‖qiuProjection p q 𝕜 x‖ ≤
      ‖qiuProjection p q ℝ (toLp p
        (toLp q (‖x.fst.fst‖, ‖x.fst.snd‖), toLp q (‖x.snd.fst‖, ‖x.snd.snd‖)))‖ := by
  have havg : ‖(x.fst.fst + x.snd.fst) / 2‖ ≤
      ‖(‖x.fst.fst‖ + ‖x.snd.fst‖) / 2‖ := by
    simpa only [norm_div, RCLike.norm_two, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖x.fst.fst‖ + ‖x.snd.fst‖),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        div_le_div_of_nonneg_right (norm_add_le x.fst.fst x.snd.fst) (by norm_num : (0 : ℝ) ≤ 2)
  have hfst := prod_mul_norm_le_mul_norm (p := q) (c := (1 : ℝ)) (d := 1)
    (x := (qiuProjection p q 𝕜 x).fst)
    (y := toLp q ((‖x.fst.fst‖ + ‖x.snd.fst‖) / 2, ‖x.fst.snd‖))
    (by simpa using havg) (by simp)
  have hsnd := prod_mul_norm_le_mul_norm (p := q) (c := (1 : ℝ)) (d := 1)
    (x := (qiuProjection p q 𝕜 x).snd)
    (y := toLp q ((‖x.fst.fst‖ + ‖x.snd.fst‖) / 2, ‖x.snd.snd‖))
    (by simpa using havg) (by simp)
  simpa only [one_mul, qiuProjection_apply, toLp_fst, toLp_snd] using
      prod_mul_norm_le_mul_norm (p := p) (c := (1 : ℝ)) (d := 1)
        (x := qiuProjection p q 𝕜 x)
        (y := toLp p
          (toLp q ((‖x.fst.fst‖ + ‖x.snd.fst‖) / 2, ‖x.fst.snd‖),
            toLp q ((‖x.fst.fst‖ + ‖x.snd.fst‖) / 2, ‖x.snd.snd‖)))
        hfst hsnd

/-- Over either scalar field, the norm of Qiu's projection is bounded by the same real
constant if and only if the bound holds on nonnegative real four-entry tests. -/
theorem norm_qiuProjection_le_iff {C : ℝ} :
    ‖qiuProjection p q 𝕜‖ ≤ C ↔
      ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        ‖qiuProjection p q ℝ (toLp p (toLp q (a, b), toLp q (c, d)))‖ ≤
          C * ‖toLp p (toLp q (a, b), toLp q (c, d))‖ := by
  let e₀ : ℝ →ₗᵢ[ℝ] 𝕜 := RCLike.ofRealLI
  let e₁ := e₀.withLpProdMap q e₀
  let e := e₁.withLpProdMap p e₁
  have he (x : WithLp p (WithLp q (ℝ × ℝ) × WithLp q (ℝ × ℝ))) :
      qiuProjection p q 𝕜 (e x) = e (qiuProjection p q ℝ x) := by
    simp [e, e₁, e₀, qiuProjection_apply,
      RCLike.ofRealLI_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_ofNat]
  constructor
  · intro h a b c d _ _ _ _
    have ht := (qiuProjection p q 𝕜).le_of_opNorm_le h
      (e (toLp p (toLp q (a, b), toLp q (c, d))))
    simpa only [he, e.norm_map] using ht
  · intro h
    have hC : 0 ≤ C := by
      have ht := h 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl
      norm_num [qiuProjection_apply] at ht
      exact zero_le_one.trans ht
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
    let y := toLp p
      (toLp q (‖x.fst.fst‖, ‖x.fst.snd‖), toLp q (‖x.snd.fst‖, ‖x.snd.snd‖))
    have hfst := prod_mul_norm_le_mul_norm (p := q) (c := C) (d := C)
      (x := y.fst) (y := x.fst) (by simp [y]) (by simp [y])
    have hsnd := prod_mul_norm_le_mul_norm (p := q) (c := C) (d := C)
      (x := y.snd) (y := x.snd) (by simp [y]) (by simp [y])
    exact (norm_qiuProjection_le_norm_nonneg (x := x)).trans
      ((h _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)).trans
        (prod_mul_norm_le_mul_norm hfst hsnd))

/-- The operator norm of Qiu's projection over ℝ or ℂ equals its real operator norm,
including when either mixed exponent is an endpoint. -/
theorem norm_qiuProjection_eq_real : ‖qiuProjection p q 𝕜‖ = ‖qiuProjection p q ℝ‖ := by
  apply le_antisymm
  · rw [norm_qiuProjection_le_iff]
    intro a b c d _ _ _ _
    exact (qiuProjection p q ℝ).le_opNorm _
  · rw [norm_qiuProjection_le_iff]
    exact (norm_qiuProjection_le_iff (𝕜 := 𝕜)).mp le_rfl

end TauCeti
