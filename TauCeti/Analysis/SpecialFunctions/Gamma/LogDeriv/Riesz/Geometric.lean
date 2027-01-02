/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz

/-!
# Geometric differences of the Riesz gamma correction

The poles at `−(a + d n)` contribute with a fixed sign to the negative
second difference on a geometric progression. Its size decreases when the
progression moves to the right. This controls signed combinations of
translates in the prime gap problem.
-/

public section

open Real Set

namespace TauCeti

/-- Negative geometric second difference of the real part of a gamma correction. -/
@[expose] noncomputable def rieszGammaDrop (a d r y : ℝ) : ℝ :=
  let G := rieszGammaCorrection a d
  (1 + r) * (G (y * r)).re - (G (y * r * r)).re - r * (G y).re

namespace RieszGammaDrop

private theorem series {a d y : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : 1 ≤ y) :
    HasSum (fun n : ℕ ↦
      let p := a + d * n;
      -(y ^ (-p)) / (p * (p + 1))) (rieszGammaCorrection a d y).re := by
  rw [rieszGammaCorrection_def]
  refine (Complex.hasSum_re (summable_rieszGammaCorrection ha hd hy).hasSum).congr_fun
    fun n ↦ ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (zero_le_one.trans hy),
    ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private noncomputable def term (r y p : ℝ) : ℝ :=
  y ^ (-p) * ((1 - r ^ (-p)) * (r - r ^ (-p)) / (p * (p + 1)))

private theorem expansion {a d r y : ℝ} (ha : 0 < a) (hd : 0 < d) (hr : 1 ≤ r) (hy : 1 ≤ y) :
    HasSum (fun n : ℕ ↦ term r y (a + d * n)) (rieszGammaDrop a d r y) := by
  have hyr := one_le_mul_of_one_le_of_one_le hy hr
  refine ((((series ha hd hyr).mul_left (1 + r)).sub
    (series ha hd (one_le_mul_of_one_le_of_one_le hyr hr))).sub
      ((series ha hd hy).mul_left r)).congr_fun fun n ↦ ?_
  simp only [term, mul_rpow (zero_le_one.trans hyr) (zero_le_one.trans hr),
    mul_rpow (zero_le_one.trans hy) (zero_le_one.trans hr)]
  ring

/-- At any two arguments on the ray the gamma loss has a fixed sign
and can only decrease as the argument increases. -/
theorem mem_Icc {a d r x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hr : 1 ≤ r)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    rieszGammaDrop a d r y ∈ Set.Icc 0 (rieszGammaDrop a d r x) := by
  have hf (p : ℝ) (hp : 0 < p) :
      0 ≤ (1 - r ^ (-p)) * (r - r ^ (-p)) / (p * (p + 1)) := by
    have hu := rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hp.le)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hu.trans hr)))
      (by positivity)
  have hs := expansion ha hd hr hx
  have ht := expansion ha hd hr (hx.trans hxy)
  rw [← ht.tsum_eq, ← hs.tsum_eq]
  refine ⟨tsum_nonneg fun n ↦ ?_, ht.summable.tsum_le_tsum (fun n ↦ ?_) hs.summable⟩
  · exact mul_nonneg (rpow_nonneg ((zero_le_one.trans hx).trans hxy) _) (hf _ (by positivity))
  · exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (neg_nonpos.mpr (by positivity)))
      (hf _ (by positivity))

end RieszGammaDrop

end TauCeti
