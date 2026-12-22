/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-!
# Limits and endpoint corrections for the even Hurwitz theta kernels

Mathlib subtracts different terms from the even Hurwitz theta kernel on `(0, 1)` and `(1, ∞)`
to obtain a kernel whose Mellin integral converges at every parameter. These formulas make the
corrections explicit so they can be evaluated in weighted sums of residue-class kernels.
For a nonzero residue class `a`, `HurwitzZeta.tendsto_cosKernel_nhdsGT_zero` gives
`cosKernel a t → 0` as `t → 0+`, by the functional equation and exponential decay.

The kernel limit is adapted from B. Braams, `lean-DLMF`, `DLMF/Theta/Integrals.lean`
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Set Filter Topology Asymptotics

namespace HurwitzZeta

/-- The even Hurwitz functional-equation pair has weight `1 / 2` for every residue class. -/
@[simp] theorem hurwitzEvenFEPair_k (a : UnitAddCircle) :
    (hurwitzEvenFEPair a).k = 1 / 2 := rfl

/-- For `1 < Re s`, the point `s / 2` lies to the right of the weight `k = 1 / 2` of the even
Hurwitz functional-equation pair. -/
theorem hurwitzEvenFEPair_k_lt_re (a : UnitAddCircle) {s : ℂ} (hs : 1 < s.re) :
    (hurwitzEvenFEPair a).k < (s / 2).re := by
  rw [hurwitzEvenFEPair_k, Complex.div_ofNat_re]
  exact div_lt_div_of_pos_right hs zero_lt_two

/-- Below `1`, the modified even Hurwitz kernel subtracts `x ^ (-1 / 2)` independently of the
residue class. -/
theorem hurwitzEvenFEPair_f_modif_of_mem_Ioo (a : UnitAddCircle) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (hurwitzEvenFEPair a).f_modif x = (evenKernel a x : ℂ) - (x ^ (-(1 / 2) : ℝ) : ℝ) := by
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr hx.2.le),
    indicator_of_mem hx, zero_add, hurwitzEvenFEPair, Function.comp_apply, one_mul, smul_eq_mul,
    mul_one]

/-- Above `1`, the modified even Hurwitz kernel subtracts the constant term, which is `1` for the
zero residue class and `0` otherwise. -/
theorem hurwitzEvenFEPair_f_modif_of_one_lt (a : UnitAddCircle) {x : ℝ} (hx : 1 < x) :
    (hurwitzEvenFEPair a).f_modif x = (evenKernel a x : ℂ) - (if a = 0 then 1 else 0) := by
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_notMem (notMem_Ioo_of_ge hx.le), add_zero, hurwitzEvenFEPair, Function.comp_apply]

/-- For a nonzero residue class `a`, the cosine Hurwitz kernel tends to `0` as `t → 0+`. -/
theorem tendsto_cosKernel_nhdsGT_zero {a : UnitAddCircle} (ha : a ≠ 0) :
    Tendsto (cosKernel a) (𝓝[>] 0) (𝓝 0) := by
  -- The functional equation expresses the kernel through the exponentially decaying even kernel.
  obtain ⟨p, hp, h⟩ := isBigO_atTop_evenKernel_sub a
  simp only [ha, ite_false, sub_zero] at h
  have hH : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * evenKernel a u) atTop (𝓝 0) :=
    ((isBigO_refl (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) atTop).mul h).trans_tendsto
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hp)
  refine (hH.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [Function.comp_apply, evenKernel_functional_equation, ← mul_assoc,
    mul_one_div_cancel (Real.rpow_pos_of_pos (inv_pos.mpr ht') _).ne', one_mul]
  simp only [one_div, inv_inv]

end HurwitzZeta
