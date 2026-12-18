/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Coefficients
import TauCeti.Analysis.Complex.Beltrami.Linear

/-!
# Normalized real-linear Beltrami maps

For `Complex.normSq a ≠ 1`, the map `z ↦ (z + a * conj z) / (1 + a)` is a continuous
real-linear equivalence fixing zero and one. Its complex and conjugate coefficients are
`1 / (1 + a)` and `a / (1 + a)`. Precomposing any real-linear map satisfying the scalar
Beltrami equation by its inverse gives complex multiplication by the original map's value
at one. This uses the native decomposition into complex and conjugate coefficients.

## References and provenance

The affine construction is informed by Wu Xiaobin's public Li-Zhong QC formalization,
copyright 2026 Wu Xiaobin, distributed under Apache-2.0. The proof here uses Tau Ceti's
native real-linear Beltrami map, independently of the source's quasiconformal interfaces.

* [Fixed original source](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)
  and [complete Apache-2.0 license](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LICENSE).
* [Public affine construction](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch01/S06_C1Quasiconformal.lean#L222)
  and [provenance](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/PROVENANCE_EXTENSION.md).
-/

public noncomputable section

open Complex
open scoped ComplexConjugate

namespace TauCeti.Beltrami

/-- The real-linear map `v ↦ (v + a * conj v) / (1 + a)`. -/
def normalizedLinearMap (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (1 + a)⁻¹ • linearMap a

@[simp]
theorem normalizedLinearMap_apply (a v : ℂ) :
    normalizedLinearMap a v = (v + a * conj v) / (1 + a) := by
  simp [normalizedLinearMap, div_eq_mul_inv, mul_comm]

/-- The normalized real-linear map has Wirtinger coefficients `1 / (1 + a)` and
`a / (1 + a)`. -/
theorem normalizedLinearMap_eq_wirtingerPartsCLM (a : ℂ) :
    normalizedLinearMap a = wirtingerPartsCLM (1 / (1 + a)) (a / (1 + a)) := by
  rw [normalizedLinearMap, linearMap_eq_wirtingerPartsCLM, ← wirtingerPartsCLM_smul]
  simp [div_eq_mul_inv, mul_comm]

@[simp]
theorem complexCoeff_normalizedLinearMap (a : ℂ) :
    (normalizedLinearMap a).toLinearMap.complexCoeff = 1 / (1 + a) := by
  rw [normalizedLinearMap_eq_wirtingerPartsCLM]
  exact LinearMap.complexCoeff_wirtingerPartsCLM _ _

@[simp]
theorem conjCoeff_normalizedLinearMap (a : ℂ) :
    (normalizedLinearMap a).toLinearMap.conjCoeff = a / (1 + a) := by
  rw [normalizedLinearMap_eq_wirtingerPartsCLM]
  exact LinearMap.conjCoeff_wirtingerPartsCLM _ _

/-- For `Complex.normSq a ≠ 1`, the normalized Beltrami map is a continuous real-linear
equivalence fixing zero and one. -/
def normalizedLinearEquiv (a : ℂ) (ha : Complex.normSq a ≠ 1) : ℂ ≃L[ℝ] ℂ :=
  (linearEquiv a ha).trans
    (((LinearEquiv.smulOfNeZero ℂ ℂ ((linearEquiv a ha) 1)⁻¹
      (inv_ne_zero ((linearEquiv a ha).map_eq_zero_iff.not.mpr one_ne_zero))).restrictScalars
      ℝ).toContinuousLinearEquiv)

-- Give the normalization simp rules precedence over expanding the quotient.
@[simp low]
theorem normalizedLinearEquiv_apply (a : ℂ) (ha : Complex.normSq a ≠ 1) (z : ℂ) :
    normalizedLinearEquiv a ha z = (z + a * conj z) / (1 + a) := by
  simp only [normalizedLinearEquiv, ContinuousLinearEquiv.trans_apply,
    linearEquiv_apply, map_one, mul_one, div_eq_mul_inv]
  exact mul_comm _ _

@[simp]
theorem normalizedLinearEquiv_toContinuousLinearMap (a : ℂ) (ha : Complex.normSq a ≠ 1) :
    (normalizedLinearEquiv a ha).toContinuousLinearMap = normalizedLinearMap a := by
  ext z
  simp

@[simp]
theorem normalizedLinearEquiv_apply_one (a : ℂ) (ha : Complex.normSq a ≠ 1) :
    normalizedLinearEquiv a ha 1 = 1 := by
  simp only [normalizedLinearEquiv, ContinuousLinearEquiv.trans_apply]
  exact inv_mul_cancel₀ ((linearEquiv a ha).map_eq_zero_iff.not.mpr one_ne_zero)

/-- The coefficients of the normalized real-linear map satisfy the constant Beltrami
equation. -/
theorem normalizedLinearMap_conjCoeff_eq (a : ℂ) :
    (normalizedLinearMap a).toLinearMap.conjCoeff =
      a * (normalizedLinearMap a).toLinearMap.complexCoeff := by
  simp [div_eq_mul_inv]

/-- A real-linear map whose conjugate coefficient is `a` times its complex coefficient
becomes multiplication by its value at one after precomposition by the inverse normalized
Beltrami map. -/
theorem _root_.ContinuousLinearMap.comp_normalizedBeltramiLinearEquiv_symm
    (L : ℂ →L[ℝ] ℂ) {a : ℂ} (ha : Complex.normSq a ≠ 1)
    (hL : L.toLinearMap.conjCoeff = a * L.toLinearMap.complexCoeff) :
    L.comp (normalizedLinearEquiv a ha).symm.toContinuousLinearMap =
      L 1 • ContinuousLinearMap.id ℝ ℂ := by
  have hfactor : L.toLinearMap =
      LinearMap.mul ℝ ℂ L.toLinearMap.complexCoeff * (linearMap a).toLinearMap := by
    rw [linearMap_eq_wirtingerPartsCLM, LinearMap.mul_mul_wirtingerPartsCLM_one]
    conv_lhs => rw [L.toLinearMap.eq_wirtingerPartsCLM]
    rw [hL, mul_comm a]
  have hvalue (v : ℂ) : L v = L.toLinearMap.complexCoeff * linearMap a v :=
    congrArg (fun A : ℂ →ₗ[ℝ] ℂ => A v) hfactor
  have hone : L 1 = L.toLinearMap.complexCoeff * (1 + a) := by
    simpa only [linearMap_apply, map_one, mul_one] using hvalue 1
  have hden : 1 + a ≠ 0 := by
    have h := (linearEquiv a ha).map_eq_zero_iff.not.mpr (one_ne_zero : (1 : ℂ) ≠ 0)
    simpa only [linearEquiv_apply, map_one, mul_one] using h
  have hnormalized (v : ℂ) : L v = L 1 * normalizedLinearEquiv a ha v := by
    rw [hone, normalizedLinearEquiv_apply, ← linearMap_apply, mul_assoc,
      mul_div_cancel₀ _ hden]
    exact hvalue v
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [hnormalized, ContinuousLinearEquiv.apply_symm_apply]

end TauCeti.Beltrami
