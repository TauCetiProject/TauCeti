/-
Copyright (c) 2026 The Tau Ceti contributors, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.TranslationLength

import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree

/-!
# Length bounds for intersecting hyperbolic axes

For hyperbolic elements of a discrete torsion-free subgroup of `PSL(2, ℝ)` with distinct
intersecting axes, the product of the hyperbolic sines of the half-lengths and the sine of the
crossing angle is at least one. The angle is measured at the intersection using
`geodesicAngle`. Reversing an axis takes the supplement and leaves its sine unchanged.

The proof uses the conjugate-dilation representation of the two translations. In coordinates
centred at their crossing, the second axis is a rotation of the first. The commutator trace
formula gives a trace strictly below two. The absence of elliptic elements in the subgroup
then forces the trace to be at most minus two.

## Main declarations

* `one_le_sinh_half_translationLength_mul_sinh_half_translationLength_mul_sin`: the
  crossing-angle inequality.
* `two_mul_arsinh_inv_sinh_le_translationLength`: the lower bound in terms of an upper bound
  on the other translation length. The second translation length is positive, so this upper
  bound is positive as well.

## References

* The argument follows the intersecting-axis calculation in
  [CollarInequality.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/CollarInequality.lean#L517),
  and the elliptic exclusion in
  [TwoGeneratorFree.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Analysis/Complex/Fuchsian/TwoGeneratorFree.lean#L186).
  Both are distributed under Apache 2.0 and adapted there from
  [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib).
-/

public section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups commutatorElement

namespace TauCeti.UpperHalfPlane

private theorem two_le_abs_trace_of_mem (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) :
    2 ≤ |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| := by
  by_contra! h
  have hell : (mapGL ℝ A).IsElliptic := (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 h
  let z : ℍ := UpperHalfPlane.fixedPt (mapGL ℝ A) hell
  have hz : (A : PSL(2, ℝ)) • z = z := by
    rw [UpperHalfPlane.pslMk_smul, ← mapGL_smul]
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).2 rfl
  let a : Γ := ⟨(A : PSL(2, ℝ)), hA⟩
  have hfree := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have ha : a = 1 := isCancelSMul_iff_eq_one_of_smul_eq.mp hfree a z hz
  have hA1 : (A : PSL(2, ℝ)) = 1 := congrArg Subtype.val ha
  rw [QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one] at hA1
  rcases hA1 with rfl | rfl <;> norm_num [Matrix.trace_fin_two] at h

private theorem sin_sq_geodesicAngle_one_rotation (φ : ℝ) :
    Real.sin (geodesicAngle 1 ↑(rotation φ)) ^ 2 = Real.sin (2 * φ) ^ 2 := by
  have hcos : Real.cos (geodesicAngle 1 ↑(rotation φ)) = Real.cos (2 * φ) := by
    rw [geodesicAngle_comm, geodesicAngle_eq_abs_arg, Real.cos_abs, velocity_one,
      velocity_rotation_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
      mul_div_cancel_left₀ _ Complex.I_ne_zero]
    rw [show 2 * (φ : ℂ) * Complex.I = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_arg (Complex.exp_ne_zero _), Complex.exp_ofReal_mul_I_re,
      Complex.norm_exp_ofReal_mul_I, div_one]
  linarith [Real.sin_sq_add_cos_sq (geodesicAngle 1 ↑(rotation φ)),
    Real.sin_sq_add_cos_sq (2 * φ), congrArg (· ^ 2) hcos]

private theorem range_geodesicLine_mul_rotation_of_sin_two_mul_eq_zero (p : PSL(2, ℝ))
    {φ : ℝ} (hφ : Real.sin (2 * φ) = 0) :
    Set.range (geodesicLine (p * ↑(rotation φ))) = Set.range (geodesicLine p) := by
  rw [Real.sin_two_mul, mul_assoc, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero] at hφ
  rcases hφ with hs | hc
  · obtain h | h := Real.sin_eq_zero_iff_cos_eq.mp hs
    · rw [show rotation φ = 1 by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [coe_rotation, hs, h],
        QuotientGroup.mk_one, mul_one]
    · rw [show rotation φ = -1 by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [coe_rotation, hs, h],
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one, mul_one]
  · obtain h | h := Real.cos_eq_zero_iff_sin_eq.mp hc
    · rw [show rotation φ = rotation (Real.pi / 2) by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [coe_rotation, hc, h],
        pslMk_rotation_pi_div_two, range_geodesicLine_mul_pslS]
    · rw [show rotation φ = -rotation (Real.pi / 2) by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [coe_rotation, hc, h],
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, pslMk_rotation_pi_div_two,
        range_geodesicLine_mul_pslS]

private theorem trace_commutatorElement_dilation_rotation (s t φ : ℝ) :
    Matrix.trace (↑⁅dilation s, rotation φ * dilation t * (rotation φ)⁻¹⁆ :
      Matrix (Fin 2) (Fin 2) ℝ) =
      2 - 4 * (Real.sinh (s / 2) * Real.sinh (t / 2) * Real.sin (2 * φ)) ^ 2 := by
  rw [trace_commutatorElement_dilation, conj_dilation_apply_zero_one,
    conj_dilation_apply_one_zero, Real.sin_two_mul, Real.sinh_eq, Real.sinh_eq]
  simp only [coe_rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem conj_dilation_mul_dilation (p : PSL(2, ℝ)) (s t : ℝ) :
    (p * ↑(dilation t)) * ↑(dilation s) * (p * ↑(dilation t))⁻¹ =
      p * ↑(dilation s) * p⁻¹ := by
  have h : Commute (↑(dilation t) : PSL(2, ℝ)) ↑(dilation s) := by
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← dilation_add, ← dilation_add, add_comm t s]
  calc
    _ = p * ((↑(dilation t) : PSL(2, ℝ)) * ↑(dilation s) *
        (↑(dilation t) : PSL(2, ℝ))⁻¹) * p⁻¹ := by group
    _ = _ := by rw [h.eq]; group

private theorem two_le_abs_trace_crossing_commutator
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {g₁ g₂ p : PSL(2, ℝ)} {s₁ s₂ φ : ℝ} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : p * ↑(dilation s₁) * p⁻¹ = g₁)
    (h₂ : (p * ↑(rotation φ)) * ↑(dilation s₂) * (p * ↑(rotation φ))⁻¹ = g₂) :
    2 ≤ |2 - 4 * (Real.sinh (s₁ / 2) * Real.sinh (s₂ / 2) * Real.sin (2 * φ)) ^ 2| := by
  obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective p
  let X := rotation φ * dilation s₂ * (rotation φ)⁻¹
  have hA₁ : ((P * dilation s₁ * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = g₁ := by
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP] using h₁
  have hA₂ : ((P * X * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = g₂ := by
    rw [← h₂]
    simp only [X, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP]
    group
  have hmem : (↑(P * ⁅dilation s₁, X⁆ * P⁻¹) : PSL(2, ℝ)) ∈ Γ := by
    rw [conjugate_commutatorElement]
    change (QuotientGroup.mk' _ _) ∈ Γ
    rw [map_commutatorElement]
    change ⁅((P * dilation s₁ * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)),
      ((P * X * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ))⁆ ∈ Γ
    rw [hA₁, hA₂, commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg₁ hg₂) (Γ.inv_mem hg₁)) (Γ.inv_mem hg₂)
  have habs := two_le_abs_trace_of_mem Γ hmem
  rw [trace_mul_mul_inv] at habs
  dsimp only [X] at habs
  rw [trace_commutatorElement_dilation_rotation] at habs
  exact habs

/-- In a discrete torsion-free subgroup, the hyperbolic sines of the half-lengths of two
translations along distinct intersecting axes, multiplied by the sine of their crossing angle,
give a product at least one. The frames `p₁` and `p₂` identify the elements with nontrivial
dilations. The crossing occurs at parameters `t₁` and `t₂` of their axis parametrizations. -/
theorem one_le_sinh_half_translationLength_mul_sinh_half_translationLength_mul_sin
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {g₁ g₂ p₁ p₂ : PSL(2, ℝ)} {s₁ s₂ t₁ t₂ : ℝ}
    (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : g₁ = p₁ * ↑(dilation s₁) * p₁⁻¹)
    (h₂ : g₂ = p₂ * ↑(dilation s₂) * p₂⁻¹)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcross : geodesicLine p₁ t₁ = geodesicLine p₂ t₂)
    (hdistinct : Set.range (geodesicLine p₁) ≠ Set.range (geodesicLine p₂)) :
    1 ≤ Real.sinh (translationLength g₁ / 2) * Real.sinh (translationLength g₂ / 2) *
      Real.sin (geodesicAngle (p₁ * ↑(dilation t₁)) (p₂ * ↑(dilation t₂))) := by
  let q₁ : PSL(2, ℝ) := p₁ * ↑(dilation t₁)
  let q₂ : PSL(2, ℝ) := p₂ * ↑(dilation t₂)
  have hq₁ : q₁ * ↑(dilation s₁) * q₁⁻¹ = g₁ :=
    (conj_dilation_mul_dilation p₁ s₁ t₁).trans h₁.symm
  have hq₂ : q₂ * ↑(dilation s₂) * q₂⁻¹ = g₂ :=
    (conj_dilation_mul_dilation p₂ s₂ t₂).trans h₂.symm
  have hcross₀ : geodesicLine q₁ 0 = geodesicLine q₂ 0 := by
    simpa [q₁, q₂, geodesicLine_mul_dilation] using hcross
  have hfix : (q₁⁻¹ * q₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, ← geodesicLine_zero, ← hcross₀, geodesicLine_zero, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := exists_rotation_eq_of_smul_I_eq_I hfix
  have hq₂_eq : q₂ = q₁ * ↑(rotation φ) := by rw [← hφ]; group
  have hsin_ne : Real.sin (2 * φ) ≠ 0 := by
    intro hsin
    have h := range_geodesicLine_mul_rotation_of_sin_two_mul_eq_zero q₁ hsin
    rw [← hq₂_eq] at h
    exact hdistinct (by simpa [q₁, q₂] using h.symm)
  have hsin_sq : Real.sin (geodesicAngle q₁ q₂) ^ 2 = Real.sin (2 * φ) ^ 2 := by
    have hangle := geodesicAngle_mul q₁ 1 (↑(rotation φ))
      (by simp [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I])
    rw [hq₂_eq]
    simpa only [mul_one] using
      (congrArg (fun θ ↦ Real.sin θ ^ 2) hangle).trans (sin_sq_geodesicAngle_one_rotation φ)
  have habs := two_le_abs_trace_crossing_commutator hg₁ hg₂ hq₁ (by rwa [← hq₂_eq])
  rw [h₁, h₂, translationLength_conj_dilation, translationLength_conj_dilation]
  change 1 ≤ Real.sinh (|s₁| / 2) * Real.sinh (|s₂| / 2) * Real.sin (geodesicAngle q₁ q₂)
  have hsq : (Real.sinh (s₁ / 2) * Real.sinh (s₂ / 2) * Real.sin (2 * φ)) ^ 2 =
      (Real.sinh (|s₁| / 2) * Real.sinh (|s₂| / 2) * Real.sin (geodesicAngle q₁ q₂)) ^ 2 := by
    have abs_half (s : ℝ) : |s / 2| = |s| / 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    simp only [mul_pow, hsin_sq, ← abs_half, ← Real.abs_sinh, sq_abs]
  have hpos : 0 < (Real.sinh (s₁ / 2) * Real.sinh (s₂ / 2) * Real.sin (2 * φ)) ^ 2 := by
    exact sq_pos_of_ne_zero (mul_ne_zero
      (mul_ne_zero (by simpa using hs₁) (by simpa using hs₂)) hsin_ne)
  have hnonneg : 0 ≤ Real.sinh (|s₁| / 2) * Real.sinh (|s₂| / 2) *
      Real.sin (geodesicAngle q₁ q₂) :=
    mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (geodesicAngle_nonneg _ _) (geodesicAngle_le_pi _ _))
  have htrace := (le_abs.mp habs).resolve_left (by linarith)
  rw [hsq] at htrace
  exact (sq_le_sq₀ zero_le_one hnonneg).mp (by linarith)

/-- An upper bound `B` on the translation length along the second of two distinct
intersecting axes in a discrete torsion-free group gives the lower bound
`2 * arsinh (1 / sinh (B / 2))` on the first translation length. -/
theorem two_mul_arsinh_inv_sinh_le_translationLength
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {g₁ g₂ p₁ p₂ : PSL(2, ℝ)} {s₁ s₂ t₁ t₂ B : ℝ}
    (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : g₁ = p₁ * ↑(dilation s₁) * p₁⁻¹)
    (h₂ : g₂ = p₂ * ↑(dilation s₂) * p₂⁻¹)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcross : geodesicLine p₁ t₁ = geodesicLine p₂ t₂)
    (hdistinct : Set.range (geodesicLine p₁) ≠ Set.range (geodesicLine p₂))
    (hB : translationLength g₂ ≤ B) :
    2 * Real.arsinh (1 / Real.sinh (B / 2)) ≤ translationLength g₁ := by
  have h := one_le_sinh_half_translationLength_mul_sinh_half_translationLength_mul_sin
    hg₁ hg₂ h₁ h₂ hs₁ hs₂ hcross hdistinct
  have hlen₁ : 0 ≤ translationLength g₁ := by
    rw [h₁, translationLength_conj_dilation]
    exact abs_nonneg _
  have hlen₂ : 0 < translationLength g₂ := by
    rw [h₂, translationLength_conj_dilation]
    exact abs_pos.mpr hs₂
  have hBpos := Real.sinh_pos_iff.mpr (half_pos (hlen₂.trans_le hB))
  have hm : 0 ≤ Real.sinh (translationLength g₁ / 2) * Real.sinh (translationLength g₂ / 2) :=
    mul_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₁ (by norm_num)))
      (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₂.le (by norm_num)))
  have hmono : Real.sinh (translationLength g₂ / 2) ≤ Real.sinh (B / 2) :=
    Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hB (by norm_num))
  have hprod := h.trans ((mul_le_of_le_one_right hm (Real.sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left hmono
      (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₁ (by norm_num)))))
  have hhalf : Real.arsinh (1 / Real.sinh (B / 2)) ≤ translationLength g₁ / 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, div_le_iff₀ hBpos]
    simpa only [mul_comm] using hprod
  linarith

end TauCeti.UpperHalfPlane
