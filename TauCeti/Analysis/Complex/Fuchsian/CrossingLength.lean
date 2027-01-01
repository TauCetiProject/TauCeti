/-
Copyright (c) 2026 The Tau Ceti contributors, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length

import TauCeti.Analysis.Complex.Fuchsian.Elliptic.TorsionFree
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.RotatedDilation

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
* `two_mul_arsinh_one_div_sinh_le_translationLength`: the lower bound in terms of an upper bound
  on the other translation length. The second translation length is positive, so this upper
  bound is positive as well.

## References

* The argument follows the intersecting-axis calculation in
  [CollarInequality.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/CollarInequality.lean#L517),
  distributed under Apache 2.0 and adapted there from
  [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib).
-/

public section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups commutatorElement

namespace TauCeti.UpperHalfPlane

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
    rw [conjugate_commutatorElement, ← QuotientGroup.mk'_apply, map_commutatorElement]
    simp only [QuotientGroup.mk'_apply, hA₁, hA₂]
    exact Γ.commutator_le_self (Subgroup.commutator_mem_commutator hg₁ hg₂)
  have habs := Γ.two_le_abs_trace_of_mem_of_isMulTorsionFree hmem
  rw [trace_mul_mul_inv] at habs
  dsimp only [X] at habs
  rw [trace_commutatorElement_dilation_conj_rotation_dilation] at habs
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
    1 ≤ Real.sinh (translationLength ℍ g₁ / 2) * Real.sinh (translationLength ℍ g₂ / 2) *
      Real.sin (geodesicAngle (p₁ * ↑(dilation t₁)) (p₂ * ↑(dilation t₂))) := by
  set q₁ : PSL(2, ℝ) := p₁ * ↑(dilation t₁)
  set q₂ : PSL(2, ℝ) := p₂ * ↑(dilation t₂)
  have hq₁ : q₁ * ↑(dilation s₁) * q₁⁻¹ = g₁ :=
    (conj_mul_dilation_dilation p₁ s₁ t₁).trans h₁.symm
  have hq₂ : q₂ * ↑(dilation s₂) * q₂⁻¹ = g₂ :=
    (conj_mul_dilation_dilation p₂ s₂ t₂).trans h₂.symm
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
  simp only [h₁, h₂, translationLength_conj, translationLength_dilation]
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
theorem two_mul_arsinh_one_div_sinh_le_translationLength
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    {g₁ g₂ p₁ p₂ : PSL(2, ℝ)} {s₁ s₂ t₁ t₂ B : ℝ}
    (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : g₁ = p₁ * ↑(dilation s₁) * p₁⁻¹)
    (h₂ : g₂ = p₂ * ↑(dilation s₂) * p₂⁻¹)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hcross : geodesicLine p₁ t₁ = geodesicLine p₂ t₂)
    (hdistinct : Set.range (geodesicLine p₁) ≠ Set.range (geodesicLine p₂))
    (hB : translationLength ℍ g₂ ≤ B) :
    2 * Real.arsinh (1 / Real.sinh (B / 2)) ≤ translationLength ℍ g₁ := by
  have h := one_le_sinh_half_translationLength_mul_sinh_half_translationLength_mul_sin
    hg₁ hg₂ h₁ h₂ hs₁ hs₂ hcross hdistinct
  have hlen₁ := translationLength_nonneg ℍ g₁
  have hlen₂ : 0 < translationLength ℍ g₂ := by
    rw [h₂, translationLength_conj, translationLength_dilation]
    exact abs_pos.mpr hs₂
  have hBpos := Real.sinh_pos_iff.mpr (half_pos (hlen₂.trans_le hB))
  have hm : 0 ≤ Real.sinh (translationLength ℍ g₁ / 2) * Real.sinh (translationLength ℍ g₂ / 2) :=
    mul_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₁ (by norm_num)))
      (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₂.le (by norm_num)))
  have hmono : Real.sinh (translationLength ℍ g₂ / 2) ≤ Real.sinh (B / 2) :=
    Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hB (by norm_num))
  have hprod := h.trans ((mul_le_of_le_one_right hm (Real.sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left hmono
      (Real.sinh_nonneg_iff.mpr (div_nonneg hlen₁ (by norm_num)))))
  have hhalf : Real.arsinh (1 / Real.sinh (B / 2)) ≤ translationLength ℍ g₁ / 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, div_le_iff₀ hBpos]
    simpa only [mul_comm] using hprod
  linarith

end TauCeti.UpperHalfPlane
