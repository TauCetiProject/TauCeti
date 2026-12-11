/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Bivectors in dimension three

The exterior square of a three-dimensional real inner product space has dimension three
(`exteriorPower.finrank_eq_three_of_finrank_eq_three`). Each bivector is orthogonal to the
wedges containing the first vector of a suitable orthonormal basis
(`exteriorPower.exists_orthonormalBasis_inner_ιMulti_eq_zero`). In particular, each unit
bivector is the wedge of an orthonormal pair
(`exteriorPower.exists_orthonormal_ιMulti_two_of_finrank_eq_three`).

The least eigenvalue of a symmetric operator on bivectors is its least Rayleigh quotient
over orthonormal wedges (`LinearMap.IsSymmetric.isLeast_inner_ιMulti_eigenvalues`).
`CovariantDerivative.sectionalMin_eq_eigenvalues` uses this result for the curvature operator.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace exteriorPower

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The exterior square of a three-dimensional real inner product space has dimension three. -/
theorem finrank_eq_three_of_finrank_eq_three (hV : finrank ℝ V = 3) :
    finrank ℝ (⋀[ℝ]^2 V) = 3 := by
  simp [finrank_eq, hV]

/-- Each bivector is orthogonal to all wedges containing the first vector of some
orthonormal basis of the three-dimensional space. -/
theorem exists_orthonormalBasis_inner_ιMulti_eq_zero (hV : finrank ℝ V = 3) (z : ⋀[ℝ]^2 V) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, ∀ j, ⟪z, ιMulti ℝ 2 ![b 0, b j]⟫ = 0 := by
  obtain ⟨e, he₀, he⟩ := exists_ne_zero_apply_eq_zero_of_skew_of_odd_finrank
    (f := twoVectorContraction z) (inner_twoVectorContraction_apply_left _) (by rw [hV]; decide)
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fin_apply_zero_eq (n := 2) hV
    (show ‖‖e‖⁻¹ • e‖ = 1 by simpa using norm_smul_inv_norm (𝕜 := ℝ) he₀)
  have hker : twoVectorContraction z (b 0) = 0 := by simp [hb, he]
  refine ⟨b, fun j ↦ ?_⟩
  rw [← inner_twoVectorContraction_apply, hker, inner_zero_left]

/-- In dimension three every unit bivector is the wedge of two orthonormal vectors. -/
theorem exists_orthonormal_ιMulti_two_of_finrank_eq_three (hV : finrank ℝ V = 3)
    {z : ⋀[ℝ]^2 V} (hz : ‖z‖ = 1) :
    ∃ u v : V, Orthonormal ℝ ![u, v] ∧ ιMulti ℝ 2 ![u, v] = z := by
  obtain ⟨b, hperp⟩ := exists_orthonormalBasis_inner_ιMulti_eq_zero hV z
  let w := ![ιMulti ℝ 2 ![b 1, b 2], ιMulti ℝ 2 ![b 2, b 0], ιMulti ℝ 2 ![b 0, b 1]]
  have hw : Orthonormal ℝ w := by
    convert b.orthonormal.orthonormal_ιMulti_two_add_one_add_two using 1
    funext i
    -- The three indices rotate modulo three, so the sums reduce to the displayed entries.
    fin_cases i <;> rfl
  obtain ⟨B, hB⟩ := hw.exists_orthonormalBasis_coe_eq
    (by simp [finrank_eq_three_of_finrank_eq_three hV])
  have hwval₁ : w 1 = ιMulti ℝ 2 ![b 2, b 0] := (rfl)
  have hwval₂ : w 2 = ιMulti ℝ 2 ![b 0, b 1] := (rfl)
  have hw₁ : ⟪z, w 1⟫ = 0 := by
    rw [hwval₁, ιMulti_two_swap, inner_neg_right, hperp 2, neg_zero]
  have hw₂ : ⟪z, w 2⟫ = 0 := by
    rw [hwval₂, hperp 1]
  have hw₁' : ⟪w 1, z⟫ = 0 := (real_inner_comm _ _).trans hw₁
  have hw₂' : ⟪w 2, z⟫ = 0 := (real_inner_comm _ _).trans hw₂
  let a := ⟪w 0, z⟫
  have ha : a • w 0 = z := by
    simpa only [Fin.sum_univ_three, hB, hw₁', hw₂', zero_smul, add_zero] using B.sum_repr' z
  have haabs : |a| = 1 := by
    have h := congrArg norm ha
    rwa [norm_smul, Real.norm_eq_abs, hw.1 0, mul_one, hz] at h
  have hunit : ‖a • b 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, haabs, b.orthonormal.1, one_mul]
  refine ⟨a • b 1, b 2, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hunit]
    · simp [real_inner_smul_left, b.inner_eq_ite]
    · simp [inner_smul_right, b.inner_eq_ite]
    · simp
  · rw [ιMulti_two_smul_left]
    exact ha

end exteriorPower

namespace LinearMap.IsSymmetric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In dimension three the bottom eigenvalue of a symmetric map on bivectors is the least
Rayleigh quotient over wedges of orthonormal pairs. -/
theorem isLeast_inner_ιMulti_eigenvalues {A : Module.End ℝ (⋀[ℝ]^2 V)}
    (hA : A.IsSymmetric) (hV : finrank ℝ V = 3) :
    IsLeast {k | ∃ u v : V, Orthonormal ℝ ![u, v] ∧
      ⟪A (exteriorPower.ιMulti ℝ 2 ![u, v]), exteriorPower.ιMulti ℝ 2 ![u, v]⟫ = k}
        (hA.eigenvalues (exteriorPower.finrank_eq_three_of_finrank_eq_three hV) 2) := by
  have hn := exteriorPower.finrank_eq_three_of_finrank_eq_three hV
  constructor
  · obtain ⟨u, v, huv, h⟩ := exteriorPower.exists_orthonormal_ιMulti_two_of_finrank_eq_three
      hV ((hA.eigenvectorBasis hn).orthonormal.1 2)
    exact ⟨u, v, huv, h ▸ hA.inner_apply_eigenvectorBasis hn 2⟩
  · rintro k ⟨u, v, huv, rfl⟩
    have h := hA.le_re_inner_apply_self_of_mem_spanIndices hn (s := Set.univ)
      (fun i _ ↦ hA.eigenvalues_antitone hn (by omega : i ≤ (2 : Fin 3)))
      (x := exteriorPower.ιMulti ℝ 2 ![u, v]) (by simp)
    simpa only [RCLike.re_to_real, huv.norm_ιMulti, one_pow, mul_one] using h

end LinearMap.IsSymmetric

end
