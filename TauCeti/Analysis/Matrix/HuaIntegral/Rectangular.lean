/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.HuaIntegral.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Real.Pi.Bounds
import TauCeti.LinearAlgebra.Matrix.Gram.Completion

/-!
# Hua bounds for rectangular affine families

If `B` has independent columns, the parameters in `B * X + C` can have fewer rows
than the matrices in its image. The Hua bound is governed by the Gram determinant
of `B`, not a determinant in the larger ambient row space. The component of `C`
orthogonal to the columns of `B` improves the bound by adding its Gram matrix to
the constant positive definite part of the denominator.

This is the affine integration step in the Schur weight estimate of
`New.RealPlace.exists_majorant_volumeRatio_inv_pow` in [lsernau/grh-lean][schur-weight],
using Hua's integral bound (*Harmonic Analysis of Functions of Several Complex Variables*).

[schur-weight]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean
-/

public section

open MeasureTheory Fintype Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix.PosDef

/-- The Hua bound on the affine family `B * X + C`, integrated over the parameter matrix `X`.
The Jacobian is `‖det (Bᴴ * B)‖ ^ card κ`. The positive definiteness condition is on
`G` plus the Gram matrix of the component of `C` perpendicular to the columns of `B`. -/
theorem lintegral_norm_det_add_rectangular_affine_gram_inv_pow_le
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
    {B : Matrix ν ι ℂ} (hB : (Bᴴ * B).PosDef) (C : Matrix ν κ ℂ)
    {G : Matrix κ κ ℂ} {r : ℕ} (hr : card κ ≤ r) :
    let R := C - B * ((Bᴴ * B)⁻¹ * (Bᴴ * C))
    (G + Rᴴ * R).PosDef →
    (∫⁻ X : ι → κ → ℂ,
      ENNReal.ofReal (‖(G + (B * of X + C)ᴴ * (B * of X + C)).det‖⁻¹ ^ (r + card ι))) ≤
      ENNReal.ofReal ((π ^ card κ / (card κ).factorial) ^ card ι *
        (‖(Bᴴ * B).det‖⁻¹ ^ card κ * ‖(G + Rᴴ * R).det‖⁻¹ ^ r)) := by
  intro R hG'
  let D := (Bᴴ * B)⁻¹ * (Bᴴ * C)
  let G' := G + Rᴴ * R
  have hunit := (isUnit_iff_isUnit_det _).mp hB.isUnit
  let S := CFC.sqrt (Bᴴ * B)
  have hS : Sᴴ * S = Bᴴ * B := by
    have hself : Sᴴ = S := (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [hself]
    exact CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg
  have hdet : ‖(Bᴴ * B).det‖ = ‖S.det‖ ^ 2 := by
    rw [← hS, det_mul, det_conjTranspose, norm_mul, norm_star, sq]
  have hS₀ : S.det ≠ 0 := hB.isUnit_det_sqrt.ne_zero
  have hsplit (X : ι → κ → ℂ) :
      G + (B * of X + C)ᴴ * (B * of X + C) =
        G' + (S * of X + S * D)ᴴ * (S * of X + S * D) := by
    calc
      _ = G' + (of X + D)ᴴ * (Bᴴ * B) * (of X + D) := by
        rw [conjTranspose_mul_self_mul_add_eq_add_of_isUnit hunit, add_assoc]
        congr 1
        exact add_comm _ _
      _ = _ := by
        rw [← hS, ← Matrix.mul_add, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  simp_rw [hsplit]
  have h := TauCeti.lintegral_norm_det_add_conjTranspose_mul_inv_pow_le
    hS₀ (T := 1) (by simp) (S * D) hG' hr
  simpa only [Matrix.mul_one, det_one, norm_one, inv_one, one_pow, one_mul, hdet, inv_pow,
    pow_mul] using h

/-- The negative determinant power on a rectangular affine family is integrable over
its full parameter space at Hua's exponent. -/
theorem integrable_norm_det_add_rectangular_affine_gram_inv_pow
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
    {B : Matrix ν ι ℂ} (hB : (Bᴴ * B).PosDef) (C : Matrix ν κ ℂ)
    {G : Matrix κ κ ℂ} {r : ℕ} (hr : card κ ≤ r) :
    let R := C - B * ((Bᴴ * B)⁻¹ * (Bᴴ * C))
    (G + Rᴴ * R).PosDef →
    Integrable (fun X : ι → κ → ℂ ↦
      ‖(G + (B * of X + C)ᴴ * (B * of X + C)).det‖⁻¹ ^ (r + card ι)) := by
  intro R hG'
  have hcont : Continuous (fun X : ι → κ → ℂ ↦
      (G + (B * of X + C)ᴴ * (B * of X + C)).det) := by fun_prop
  have hm := hcont.measurable.norm.inv.pow_const (r + card ι)
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (.of_forall fun _ ↦ pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)).mp
    ((hB.lintegral_norm_det_add_rectangular_affine_gram_inv_pow_le C hr hG').trans_lt
      ENNReal.ofReal_lt_top).ne

/-- A bound independent of the translation in a rectangular affine family. With zero
or at least seven columns, Hua's factorial factor is at most one. -/
theorem lintegral_norm_det_add_rectangular_affine_gram_inv_pow_le_of_card_eq_zero_or_seven_le
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
    {G : Matrix κ κ ℂ} (hG : G.PosDef) {B : Matrix ν ι ℂ} (hB : (Bᴴ * B).PosDef)
    (C : Matrix ν κ ℂ) {r : ℕ} (hr : card κ ≤ r) (hκ : card κ = 0 ∨ 7 ≤ card κ) :
    (∫⁻ X : ι → κ → ℂ,
      ENNReal.ofReal (‖(G + (B * of X + C)ᴴ * (B * of X + C)).det‖⁻¹ ^ (r + card ι))) ≤
      ENNReal.ofReal (‖(Bᴴ * B).det‖⁻¹ ^ card κ * ‖G.det‖⁻¹ ^ r) := by
  let R := C - B * ((Bᴴ * B)⁻¹ * (Bᴴ * C))
  have hR := posSemidef_conjTranspose_mul_self R
  have hle : ‖G.det‖ ≤ ‖(G + Rᴴ * R).det‖ := by
    have h := hG.posSemidef.det_le_det_add hR
    rw [Complex.eq_coe_norm_of_nonneg hG.det_pos.le,
      Complex.eq_coe_norm_of_nonneg (hG.add_posSemidef hR).det_pos.le] at h
    exact (RCLike.ofReal_le_ofReal (K := ℂ)).mp h
  have hratio : π ^ card κ / ((card κ).factorial : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).2 (Real.pi_pow_le_factorial_of_eq_zero_or_seven_le hκ)
  have hfactor : (π ^ card κ / ((card κ).factorial : ℝ)) ^ card ι ≤ 1 :=
    pow_le_one₀ (by positivity) hratio
  have hInv := inv_anti₀ (norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp hG.isUnit).ne_zero) hle
  refine (hB.lintegral_norm_det_add_rectangular_affine_gram_inv_pow_le C hr
    (hG.add_posSemidef hR)).trans
    (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (by positivity) hfactor).trans ?_))
  gcongr ‖(Bᴴ * B).det‖⁻¹ ^ card κ * ?_ ^ r

end Matrix.PosDef
