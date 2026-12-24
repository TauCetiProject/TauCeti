/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Conjugation by an invertible matrix is an inner automorphism of `𝔤𝔩ₙ`

A transvection `1 + c Eᵢⱼ` is the exponential of the nilpotent matrix `c Eᵢⱼ`, so conjugation by it
is the inner automorphism `exp (ad (c Eᵢⱼ))` of `𝔤𝔩ₙ(K)`. So conjugation by an elementary matrix,
that is, a product of transvections, lies in the group `Int 𝔤𝔩ₙ(K)` of inner automorphisms
(`TauCeti.intLieAlgebra`).

Over an algebraically closed field every invertible matrix is a scalar multiple of a matrix of
determinant one, and these are elementary, so conjugation by any invertible matrix is inner. This
can fail over other fields: conjugation by `g` depends only on the class of `g` in `PGLₙ(K)`, and
the classes of elementary matrices form the image of `SLₙ(K)`.

## Main results

* `Matrix.SpecialLinearGroup.exists_mem_intLieAlgebra_smul_eq`: conjugation by an elementary matrix
  is an inner automorphism of `𝔤𝔩ₙ(K)`, for a commutative `ℚ`-algebra `K`.
* `Matrix.GeneralLinearGroup.exists_mem_intLieAlgebra_smul_eq`: conjugation by any invertible matrix
  is an inner automorphism of `𝔤𝔩ₙ(K)`, for an algebraically closed field `K` of characteristic
  zero.
* `TauCeti.exists_mem_intLieAlgebra_sl_smul_eq_of_mem_intLieAlgebra`: an inner automorphism of
  `𝔤𝔩ₙ(K)` restricts to an inner automorphism of `𝔰𝔩ₙ(K)` in characteristic zero.
-/

public section

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Conjugation by an elementary matrix is an inner automorphism of `𝔤𝔩ₙ(K)`.** -/
theorem SpecialLinearGroup.exists_mem_intLieAlgebra_smul_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {g : SpecialLinearGroup n K} (hg : g ∈ elementary n K) :
    ∃ φ ∈ intLieAlgebra K (Matrix n n K), ∀ X : Matrix n n K,
      φ • X = (g : Matrix n n K) * X * ((g⁻¹ : SpecialLinearGroup n K) : Matrix n n K) := by
  rw [elementary_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨t, rfl⟩ := h
    have hsq : (single t.i t.j t.c : Matrix n n K) ^ 2 = 0 := by
      rw [sq, single_mul_single_of_ne _ _ _ _ t.hij.symm]
    have hsq' : (-single t.i t.j t.c : Matrix n n K) ^ 2 = 0 := by rw [neg_sq, hsq]
    have hexp {N : Matrix n n K} (hN : N ^ 2 = 0) : IsNilpotent.exp N = 1 + N := by
      rw [IsNilpotent.exp_eq_sum hN]
      simp [Finset.sum_range_succ]
    have hnil : IsNilpotent (single t.i t.j t.c : Matrix n n K) := ⟨2, hsq⟩
    refine ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra (single t.i t.j t.c)
      (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hnil), fun X ↦ ?_⟩
    rw [LinearMap.GeneralLinearGroup.ofLinearEquiv_smul, LieEquiv.coe_toLinearEquiv,
      expAd_apply_eq_exp_mul_exp_neg hnil, hexp hsq, hexp hsq', t.toSpecialLinearGroup_def,
      transvection_inv, transvection_coe, transvection_coe, single_neg]
  | one => exact ⟨1, one_mem _, fun X ↦ by simp⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨φ, hφ, hg⟩ := ihg
    obtain ⟨ψ, hψ, hh⟩ := ihh
    exact ⟨φ * ψ, mul_mem hφ hψ, fun X ↦ by
      simp only [mul_smul, hh, hg, _root_.mul_inv_rev, coe_mul, mul_assoc]⟩
  | inv g _ ih =>
    obtain ⟨φ, hφ, hg⟩ := ih
    refine ⟨φ⁻¹, inv_mem hφ, fun X ↦ ?_⟩
    rw [inv_smul_eq_iff, hg, inv_inv]
    calc X = ((g * g⁻¹ : SpecialLinearGroup n K) : Matrix n n K) * X *
          ((g * g⁻¹ : SpecialLinearGroup n K) : Matrix n n K) := by simp
      _ = _ := by simp only [coe_mul, mul_assoc]

/-- **Conjugation by an invertible matrix is an inner automorphism of `𝔤𝔩ₙ(K)`**, for an
algebraically closed field `K` of characteristic zero. -/
theorem GeneralLinearGroup.exists_mem_intLieAlgebra_smul_eq {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (g : GL n K) :
    ∃ φ ∈ intLieAlgebra K (Matrix n n K), ∀ X : Matrix n n K,
      φ • X = (g : Matrix n n K) * X * ((g⁻¹ : GL n K) : Matrix n n K) := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, one_mem _, fun X ↦ Subsingleton.elim _ _⟩
  -- Write `g = c • h` with `det h = 1`.
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g : Matrix n n K).det (Fintype.card_pos (α := n))
  have hdet : (g : Matrix n n K).det ≠ 0 := (g.isUnit.map detMonoidHom).ne_zero
  have hc0 : c ≠ 0 := fun h ↦ hdet (by rw [← hc, h, zero_pow Fintype.card_ne_zero])
  let h : SpecialLinearGroup n K := ⟨c⁻¹ • (g : Matrix n n K), by
    rw [det_smul, ← hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hc0)]⟩
  have hinv : ((h⁻¹ : SpecialLinearGroup n K) : Matrix n n K) =
      c • ((g⁻¹ : GL n K) : Matrix n n K) := by
    have h1 : (h : Matrix n n K) * (c • ((g⁻¹ : GL n K) : Matrix n n K)) = 1 := by
      simp [h, smul_smul, hc0]
    have h2 : ((h⁻¹ : SpecialLinearGroup n K) : Matrix n n K) * (h : Matrix n n K) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    exact left_inv_eq_right_inv h2 h1
  obtain ⟨φ, hφ, hφg⟩ := SpecialLinearGroup.exists_mem_intLieAlgebra_smul_eq (g := h)
    (SpecialLinearGroup.elementary_eq_top_of_field n K ▸ Subgroup.mem_top h)
  refine ⟨φ, hφ, fun X ↦ ?_⟩
  rw [hφg, hinv]
  simp [h, smul_smul, hc0]

end Matrix

namespace TauCeti

open _root_.LieAlgebra LinearMap.GeneralLinearGroup

/-- An inner automorphism of the full matrix Lie algebra restricts to an inner automorphism of
the trace-zero Lie algebra. In characteristic zero a scalar shift gives each adjoint generator
a trace-zero representative. -/
theorem exists_mem_intLieAlgebra_sl_smul_eq_of_mem_intLieAlgebra
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    [LieAlgebra ℚ (SpecialLinear.sl n K)]
    {g : LinearMap.GeneralLinearGroup K (Matrix n n K)}
    (hg : g ∈ intLieAlgebra K (Matrix n n K)) :
    ∃ φ ∈ intLieAlgebra K (SpecialLinear.sl n K), ∀ X : SpecialLinear.sl n K,
      (↑(φ • X) : Matrix n n K) = g • (X : Matrix n n K) := by
  induction hg using intLieAlgebra_induction with
  | expAd A hA =>
    -- Replace the generator by its trace-zero part, which has the same adjoint action.
    obtain ⟨Y, c, hY⟩ := exists_sl_add_smul_one_eq
      (fun _ ↦ IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) A
    have had : ad K (Matrix n n K) (Y : Matrix n n K) = ad K (Matrix n n K) A := by
      rw [← hY, TauCeti.LieAlgebra.ad_add_of_mem_center_right _
        (mem_center_matrix_iff.mpr ⟨c, rfl⟩)]
    have hY' : IsNilpotent (ad K (Matrix n n K) (Y : Matrix n n K)) := had ▸ hA
    have hsl := (SpecialLinear.sl n K).isNilpotent_ad_of_isNilpotent_ad hY'
    refine ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra Y hsl, fun X ↦ ?_⟩
    simp only [ofLinearEquiv_smul, LieEquiv.coe_toLinearEquiv, expAd_apply _ hA]
    rw [← had]
    simpa only [LieSubalgebra.coe_incl, expAd_apply _ hY'] using
      (SpecialLinear.sl n K).incl.map_expAd hsl.exists_pow_apply_eq_zero
        hY'.exists_pow_apply_eq_zero X
  | one => exact ⟨1, one_mem _, fun X ↦ by simp⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨φ, hφ, hφg⟩ := ihg
    obtain ⟨ψ, hψ, hψh⟩ := ihh
    exact ⟨φ * ψ, mul_mem hφ hψ, fun X ↦ by simp only [mul_smul, hφg, hψh]⟩
  | inv g _ ih =>
    obtain ⟨φ, hφ, hφg⟩ := ih
    refine ⟨φ⁻¹, inv_mem hφ, fun X ↦ ?_⟩
    rw [eq_inv_smul_iff, ← hφg, smul_inv_smul]

end TauCeti
