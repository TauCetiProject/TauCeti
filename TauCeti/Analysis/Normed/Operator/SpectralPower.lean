/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup

/-!
# Geometric power bounds for real endomorphisms

A bound on the complex characteristic roots yields geometric control of powers in any
finite-dimensional real normed space.
-/

public section

open Module Polynomial
open scoped Matrix

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict bounds on the complex characteristic roots of a real endomorphism give a common
geometric bound for the action of its powers. -/
theorem exists_norm_pow_apply_le_of_aroots (f : End ℝ E) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : E), ‖(f ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let e := b.equivFun.toContinuousLinearEquiv
  let M := f.toMatrix b b
  have hM : ∀ z ∈ M.charpoly.aroots ℂ, ‖z‖ < r := by
    simpa only [M, LinearMap.charpoly_toMatrix] using hf
  obtain ⟨C, hC, hb⟩ := M.exists_norm_pow_mulVec_le_of_aroots hr hM
  let A := max 1 ‖e.toContinuousLinearMap‖
  let B := max 1 ‖e.symm.toContinuousLinearMap‖
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * C * A, mul_pos (mul_pos hB hC) hA, fun k x ↦ ?_⟩
  have hcoord : e ((f ^ k) x) = (M ^ k) *ᵥ e x := by
    dsimp only [M]
    rw [LinearMap.toMatrix_pow b f k]
    exact (LinearMap.toMatrix_mulVec_repr b b (f ^ k) x).symm
  have hnorm (y : E) : ‖e y‖ ≤ A * ‖y‖ :=
    (e.toContinuousLinearMap.le_opNorm y).trans (by gcongr; exact le_max_right _ _)
  calc
    ‖(f ^ k) x‖ = ‖e.symm (e ((f ^ k) x))‖ := by rw [e.symm_apply_apply]
    _ ≤ B * ‖e ((f ^ k) x)‖ :=
      (e.symm.toContinuousLinearMap.le_opNorm _).trans (by gcongr; exact le_max_right _ _)
    _ ≤ B * (C * r ^ k * (A * ‖x‖)) := by
      rw [hcoord]
      exact mul_le_mul_of_nonneg_left ((hb k (e x)).trans (by gcongr; exact hnorm x)) hB.le
    _ = _ := by ring

/-- If all the complex characteristic roots are expanding, the map is invertible and its inverse
powers decay geometrically: `‖f⁻ᵏ x‖ ≤ C rᵏ ‖x‖` for some `r < 1`. -/
theorem exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ (e : E ≃ₗ[ℝ] E), (e : End ℝ E) = f ∧ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ (k : ℕ) (x : E), ‖((e.symm : End ℝ E) ^ k) x‖ ≤ C * r ^ k * ‖x‖ := by
  have hdet : LinearMap.det f ≠ 0 := by
    intro hd
    have hc : LinearMap.det (f.baseChange ℂ) = 0 := by rw [det_baseChange, hd, map_zero]
    have hz : Module.End.HasEigenvalue (f.baseChange ℂ) 0 :=
      ((hasEigenvalue_zero_tfae (f.baseChange ℂ)).out 4 1).1 hc
    have hh := hf 0 (Module.End.hasEigenvalue_baseChange_iff f |>.1 hz)
    exact (not_lt_of_ge zero_le_one) (by simpa only [norm_zero] using hh)
  let e := f.equivOfDetNeZero hdet
  let eC := e.baseChange ℝ ℂ E E
  let g := GeneralLinearGroup.ofLinearEquiv eC
  have hcoe : (e : End ℝ E) = f := rfl
  have hforward : (g : _) = f.baseChange ℂ := by
    apply LinearMap.ext
    intro x
    simp only [g, eC, GeneralLinearGroup.coe_ofLinearEquiv]
    exact DFunLike.congr_fun (LinearEquiv.coe_baseChange ℝ ℂ E E e |>.trans
      (congrArg (LinearMap.baseChange ℂ) hcoe)) x
  have hinverse : (↑(g⁻¹) : _) = (e.symm : End ℝ E).baseChange ℂ := by
    apply LinearMap.ext
    intro x
    simp only [g, ← GeneralLinearGroup.ofLinearEquiv_inv, GeneralLinearGroup.coe_ofLinearEquiv, eC]
    exact DFunLike.congr_fun ((LinearEquiv.coe_baseChange ℝ ℂ E E e.symm) :
      ((e.symm.baseChange ℝ ℂ E E : _) : End ℂ (TensorProduct ℝ ℂ E)) = _) x
  have hroots : ∀ z ∈ (e.symm : End ℝ E).charpoly.aroots ℂ, ‖z‖ < 1 := by
    intro z hz
    have hzE := (Module.End.hasEigenvalue_baseChange_iff (e.symm : End ℝ E)).2 hz
    rw [← hinverse] at hzE
    by_cases hz0 : z = 0
    · simp [hz0]
    let zU := Units.mk0 z hz0
    have hi := (GeneralLinearGroup.hasEigenvalue_inv_iff g zU).1 hzE
    rw [hforward] at hi
    have hh := hf z⁻¹ ((Module.End.hasEigenvalue_baseChange_iff f).1 hi)
    rw [norm_inv] at hh
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).1 hh
  -- The finitely many inverse roots lie in a disc of radius `m < 1`.
  set m : NNReal := ((e.symm : End ℝ E).charpoly.aroots ℂ).toFinset.sup (‖·‖₊)
  have hm : m < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun z hz ↦ by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    exact hroots z (Multiset.mem_toFinset.1 hz)
  have hm' : (m : ℝ) < 1 := by exact_mod_cast hm
  have hr : ∀ z ∈ (e.symm : End ℝ E).charpoly.aroots ℂ, ‖z‖ < (1 + m) / 2 := fun z hz ↦ by
    have : ‖z‖₊ ≤ m := Finset.le_sup (f := (‖·‖₊)) (Multiset.mem_toFinset.2 hz)
    have : ‖z‖ ≤ m := by exact_mod_cast this
    linarith
  have hr0 : 0 < (1 + (m : ℝ)) / 2 := by positivity
  obtain ⟨C, hC, h⟩ := (e.symm : End ℝ E).exists_norm_pow_apply_le_of_aroots hr0 hr
  exact ⟨e, hcoe, C, (1 + m) / 2, hC, hr0, by linarith, h⟩

/-- If all the complex characteristic roots are expanding, the map is invertible and its inverse
powers are uniformly bounded. -/
theorem exists_equiv_norm_inv_pow_apply_le_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ (e : E ≃ₗ[ℝ] E), (e : End ℝ E) = f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : E), ‖((e.symm : End ℝ E) ^ k) x‖ ≤ C * ‖x‖ := by
  obtain ⟨e, he, C, r, hC, hr0, hr1, h⟩ :=
    f.exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots hf
  refine ⟨e, he, C, hC, fun k x ↦ (h k x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (pow_le_one₀ hr0.le hr1.le))
    (norm_nonneg x)

/-- **Uniform expansion of a power.** If all the complex characteristic roots of `f` are
expanding, then for every `c`, some positive power of `f` multiplies every norm by at least `c`. -/
theorem exists_mul_norm_le_norm_pow_apply_of_one_lt_aroots (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, 1 < ‖z‖) (c : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : E, c * ‖x‖ ≤ ‖(f ^ N) x‖ := by
  obtain ⟨e, rfl, C, r, hC, hr0, hr1, h⟩ :=
    f.exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots hf
  set c' := max c 1
  have hc' : 0 < c' := lt_max_of_lt_right one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (c' * C) by positivity) hr1
  refine ⟨n + 1, n.succ_pos, fun x ↦ ?_⟩
  have hle := h (n + 1) (((e : End ℝ E) ^ (n + 1)) x)
  have hinv : (⇑(e.symm : End ℝ E))^[n + 1] ((⇑(e : End ℝ E))^[n + 1] x) = x :=
    Function.LeftInverse.iterate (fun y ↦ e.symm_apply_apply y) (n + 1) x
  simp only [pow_apply_eq_iterate] at hle ⊢
  rw [hinv] at hle
  have hrn : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le n.le_succ
  have hCr : C * r ^ (n + 1) ≤ 1 / c' := by
    calc C * r ^ (n + 1) ≤ C * (1 / (c' * C)) := by gcongr; exact hrn.trans hn.le
      _ = 1 / c' := by field_simp
  have := norm_nonneg ((⇑(e : End ℝ E))^[n + 1] x)
  have hcx : c * ‖x‖ ≤ c' * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left c 1) (norm_nonneg x)
  have hx : ‖x‖ ≤ 1 / c' * ‖(⇑(e : End ℝ E))^[n + 1] x‖ :=
    hle.trans (mul_le_mul_of_nonneg_right hCr this)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc', mul_comm] at hx
  exact hcx.trans hx

end LinearMap
