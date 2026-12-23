/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.Determinant
public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.Row

import Mathlib.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Polynomial.RightFactor

/-!
# Interpolation for the inverse right-factor gauge shift

Choose one point `z i` for each matrix index `i` and assume that each evaluation `A(z i)`
has a one-dimensional kernel. This holds in particular at simple determinant zeros.
Write `H i` for the evaluation images. For the shifted construction both `q` and all
chosen points are nonzero. The section `x - t⁻¹ y` has prescribed value `x` at infinity.
Its values at `q * z i` must lie in `H i`. The intersection of these hyperplanes vanishes
exactly when each value at infinity determines a unique section of this form.

In that case the sections are the columns and linear combinations of columns of a unique
gauge `I - t⁻¹ B`. The left kernel rows give the corresponding left linear
factor of `A`. With this factorization, the transport to the shifted system is given
by `Matrix.map_rescale_rightFactorGaugeRatFunc_mul_mul_inv`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q), §4 and Remark 4.14.
-/

public section

open Polynomial
open scoped Matrix
namespace Matrix
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

namespace GeneralLinearGroup

/-- Interpolation characterizes the conjugate of the diagonal matrix of the nodes. -/
theorem forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff
    (V : GL n K) (z : n → Kˣ) (B : Matrix n n K) :
    (∀ i x, (V.val *ᵥ (rightFactorGauge (z i) B *ᵥ x)) i = 0) ↔
      B = V⁻¹.val * diagonal (fun i => (z i : K)) * V.val := by
  simp only [rightFactorGauge_def, sub_mulVec, one_mulVec, smul_mulVec]
  rw [forall_comm]
  simp_rw [forall_mulVec_sub_inv_smul_apply_eq_zero_iff]
  rw [Matrix.mul_assoc, Units.eq_inv_mul_iff_mul_eq V, Matrix.ext_iff_mulVec]
  simp only [← mulVec_mulVec, funext_iff, mulVec_diagonal]

/-- The image at a node is the intersection of the row kernels for that node.
This includes repeated nodes and gives the full space away from all nodes. -/
theorem mem_range_rightFactorGauge_mulVec_iff (V : GL n K) (z : n → K) (u : Kˣ) (x : n → K) :
    x ∈ Set.range (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVec ↔
      ∀ i, z i = u → (V.val *ᵥ x) i = 0 := by
  let w := fun i => 1 - (u : K)⁻¹ * z i
  have he : x ∈ Set.range (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVec ↔
      V.val *ᵥ x ∈ LinearMap.range (diagonal w).mulVecLin := by
    have hc : rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val) =
        V⁻¹.val * diagonal w * V.val := by
      simpa [w] using rightFactorGauge_conj (u : K) V⁻¹ (diagonal z)
    rw [hc, LinearMap.mem_range]
    simp only [mulVecLin_apply]
    have hv := GeneralLinearGroup.inv_mulVec_mulVec_of_eq_mul_mul_inv V⁻¹
      (B := diagonal w) rfl
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨V.val *ᵥ y, (hv y).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨t, rfl⟩ := mulVec_surjective_iff_isUnit.mpr V.isUnit y
      exact ⟨t, mulVec_injective_iff_isUnit.mpr V.isUnit ((hv t).trans hy)⟩
  have hw (i : n) : w i = 0 ↔ z i = u := by
    dsimp [w]
    rw [ sub_eq_zero, eq_comm, inv_mul_eq_div,
      div_eq_one_iff_eq u.ne_zero]
  rw [he, range_diagonal, LinearMap.iSup_range_single_eq_iInf_ker_proj K (fun _ : n => K)
    isCompl_compl (Set.toFinite _)]
  simp [Submodule.mem_iInf, hw]

end GeneralLinearGroup

open GeneralLinearGroup

omit [DecidableEq n] in
/-- For corank-one evaluations, the obstruction to unique interpolation is exactly
the common image intersection. The interpolation nodes may be prescribed separately. -/
theorem existsUnique_sub_inv_smul_mem_range_iff (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, Module.finrank K (LinearMap.ker (A.map (eval (z i))).mulVecLin) = 1) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (u i : K)⁻¹ • y ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin) ↔
      ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥ := by
  obtain ⟨C, hC⟩ := exists_matrix_mem_range_eval_iff_of_finrank_ker_eq_one A z hz
  exact existsUnique_sub_inv_smul_mem_iff C u _ hC

/-- At corank-one evaluations with trivial image intersection the normalized gauge
interpolating the images at any prescribed nonzero nodes exists and is unique. -/
theorem existsUnique_rightFactorGauge_mulVec_mem_range (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, Module.finrank K (LinearMap.ker (A.map (eval (z i))).mulVecLin) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃! B : Matrix n n K, ∀ i x, rightFactorGauge (u i : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin := by
  obtain ⟨V, hC⟩ := exists_gl_mem_range_eval_iff_of_finrank_ker_eq_one A z hz h
  simp_rw [hC, forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff V u]
  exact existsUnique_eq

/-- Interpolation at the shifted points determines a left linear factor. -/
theorem exists_eq_charmatrix_mul_of_rightFactorGauge_mulVec_mem_range
    (A : Matrix n n K[X]) (z : n → Kˣ)
    (q : Kˣ)
    (hz : ∀ i, Module.finrank K (LinearMap.ker (A.map (eval (z i : K))).mulVecLin) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i : K))).mulVecLin = ⊥)
    (B : Matrix n n K)
    (hB : ∀ i x, rightFactorGauge ((q * z i : Kˣ) : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i : K))).mulVecLin) :
    ∃ M : Matrix n n K[X], A = charmatrix ((q : K)⁻¹ • B) * M := by
  obtain ⟨V, hC⟩ := exists_gl_mem_range_eval_iff_of_finrank_ker_eq_one A (fun i => (z i : K)) hz h
  simp_rw [hC, forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff V (fun i => q * z i)] at hB
  subst B
  have hs : V⁻¹.val * diagonal (fun i ↦ ((q * z i : Kˣ) : K)) * V.val =
      (q : K) • (V⁻¹.val * diagonal (fun i ↦ (z i : K)) * V.val) := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    simp only [Pi.smul_def, smul_eq_mul, Units.val_mul]
  rw [hs, inv_smul_smul₀ q.ne_zero, exists_charmatrix_conj_diagonal_mul_iff]
  intro i
  funext j
  rw [← dotProduct_single_one (V.val i ᵥ* _) j, ← dotProduct_mulVec]
  have he := (hC i _).mp ⟨Pi.single j 1, mulVecLin_apply _ _⟩
  rw [mulVec_apply, row_apply'] at he
  exact he

end Matrix
