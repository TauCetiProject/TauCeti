/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Polynomial.Determinant
import TauCeti.LinearAlgebra.Matrix.Polynomial.RightFactor
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.FinrankOne

/-!
# Interpolation for the inverse right-factor gauge shift

For a polynomial matrix `A` and simple zeros `z i` of its determinant, let `H i` be the
image of `A(z i)`. The section `x - t⁻¹ y` has prescribed value `x` at infinity. Its values
at `q * z i` must lie in `H i`. The intersection of these hyperplanes vanishes exactly when
each value at infinity determines a unique section of this form.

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

omit [DecidableEq n] in
private theorem interpolation_iff (C : Matrix n n K) (z : n → Kˣ) (x y : n → K) :
    (∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔
      C *ᵥ y = fun i => (z i : K) * (C *ᵥ x) i := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero,
    eq_comm, inv_mul_eq_div, div_eq_iff (z i).ne_zero, mul_comm]

private theorem unique_iff (C : Matrix n n K) (z : n → Kˣ) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔ IsUnit C := by
  simp_rw [interpolation_iff]
  constructor
  · intro h
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hu := h (0 : n → K)
    simp only [mulVec_zero, Pi.zero_apply, mul_zero] at hu
    exact sub_eq_zero.mp (hu.unique (show C *ᵥ (x - y) = 0 by rw [mulVec_sub, he, sub_self])
      (show C *ᵥ 0 = 0 by rw [mulVec_zero]))
  · rintro ⟨V, rfl⟩ x
    refine ⟨V⁻¹.val *ᵥ (fun i => (z i : K) * (V.val *ᵥ x) i), ?_, ?_⟩
    · dsimp only
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    · intro y hy
      rw [← hy, mulVec_mulVec, Units.inv_mul, one_mulVec]

private theorem mulVec_conj (V : GL n K) (D : Matrix n n K) (y : n → K) :
    V.val *ᵥ ((V⁻¹.val * D * V.val) *ᵥ y) = D *ᵥ (V.val *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ V.val, Units.mul_inv, one_mulVec]

/-- Interpolation characterizes the conjugate of the diagonal matrix of the nodes. -/
theorem forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff
    (V : GL n K) (z : n → Kˣ) (B : Matrix n n K) :
    (∀ i x, (V.val *ᵥ (rightFactorGauge (z i) B *ᵥ x)) i = 0) ↔
      B = V⁻¹.val * diagonal (fun i => (z i : K)) * V.val := by
  simp only [rightFactorGauge_def, sub_mulVec, one_mulVec, smul_mulVec]
  rw [forall_comm]
  simp_rw [interpolation_iff]
  constructor
  · intro h
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have he := h (Pi.single i 1)
    rw [show (diagonal (fun i => (z i : K))) *ᵥ V.val *ᵥ Pi.single i 1 =
        V.val *ᵥ B *ᵥ Pi.single i 1
      from funext (fun j => (mulVec_diagonal _ _ j).trans (congrFun he j).symm),
      mulVec_mulVec, Units.inv_mul, one_mulVec]
  · rintro rfl x
    rw [mulVec_conj]
    exact funext (mulVec_diagonal _ _)

omit [DecidableEq n] in
/-- Interpolation for prescribed row kernels is unique for every value at infinity
exactly when the intersection of the kernels is trivial. -/
theorem existsUnique_sub_inv_smul_mem_iff (C : Matrix n n K) (z : n → Kˣ)
    (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (z i : K)⁻¹ • y ∈ H i) ↔
      ⨅ i, H i = ⊥ := by
  classical
  simp_rw [hH]
  rw [unique_iff, isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero C H hH]

/-- The image at a node is the intersection of the row kernels for that node.
This includes repeated nodes and gives the full space away from all nodes. -/
theorem mem_range_rightFactorGauge_mulVec_iff (V : GL n K) (z : n → K) (u : Kˣ) (x : n → K) :
    x ∈ Set.range (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVec ↔
      ∀ i, z i = u → (V.val *ᵥ x) i = 0 := by
  have he (y : n → K) (i : n) :
      (V.val *ᵥ rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val) *ᵥ y) i =
        (1 - (u : K)⁻¹ * z i) * (V.val *ᵥ y) i := by
    simp only [rightFactorGauge_def, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub,
      mulVec_smul, mulVec_conj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    ring
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [he, hi, inv_mul_cancel₀ u.ne_zero, sub_self, zero_mul]
  · intro h
    let b := fun i => (V.val *ᵥ x) i / (1 - (u : K)⁻¹ * z i)
    refine ⟨V⁻¹.val *ᵥ b, mulVec_injective_iff_isUnit.mpr V.isUnit ?_⟩
    funext i
    rw [he, mulVec_mulVec b, Units.mul_inv, one_mulVec]
    by_cases hz : 1 - (u : K)⁻¹ * z i = 0
    · have hzi : z i = u := by
        have h1 := (sub_eq_zero.mp hz).symm
        rwa [inv_mul_eq_div, div_eq_one_iff_eq u.ne_zero] at h1
      rw [hz, zero_mul, h i hzi]
    · exact mul_div_cancel₀ _ hz

private theorem image_rows (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1) :
    ∃ C : Matrix n n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (C *ᵥ x) i = 0 := by
  apply exists_matrix_mulVec_apply_eq_zero_iff_of_finrank_quotient_eq_one
  intro i
  rw [LinearMap.finrank_quotient_range_eq_finrank_ker]
  exact finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one (hz i)

/-- For simple determinant zeros, the obstruction to unique interpolation is exactly
the common image intersection. The interpolation nodes may be prescribed separately. -/
theorem existsUnique_sub_inv_smul_mem_range_iff (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (u i : K)⁻¹ • y ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin) ↔
      ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥ := by
  obtain ⟨C, hC⟩ := image_rows A z hz
  exact existsUnique_sub_inv_smul_mem_iff C u _ hC

private theorem image_frame (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃ V : GL n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (V.val *ᵥ x) i = 0 := by
  obtain ⟨C, hC⟩ := image_rows A z hz
  exact ⟨((isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero C _ hC).mpr h).unit, hC⟩

/-- At simple determinant zeros with trivial image intersection the normalized gauge
interpolating the images at any prescribed nonzero nodes exists and is unique. -/
theorem existsUnique_rightFactorGauge_mulVec_mem_range (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃! B : Matrix n n K, ∀ i x, rightFactorGauge (u i : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin := by
  obtain ⟨V, hC⟩ := image_frame A z hz h
  simp_rw [hC, forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff V u]
  exact existsUnique_eq

/-- Interpolation at the shifted simple zeros determines a left linear factor. -/
theorem exists_eq_charmatrix_mul_of_rightFactorGauge_mulVec_mem_range
    (A : Matrix n n K[X]) (z : n → Kˣ)
    (q : Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i : K) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i : K))).mulVecLin = ⊥)
    (B : Matrix n n K)
    (hB : ∀ i x, rightFactorGauge ((q * z i : Kˣ) : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i : K))).mulVecLin) :
    ∃ M : Matrix n n K[X], A = charmatrix ((q : K)⁻¹ • B) * M := by
  obtain ⟨V, hC⟩ := image_frame A (fun i => (z i : K)) hz h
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
  exact (hC i _).mp ⟨Pi.single j 1, rfl⟩

end Matrix
