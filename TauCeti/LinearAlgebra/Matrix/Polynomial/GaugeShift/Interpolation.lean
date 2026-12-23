/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.Interpolation

public import TauCeti.LinearAlgebra.Matrix.Polynomial.LeftFactor
import TauCeti.LinearAlgebra.Matrix.Range
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Interpolation for the inverse right-factor gauge shift

To construct the gauge, choose one point `z i` for each matrix index `i` and assume that
each evaluation `A(z i)`
has a one-dimensional kernel. This holds in particular at simple determinant zeros.
Write `H i` for the evaluation images. For the shifted construction both `q` and all
chosen points are nonzero. The section `x - t⁻¹ y` has prescribed value `x` at infinity.
Its values at `q * z i` must lie in `H i`. The intersection of these hyperplanes vanishes
exactly when each value at infinity determines a unique section of this form.

In that case the sections are the columns and linear combinations of columns of a unique
gauge `I - t⁻¹ B`.

Once a gauge is given, factorization needs only the trivial intersection and the
image conditions. The nodes can be indexed by any type and the images can have any
codimension. Even zero values of the nodes or multiplier are allowed in this algebraic
step. The constant remainder of left division has every column in every image, so it
vanishes. With this factorization, the transport to the shifted system is given
by `Matrix.map_rescale_rightFactorGaugeRatFunc_mul_mul_inv`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q), §4 and Remark 4.14.
-/

public section

open Polynomial TauCeti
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
theorem mem_range_mulVecLin_rightFactorGauge_conj_diagonal_iff
    (V : GL n K) (z : n → K) (u : Kˣ) (x : n → K) :
    x ∈ LinearMap.range (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVecLin ↔
      ∀ i, z i = u → (V.val *ᵥ x) i = 0 := by
  let w := fun i => 1 - (u : K)⁻¹ * z i
  have he : x ∈ LinearMap.range
      (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVecLin ↔
      V.val *ᵥ x ∈ LinearMap.range (diagonal w).mulVecLin := by
    have hc : rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val) =
        V⁻¹.val * diagonal w * V.val := by
      simpa [w] using rightFactorGauge_conj (u : K) V⁻¹ (diagonal z)
    rw [hc, mem_range_mulVecLin_conj_iff]
  have hw (i : n) : w i = 0 ↔ z i = u := by
    dsimp [w]
    rw [ sub_eq_zero, eq_comm, inv_mul_eq_div,
      div_eq_one_iff_eq u.ne_zero]
  rw [he, range_diagonal, LinearMap.iSup_range_single_eq_iInf_ker_proj K (fun _ : n => K)
    isCompl_compl (Set.toFinite _)]
  simp [Submodule.mem_iInf, hw]

end GeneralLinearGroup

open GeneralLinearGroup

/-- Hyperplanes with trivial intersection determine a unique normalized gauge at
any prescribed nonzero nodes, including repeated nodes. -/
theorem _root_.TauCeti.existsUnique_rightFactorGauge_mulVec_mem
    (H : n → Submodule K (n → K)) (u : n → Kˣ)
    (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1) (h : ⨅ i, H i = ⊥) :
    ∃! B : Matrix n n K, ∀ i x, rightFactorGauge (u i : K) B *ᵥ x ∈ H i := by
  obtain ⟨V, hC⟩ := exists_gl_mem_iff_of_finrank_quotient_eq_one H hH h
  simp_rw [hC, forall_mulVec_rightFactorGauge_mulVec_apply_eq_zero_iff V u]
  exact existsUnique_eq

/-- Interpolation at the shifted points determines a left linear factor. At a zero
shifted point the gauge evaluates to the identity, forcing the image to be full. -/
theorem exists_eq_charmatrix_mul_of_rightFactorGauge_mulVec_mem_range {ι : Type*}
    (A : Matrix n n K[X]) (z : ι → K) (q : K)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥)
    (B : Matrix n n K)
    (hB : ∀ i x, rightFactorGauge (q * z i) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin) :
    ∃ M : Matrix n n K[X], A = charmatrix (q⁻¹ • B) * M := by
  apply exists_eq_charmatrix_mul_of_mulVec_mem_range A z h
  intro i x
  by_cases hz : z i = 0
  · simpa only [hz, mul_zero, rightFactorGauge_def, _root_.inv_zero, zero_smul, sub_zero,
      one_mulVec]
      using hB i ((scalar n (z i) - q⁻¹ • B) *ᵥ x)
  have he : scalar n (z i) - q⁻¹ • B = z i • rightFactorGauge (q * z i) B := by
    simp [rightFactorGauge_def, smul_sub, smul_smul, hz, Matrix.scalar_apply, smul_one_eq_diagonal]
  rw [he, smul_mulVec]
  exact Submodule.smul_mem _ _ (hB i x)

end Matrix
