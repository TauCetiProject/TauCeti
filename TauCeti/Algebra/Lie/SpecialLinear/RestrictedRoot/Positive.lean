/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing

/-!
# Eigenspaces of a diagonal matrix on `𝔰𝔩_n(ℝ)`

Let `H` be a trace-zero diagonal real matrix. For `i ≠ j` the matrix unit `E_ij` is an
eigenvector of `ad H` with eigenvalue `H i i - H j j`, and the diagonal matrices commute with `H`,
so sums of eigenspaces of `ad H` are given by the vanishing of entries. This file describes in this way the sum of the eigenspaces with
nonnegative eigenvalue and the sum of those with positive eigenvalue, which is the positive
restricted root space of `H`. When the diagonal entries of `H` are strictly decreasing, these are
the upper triangular and the strictly upper triangular matrices.

## Main results

* `TauCeti.iSup_restrictedRootSpace_specialLinearDiagonal_eq_top`: the restricted root spaces of the
  trace-zero diagonal matrices span `𝔰𝔩_{r+1}(ℝ)`.
* `TauCeti.mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff`: for a trace-zero diagonal `H`, the
  sum of the eigenspaces of `ad H` with nonnegative eigenvalue consists of the `X` with `X i j = 0`
  whenever `H i i < H j j`.
* `TauCeti.mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff`: the positive restricted root
  space of `H` consists of the `X` with `X i j = 0` whenever `H i i ≤ H j j`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : ℕ}

/-- The restricted root spaces of the trace-zero diagonal matrices span `𝔰𝔩_{r+1}(ℝ)`. -/
theorem iSup_restrictedRootSpace_specialLinearDiagonal_eq_top :
    ⨆ μ : Dual ℝ (specialLinearDiagonal r ℝ), (specialLinearDiagonal r ℝ).restrictedRootSpace μ =
      ⊤ :=
  isCartanInvolution_cartanInvolution.iSup_restrictedRootSpace_eq_top
    isMaximalAbelianInP_specialLinearDiagonal.le_cartanP
    fun _ hx _ hy ↦ isMaximalAbelianInP_specialLinearDiagonal.lie_eq_zero hx hy

/-- An element of the sum of the restricted root spaces `𝔤_μ` with `μ(H) ≥ 0` has zero `(i, j)`
entry when `H i i < H j j`. -/
private theorem apply_eq_zero_of_mem_nonnegEigenspaces (H : specialLinearDiagonal r ℝ)
    {X : sl (Fin (r + 1)) ℝ}
    (hX : X ∈ (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces)
    {i j : Fin (r + 1)} (hij : specialLinearRestrictedRoot r ℝ i j H < 0) :
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  rw [nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace
    iSup_restrictedRootSpace_specialLinearDiagonal_eq_top] at hX
  let e : sl (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (sl (Fin (r + 1)) ℝ).toSubmodule.subtype
  suffices _ ≤ LinearMap.ker e from this hX
  refine iSup₂_le fun μ hμ Y hY ↦ ?_
  have h := mem_restrictedRootSpace_specialLinearDiagonal_iff.mp hY H i j
  exact (mul_eq_zero.mp h).resolve_left
    (sub_neg.mpr (hij.trans_le hμ)).ne

/-- An element of the sum of the restricted root spaces `𝔤_μ` with `μ(H) > 0` has zero `(i, j)`
entry when `H i i ≤ H j j`. -/
private theorem apply_eq_zero_of_mem_positiveRestrictedRootSpace {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} (hX : X ∈ (specialLinearDiagonal r ℝ).positiveRestrictedRootSpace H)
    {i j : Fin (r + 1)} (hij : specialLinearRestrictedRoot r ℝ i j H ≤ 0) :
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  let e : sl (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (sl (Fin (r + 1)) ℝ).toSubmodule.subtype
  suffices _ ≤ LinearMap.ker e from this hX
  refine positiveRestrictedRootSpace_le_iff.mpr fun μ hμ Y hY ↦ ?_
  have h := mem_restrictedRootSpace_specialLinearDiagonal_iff.mp hY H i j
  exact (mul_eq_zero.mp h).resolve_left
    (sub_neg.mpr (hij.trans_lt hμ)).ne

/-- **The eigenspaces of `ad H` with nonnegative eigenvalue**, for a trace-zero diagonal matrix `H`:
their sum consists of the `X` with `X i j = 0` whenever `H i i < H j j`. -/
theorem mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H < 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  refine ⟨fun hX i j ↦ apply_eq_zero_of_mem_nonnegEigenspaces H hX, fun h ↦ ?_⟩
  obtain ⟨q, hq, m, hm, rfl⟩ := mem_sup.mp (
    nonnegEigenspaces_ad_sup_positiveRestrictedRootSpace_neg_eq_top
      iSup_restrictedRootSpace_specialLinearDiagonal_eq_top H ▸ mem_top (x := X))
  have hm0 : m = 0 := by
    ext i j
    rcases le_or_gt 0 (specialLinearRestrictedRoot r ℝ i j H) with hij | hij
    · exact apply_eq_zero_of_mem_positiveRestrictedRootSpace hm (by rwa [map_neg, neg_nonpos])
    · have := h i j hij
      rwa [AddMemClass.coe_add, Matrix.add_apply, apply_eq_zero_of_mem_nonnegEigenspaces H hq hij,
        zero_add] at this
  rwa [hm0, add_zero]

/-- **The positive restricted root space** of a trace-zero diagonal matrix `H` consists of the `X`
with `X i j = 0` whenever `H i i ≤ H j j`. -/
theorem mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (specialLinearDiagonal r ℝ).positiveRestrictedRootSpace H ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H ≤ 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  refine ⟨fun hX i j ↦ apply_eq_zero_of_mem_positiveRestrictedRootSpace hX, fun h ↦ ?_⟩
  obtain ⟨q, hq, m, hm, rfl⟩ := mem_sup.mp (
    nonnegEigenspaces_ad_sup_positiveRestrictedRootSpace_neg_eq_top
      iSup_restrictedRootSpace_specialLinearDiagonal_eq_top (-H) ▸ mem_top (x := X))
  rw [neg_neg] at hm
  have hq0 : q = 0 := by
    ext i j
    rcases le_or_gt (specialLinearRestrictedRoot r ℝ i j H) 0 with hij | hij
    · have := h i j hij
      rwa [AddMemClass.coe_add, Matrix.add_apply,
        apply_eq_zero_of_mem_positiveRestrictedRootSpace hm hij, add_zero] at this
    · exact apply_eq_zero_of_mem_nonnegEigenspaces (-H) hq (by rwa [map_neg, neg_lt_zero])
  rwa [hq0, zero_add]

end TauCeti
