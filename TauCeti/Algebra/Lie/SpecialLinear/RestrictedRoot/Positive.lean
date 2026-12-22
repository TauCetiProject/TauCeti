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
so sums of eigenspaces of `ad H` are given by the vanishing of entries. This file describes in this
way the sum of the eigenspaces for any set of eigenvalues, in particular the sum of the eigenspaces
with nonnegative eigenvalue and the sum of those with positive eigenvalue, which is the positive
restricted root space of `H`. When the diagonal entries of `H` are strictly decreasing, these two
are the upper triangular and the strictly upper triangular matrices.

## Main results

* `TauCeti.iSup_restrictedRootSpace_specialLinearDiagonal_eq_top`: the restricted root spaces of the
  trace-zero diagonal matrices span `𝔰𝔩_{r+1}(ℝ)`.
* `TauCeti.mem_iSup_restrictedRootSpace_specialLinearDiagonal_iff`: for a trace-zero diagonal `H`
  and a predicate `p` on `ℝ`, the sum of the restricted root spaces `𝔤_μ` with `p (μ H)` consists of
  the `X` with `X i j = 0` whenever `H i i - H j j` does not satisfy `p`.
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

/-- An element of the sum of the restricted root spaces `𝔤_μ` with `p (μ H)` has zero `(i, j)` entry
when `H i i - H j j` does not satisfy `p`. -/
private theorem apply_eq_zero_of_mem_iSup_restrictedRootSpace {p : ℝ → Prop}
    {H : specialLinearDiagonal r ℝ} {X : sl (Fin (r + 1)) ℝ}
    (hX : X ∈ ⨆ (μ : Dual ℝ (specialLinearDiagonal r ℝ)) (_ : p (μ H)),
      (specialLinearDiagonal r ℝ).restrictedRootSpace μ)
    {i j : Fin (r + 1)} (hij : ¬p (specialLinearRestrictedRoot r ℝ i j H)) :
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  let e : sl (Fin (r + 1)) ℝ →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ i j ∘ₗ (sl (Fin (r + 1)) ℝ).toSubmodule.subtype
  suffices _ ≤ LinearMap.ker e from this hX
  refine iSup₂_le fun μ hμ Y hY ↦ ?_
  have h := mem_restrictedRootSpace_specialLinearDiagonal_iff.mp hY H i j
  have hne : specialLinearRestrictedRoot r ℝ i j H ≠ μ H := fun h ↦ hij (by rwa [h])
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- **Sums of eigenspaces of `ad H`**, for a trace-zero diagonal matrix `H` and a set of eigenvalues
given by a predicate `p`: the sum of the restricted root spaces `𝔤_μ` with `p (μ H)` consists of the
`X` with `X i j = 0` whenever `H i i - H j j` does not satisfy `p`. -/
theorem mem_iSup_restrictedRootSpace_specialLinearDiagonal_iff {p : ℝ → Prop}
    {H : specialLinearDiagonal r ℝ} {X : sl (Fin (r + 1)) ℝ} :
    X ∈ ⨆ (μ : Dual ℝ (specialLinearDiagonal r ℝ)) (_ : p (μ H)),
        (specialLinearDiagonal r ℝ).restrictedRootSpace μ ↔
      ∀ i j, ¬p (specialLinearRestrictedRoot r ℝ i j H) →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  refine ⟨fun hX i j ↦ apply_eq_zero_of_mem_iSup_restrictedRootSpace hX, fun h ↦ ?_⟩
  -- split `X` into its components with eigenvalues in `p` and not in `p`
  have hX : X ∈ (⊤ : Submodule ℝ (sl (Fin (r + 1)) ℝ)) := mem_top
  rw [← iSup_restrictedRootSpace_specialLinearDiagonal_eq_top,
    iSup_split _ fun μ : Dual ℝ (specialLinearDiagonal r ℝ) ↦ p (μ H)] at hX
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := mem_sup.mp hX
  have hZ0 : Z = 0 := by
    ext i j
    by_cases hij : p (specialLinearRestrictedRoot r ℝ i j H)
    · exact apply_eq_zero_of_mem_iSup_restrictedRootSpace (p := fun t ↦ ¬p t) hZ (not_not.mpr hij)
    · have := h i j hij
      rwa [AddMemClass.coe_add, Matrix.add_apply,
        apply_eq_zero_of_mem_iSup_restrictedRootSpace hY hij, zero_add] at this
  rwa [hZ0, add_zero]

/-- **The eigenspaces of `ad H` with nonnegative eigenvalue**, for a trace-zero diagonal matrix `H`:
their sum consists of the `X` with `X i j = 0` whenever `H i i < H j j`. -/
theorem mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H < 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  rw [nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace
    iSup_restrictedRootSpace_specialLinearDiagonal_eq_top]
  simpa only [not_le] using
    mem_iSup_restrictedRootSpace_specialLinearDiagonal_iff (p := (0 ≤ ·)) (H := H) (X := X)

/-- **The positive restricted root space** of a trace-zero diagonal matrix `H` consists of the `X`
with `X i j = 0` whenever `H i i ≤ H j j`. -/
theorem mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff {H : specialLinearDiagonal r ℝ}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ (specialLinearDiagonal r ℝ).positiveRestrictedRootSpace H ↔
      ∀ i j, specialLinearRestrictedRoot r ℝ i j H ≤ 0 →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  rw [positiveRestrictedRootSpace_eq_iSup]
  simpa only [not_lt] using
    mem_iSup_restrictedRootSpace_specialLinearDiagonal_iff (p := (0 < ·)) (H := H) (X := X)

end TauCeti
