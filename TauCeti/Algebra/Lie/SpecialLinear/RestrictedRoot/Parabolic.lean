/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Overalgebra
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.RootPairing

/-!
# Standard parabolic subalgebras of `𝔰𝔩_n(ℝ)` are block upper triangular

On `𝔰𝔩_{r+1}(ℝ)` take the Cartan involution `X ↦ -Xᵀ`, the trace-zero diagonal matrices `𝔞` and the
simple restricted roots `α_k = e_k - e_{k+1}`, `k < r`. A set `J` of simple roots cuts `{0, …, r}`
into blocks: `k` and `k + 1` lie in the same block exactly when `k ∈ J`. This file proves that the
standard parabolic subalgebra `𝔮_J` consists of the matrices that are upper triangular by blocks:
the entry `X i j` with `j < i` vanishes unless every `k` with `j ≤ k < i` lies in `J`
(`TauCeti.mem_specialLinearStandardParabolic_iff`). The proof reads the dynamical description of
`𝔮_J` through `TauCeti.mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff`.

## Main definitions

* `TauCeti.specialLinearStandardParabolic`: the standard parabolic subalgebra `𝔮_J` of a set `J` of
  simple roots, given by their indices `k < r`.

## Main results

* `TauCeti.mem_specialLinearStandardParabolic_iff` and
  `TauCeti.mem_specialLinearStandardParabolic_iff_blockTriangular`: `𝔮_J` is block upper triangular,
  in terms of matrix entries and of `Matrix.BlockTriangular`.
* `TauCeti.toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces`: the dynamical
  description of `𝔮_J` by a diagonal matrix with weakly decreasing entries.
* `TauCeti.mem_range_specialLinearStandardParabolic_iff`: a subalgebra of `𝔰𝔩_{r+1}(ℝ)` is some
  `𝔮_J` exactly when it contains the upper triangular matrices of trace zero.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear LieEquiv.IsCartanInvolution Module Submodule Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : ℕ}

/-! ### Standard parabolic subalgebras -/

variable (r) in
/-- The **standard parabolic subalgebra** `𝔮_J` of `𝔰𝔩_{r+1}(ℝ)` for the set of simple roots
`e_k - e_{k+1}`, `k ∈ J`. -/
noncomputable def specialLinearStandardParabolic (J : Set (Fin r)) :
    LieSubalgebra ℝ (sl (Fin (r + 1)) ℝ) :=
  standardParabolic (specialLinearIndivisibleRestrictedRootBase r)
    (specialLinearSimpleRestrictedRootSupportIndex r '' J)

theorem specialLinearStandardParabolic_def (J : Set (Fin r)) :
    specialLinearStandardParabolic r J =
      standardParabolic (specialLinearIndivisibleRestrictedRootBase r)
        (specialLinearSimpleRestrictedRootSupportIndex r '' J) :=
  (rfl)

/-- The conditions of the dynamical description of `𝔮_J`, read on the diagonal entries. -/
private theorem forall_root_apply_iff {J : Set (Fin r)} {H : specialLinearDiagonal r ℝ} :
    (∀ j : (specialLinearIndivisibleRestrictedRootBase r).support,
      0 ≤ (specialLinearRestrictedRootPairing r).indivisible.root j H ∧
        ((specialLinearRestrictedRootPairing r).indivisible.root j H = 0 ↔
          j ∈ specialLinearSimpleRestrictedRootSupportIndex r '' J)) ↔
      ∀ k : Fin r, 0 ≤ specialLinearRestrictedRoot r ℝ k.castSucc k.succ H ∧
        (specialLinearRestrictedRoot r ℝ k.castSucc k.succ H = 0 ↔ k ∈ J) := by
  simp only [specialLinearSimpleRestrictedRootSupportIndex_bijective.surjective.forall,
    root_specialLinearSimpleRestrictedRootSupportIndex,
    specialLinearSimpleRestrictedRootSupportIndex_bijective.injective.mem_set_image]

/-- **The dynamical description of `𝔮_J`** in `𝔰𝔩_{r+1}(ℝ)`: for a trace-zero diagonal matrix `H`
with weakly decreasing entries, such that `H k k = H (k+1) (k+1)` exactly when `k ∈ J`, `𝔮_J` is the
sum of the eigenspaces of `ad H` with nonnegative eigenvalue. -/
theorem toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces {J : Set (Fin r)}
    {H : specialLinearDiagonal r ℝ}
    (hH : ∀ k : Fin r, 0 ≤ specialLinearRestrictedRoot r ℝ k.castSucc k.succ H)
    (hJ : ∀ k : Fin r, specialLinearRestrictedRoot r ℝ k.castSucc k.succ H = 0 ↔ k ∈ J) :
    (specialLinearStandardParabolic r J).toSubmodule =
      (ad ℝ (sl (Fin (r + 1)) ℝ) (H : sl (Fin (r + 1)) ℝ)).nonnegEigenspaces := by
  have h := forall_root_apply_iff.mpr fun k ↦ ⟨hH k, hJ k⟩
  exact toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (h j).1) fun j ↦ (h j).2

/-- **The standard parabolic subalgebras of `𝔰𝔩_{r+1}(ℝ)` are block upper triangular.** The matrix
`X` lies in `𝔮_J` exactly when each of its nonzero entries `X i j` below the diagonal has every `k`
with `j ≤ k < i` in `J`, that is, when `i` and `j` lie in the same block of `J`. -/
theorem mem_specialLinearStandardParabolic_iff {J : Set (Fin r)} {X : sl (Fin (r + 1)) ℝ} :
    X ∈ specialLinearStandardParabolic r J ↔
      ∀ (i j : Fin (r + 1)) (k : Fin r), j ≤ k.castSucc → k.succ ≤ i → k ∉ J →
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j = 0 := by
  obtain ⟨H, hH⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff
    (specialLinearIndivisibleRestrictedRootBase r)
    (specialLinearSimpleRestrictedRootSupportIndex r '' J)
  replace hH := forall_root_apply_iff.mp hH
  rw [← LieSubalgebra.mem_toSubmodule,
    toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces (fun k ↦ (hH k).1)
      fun k ↦ (hH k).2, mem_nonnegEigenspaces_ad_specialLinearDiagonal_iff]
  simp only [specialLinearRestrictedRoot_apply, sub_nonneg, sub_neg, sub_eq_zero] at hH ⊢
  set h : Fin (r + 1) → ℝ := fun i ↦
    ((H : sl (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i i
  have hanti : Antitone h := Fin.antitone_iff_succ_le.mpr fun k ↦ (hH k).1
  -- `h i < h j` exactly when some `k ∉ J` separates `j` from `i`.
  have key (i j : Fin (r + 1)) :
      h i < h j ↔ ∃ k : Fin r, j ≤ k.castSucc ∧ k.succ ≤ i ∧ k ∉ J := by
    refine ⟨fun hij ↦ ?_, fun ⟨k, hjk, hki, hk⟩ ↦ (hanti hki).trans_lt
      (((hH k).1.lt_of_ne fun h ↦ hk ((hH k).2.mp h.symm)).trans_le (hanti hjk))⟩
    by_contra! hJ
    have hconst (m : Fin (r + 1)) : j ≤ m → m ≤ i → h m = h j := by
      induction m using Fin.induction with
      | zero => exact fun hj _ ↦ congrArg h (Fin.le_zero_iff.mp hj).symm
      | succ k ih =>
        intro hjk hki
        rcases hjk.eq_or_lt with rfl | hlt
        · rfl
        have hjk' : j ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
        rw [← ih hjk' (Fin.castSucc_lt_succ.le.trans hki)]
        exact ((hH k).2.mpr (hJ k hjk' hki)).symm
    exact hij.ne (hconst i (hanti.reflect_lt hij).le le_rfl)
  exact ⟨fun hX i j k hjk hki hk ↦ hX i j ((key i j).mpr ⟨k, hjk, hki, hk⟩),
    fun hX i j hij ↦ let ⟨k, hjk, hki, hk⟩ := (key i j).mp hij; hX i j k hjk hki hk⟩

/-- A square matrix of size `r + 1` is block upper triangular for each of the partitions `{i ≤ k}`,
`{k < i}` with `k ∉ J` exactly when its entries `M i j` with `j ≤ k < i` for some `k ∉ J` vanish. -/
theorem forall_blockTriangular_castSucc_lt_iff {R : Type*} [Zero R] {J : Set (Fin r)}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R} :
    (∀ k ∉ J, M.BlockTriangular fun i ↦ decide (k.castSucc < i)) ↔
      ∀ (i j : Fin (r + 1)) (k : Fin r), j ≤ k.castSucc → k.succ ≤ i → k ∉ J → M i j = 0 := by
  simp only [Matrix.BlockTriangular, Bool.lt_iff, decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq]
  exact ⟨fun h i j k hj hi hk ↦ h k hk ⟨hj, Fin.castSucc_lt_iff_succ_le.mpr hi⟩,
    fun h k hk i j hij ↦ h i j k hij.1 (Fin.castSucc_lt_iff_succ_le.mp hij.2) hk⟩

/-- **The standard parabolic subalgebras of `𝔰𝔩_{r+1}(ℝ)` are block upper triangular**: the matrix
`X` lies in `𝔮_J` exactly when it is block upper triangular for each of the partitions `{i ≤ k}`,
`{k < i}` with `k ∉ J`. -/
theorem mem_specialLinearStandardParabolic_iff_blockTriangular {J : Set (Fin r)}
    {X : sl (Fin (r + 1)) ℝ} :
    X ∈ specialLinearStandardParabolic r J ↔
      ∀ k ∉ J, (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).BlockTriangular
        fun i ↦ decide (k.castSucc < i) :=
  mem_specialLinearStandardParabolic_iff.trans forall_blockTriangular_castSucc_lt_iff.symm

/-- **The subalgebras of `𝔰𝔩_{r+1}(ℝ)` containing the upper triangular matrices** are the standard
parabolic subalgebras `𝔮_J`, the block upper triangular matrices of
`TauCeti.mem_specialLinearStandardParabolic_iff`. -/
theorem mem_range_specialLinearStandardParabolic_iff
    {𝔰 : LieSubalgebra ℝ (sl (Fin (r + 1)) ℝ)} :
    𝔰 ∈ range (specialLinearStandardParabolic r) ↔
      ∀ X : sl (Fin (r + 1)) ℝ,
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsUpperTriangular → X ∈ 𝔰 := by
  have hrange : range (specialLinearStandardParabolic r) =
      range (standardParabolic (specialLinearIndivisibleRestrictedRootBase r)) :=
    (image_surjective.mpr specialLinearSimpleRestrictedRootSupportIndex_bijective.surjective)
      |>.range_comp _
  have hempty (X : sl (Fin (r + 1)) ℝ) :
      X ∈ standardParabolic (specialLinearIndivisibleRestrictedRootBase r) ∅ ↔
        (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsUpperTriangular := by
    rw [← image_empty (specialLinearSimpleRestrictedRootSupportIndex r),
      ← specialLinearStandardParabolic_def, mem_specialLinearStandardParabolic_iff]
    refine forall₂_congr fun i j ↦ ⟨fun h hij ↦ ?_, fun h k hjk hki _ ↦
      h (hjk.trans_lt (Fin.castSucc_lt_succ.trans_le hki))⟩
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans_le (Fin.le_last i)).ne
    exact h k le_rfl (Fin.castSucc_lt_iff_succ_le.mp hij) (notMem_empty k)
  rw [hrange, mem_range_standardParabolic_iff, le_iff_mem_imp_mem]
  exact forall_congr' fun X ↦ imp_congr_left (hempty X)

end TauCeti
