/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Combinatorics.AssociationScheme.Krein
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
import TauCeti.LinearAlgebra.Matrix.Hessenberg.LeftEigenvector
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Cometric association schemes

A scheme with an ordered family `E_0, …, E_d` of primitive idempotents is cometric, or
`Q`-polynomial, when the Krein parameters `q^k_1j` vanish for `k > j + 1` and are nonzero for
`k = j + 1`. This is the dual, for the entrywise product, of the condition on the intersection
numbers that characterizes metric schemes. It depends on the order of the idempotents.

## Main definitions

* `TauCeti.IsCometric rel E`: the scheme is cometric for the order of the family `E`.

## Main results

* `TauCeti.isCometric_iff`: the defining conditions on the Krein parameters.
* `TauCeti.isCometric_of_range_mul_range_eq`: if `V_j` denotes the column space of
  `E_0 + ⋯ + E_j` and the pointwise products of `V_1` and `V_j` span `V_(j+1)` for every `j < d`,
  then the scheme is cometric.
* `TauCeti.IsCometric.injective_dualEigenmatrix_apply_one`: in a cometric scheme, the dual
  eigenvalues `Q_l1` of the classes `l` are distinct.
* `TauCeti.IsCometric.kreinParam_eq_zero_of_add_lt`: in a cometric scheme, `q^k_ij = 0` whenever
  `k > i + j`.
* `TauCeti.IsCometric.range_mul_range_le`: in a cometric scheme, write `V_t` for the column space
  of the sum of the `E_l` with `l ≤ t`. Then the pointwise products of `V_s` and `V_t` lie in
  `V_(s+t)`.

The vanishing of the Krein parameters comes from the Krein matrices `B_a`, with entry `q^k_aj` in
row `k` and column `j`. They commute; the cometric conditions say that `B_1` is an unreduced upper
Hessenberg matrix; and the first column of `B_i` is the `i`th unit vector. An intertwiner of
Hessenberg matrices whose first column vanishes below row `i` vanishes below the `i`th
subdiagonal, so `q^k_ij = 0` for `k > i + j`.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §4.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.4.
-/

public section

namespace TauCeti

/-- A scheme is **cometric** for the given order of its primitive idempotents when `q^k_1j = 0` for
`k > j + 1` and `q^(j+1)_1j ≠ 0` for every `j < d`: entrywise multiplication by `E_1` raises the
index by at most one, and the coefficient at the next index is nonzero. For `d = 0` both conditions
are vacuous. -/
def IsCometric {X : Type*} [Fintype X] {d : ℕ} (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) : Prop :=
  (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0) ∧
    ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → kreinParam rel E 1 j k ≠ 0

/-- Unfolds `IsCometric` to its conditions on the Krein parameters. -/
theorem isCometric_iff {X : Type*} [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} :
    IsCometric rel E ↔
      (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0) ∧
        ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → kreinParam rel E 1 j k ≠ 0 :=
  Iff.rfl

open Finset Matrix in
/-- **A criterion for cometric schemes.** Let `V_j` be the column space of `E_0 + ⋯ + E_j`. If for
every `j < d` the pointwise products of a function in `V_1` and one in `V_j` span `V_(j+1)`, then
the scheme is cometric for the order of the family `E`. -/
theorem isCometric_of_range_mul_range_eq {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ} (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E)
    (hV : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 →
      LinearMap.range (∑ l ∈ Iic 1, E l).mulVecLin *
          LinearMap.range (∑ l ∈ Iic j, E l).mulVecLin =
        LinearMap.range (∑ l ∈ Iic k, E l).mulVecLin) :
    IsCometric rel E := by
  have hO := hE.complete.toOrthogonalIdempotents
  -- `E_i u` lies in `V_j` for `i ≤ j`, and `E_i` vanishes on `V_j` for `j < i`
  have hmem {i j : Fin (d + 1)} (hij : i ≤ j) (u : X → ℝ) :
      E i *ᵥ u ∈ LinearMap.range (∑ l ∈ Iic j, E l).mulVecLin :=
    ⟨E i *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, hO.sum_mul_of_mem (mem_Iic.2 hij)]⟩
  have hker {i j : Fin (d + 1)} (hij : j < i) {f : X → ℝ}
      (hf : f ∈ LinearMap.range (∑ l ∈ Iic j, E l).mulVecLin) : E i *ᵥ f = 0 := by
    obtain ⟨u, rfl⟩ := hf
    rw [mulVecLin_apply, mulVec_mulVec, hO.mul_sum_of_notMem (by simpa using hij), zero_mulVec]
  have hzero (j k : Fin (d + 1)) (hjk : (j : ℕ) + 1 < k) : kreinParam rel E 1 j k = 0 := by
    refine (kreinParam_eq_zero_iff h hE 1 j k).2 fun u v ↦ ?_
    let m : Fin (d + 1) := ⟨j + 1, hjk.trans k.isLt⟩
    exact hker (j := m) hjk (hV j m rfl ▸ Submodule.mul_mem_mul (hmem le_rfl u) (hmem le_rfl v))
  refine ⟨hzero, fun j k hjk h0 ↦ hE.ne_zero k ?_⟩
  have hone : ((1 : Fin (d + 1)) : ℕ) = 1 := Fin.val_one_of_two_le (by omega)
  -- if `q^k_1j = 0` then `q^k_ab = 0` for all `a ≤ 1` and `b ≤ j`, so `E_k` kills `V_1 V_j = V_k`
  have hab (a b : Fin (d + 1)) (ha : a ≤ 1) (hb : b ≤ j) : kreinParam rel E a b k = 0 := by
    rw [Fin.le_def] at ha hb
    obtain rfl | rfl : a = 0 ∨ a = 1 := by simp only [Fin.ext_iff, Fin.val_zero]; omega
    · rw [kreinParam_zero_left h hE, ite_eq_right (by rintro rfl; omega)]
    · obtain rfl | hbj := eq_or_ne b j
      · exact h0
      · exact hzero b k (by rw [Ne, Fin.ext_iff] at hbj; omega)
  have hle : LinearMap.range (∑ l ∈ Iic k, E l).mulVecLin ≤ LinearMap.ker (E k).mulVecLin := by
    rw [← hV j k hjk, Submodule.mul_le]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, sum_mulVec,
      sum_mulVec, sum_mul_sum, mulVec_sum]
    refine sum_eq_zero fun a ha ↦ ?_
    rw [mulVec_sum]
    exact sum_eq_zero fun b hb ↦
      (kreinParam_eq_zero_iff h hE a b k).1 (hab a b (mem_Iic.1 ha) (mem_Iic.1 hb)) u v
  refine ext_of_mulVec_single fun x ↦ ?_
  rw [zero_mulVec, ← (hE.complete.idem k).eq, ← mulVec_mulVec]
  exact hle (hmem le_rfl _)

open Matrix in
/-- **The dual eigenvalues of a cometric scheme are distinct.** If the scheme is cometric for the
order of the family `E`, then the entries `Q_l1` of column `1` of the second eigenmatrix are
distinct for distinct classes `l`. -/
theorem IsCometric.injective_dualEigenmatrix_apply_one {X : Type*} [Fintype X] [DecidableEq X]
    {d : ℕ} {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ} (hc : IsCometric rel E)
    (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) :
    Function.Injective fun l ↦ dualEigenmatrix rel E l 1 := by
  have hH : (kreinMatrix rel E 1).IsUnreducedHessenberg := by
    rw [isUnreducedHessenberg_fin_iff]
    simp only [kreinMatrix_apply]
    exact ⟨fun a b ↦ hc.1 b a, fun a b ↦ hc.2 b a⟩
  have hQ : IsUnit (dualEigenmatrix rel E) :=
    .of_mul_eq_one ((Fintype.card X : ℝ)⁻¹ • eigenmatrix rel E) <| by
      rw [mul_smul_comm, dualEigenmatrix_mul_eigenmatrix_eq_card_smul_one h hE, smul_smul,
        inv_mul_cancel₀ h.natCast_card_ne_zero, one_smul]
  -- the rows of `Q` are distinct, as `Q` is invertible; row `l` is a left eigenvector of `B_1` for
  -- the eigenvalue `Q_l1`, and its first entry is `1`
  refine hH.injective_of_vecMul_eq_smul (linearIndependent_rows_of_isUnit hQ).injective
    (fun i ↦ funext fun j ↦ ?_) fun i j ↦ by
      simp only [row_apply, dualEigenmatrix_apply_zero_right h hE]
  have hQB := congrFun (congrFun (dualEigenmatrix_mul_kreinMatrix h hE 1) i) j
  rwa [diagonal_mul, Matrix.mul_apply] at hQB

open Matrix in
/-- **The Krein parameters of a cometric scheme.** If the scheme is cometric for the order of the
family `E`, then `q^k_ij = 0` whenever `k > i + j`: entrywise multiplication by `E_i` raises the
index of a primitive idempotent by at most `i`. -/
theorem IsCometric.kreinParam_eq_zero_of_add_lt {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ} (hc : IsCometric rel E)
    (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) {i j k : Fin (d + 1)}
    (hk : (i : ℕ) + j < k) : kreinParam rel E i j k = 0 := by
  -- `B_1` is upper Hessenberg, `B_1 B_i = B_i B_1`, and the first column of `B_i` is `e_i`.
  have hH : (kreinMatrix rel E 1).IsUpperHessenberg := by
    rw [isUpperHessenberg_fin_iff]
    intro a b hab
    rw [kreinMatrix_apply]
    exact hc.1 b a hab
  have hW := hH.apply_eq_zero_of_mul_eq_mul (r := i) hH (commute_kreinMatrix h hE 1 i).eq
    (fun a ha ↦ by
      rw [kreinMatrix_apply, kreinParam_zero_right h hE, ite_eq_right_iff]
      rintro rfl
      omega)
    (fun a b hab _ ↦ by
      rw [kreinMatrix_apply]
      exact hc.2 b a hab)
    (i := k) (j := j) (by omega)
  rwa [kreinMatrix_apply] at hW

open Finset Matrix in
/-- **Products of eigenspaces in a cometric scheme.** Let the scheme be cometric for the order of
the family `E`, and write `V_t` for the column space of the sum of the `E_l` with `l ≤ t`, which is
the whole space once `t ≥ d`. Then the pointwise product of a function in `V_s` and one in `V_t`
lies in `V_(s+t)`. -/
theorem IsCometric.range_mul_range_le {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ} (hc : IsCometric rel E)
    (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) (s t : ℕ) :
    LinearMap.range (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ s), E l).mulVecLin *
        LinearMap.range (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ t), E l).mulVecLin ≤
      LinearMap.range
        (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ s + t), E l).mulVecLin := by
  rw [Submodule.mul_le]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply]
  obtain ⟨w, hw⟩ : ∃ w, w = (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ s), E l) *ᵥ u *
      ((∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ t), E l) *ᵥ v) := ⟨_, rfl⟩
  rw [← hw]
  -- `E_k` kills each product `E_a u * E_b v` with `a ≤ s`, `b ≤ t` and `k > s + t`
  have hk0 (k : Fin (d + 1)) (hk : ¬(k : ℕ) ≤ s + t) : E k *ᵥ w = 0 := by
    rw [hw, sum_mulVec, sum_mulVec, sum_mul_sum, mulVec_sum]
    refine sum_eq_zero fun a ha ↦ ?_
    rw [mulVec_sum]
    refine sum_eq_zero fun b hb ↦ ?_
    rw [mem_filter] at ha hb
    exact (kreinParam_eq_zero_iff h hE a b k).1
      (hc.kreinParam_eq_zero_of_add_lt h hE (by omega)) u v
  refine LinearMap.mem_range.2 ⟨w, ?_⟩
  conv_rhs => rw [← one_mulVec w, ← hE.complete.complete, sum_mulVec,
    ← sum_filter_add_sum_filter_not univ (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ s + t)]
  rw [sum_eq_zero fun k hk ↦ hk0 k (mem_filter.1 hk).2, add_zero, mulVecLin_apply, sum_mulVec]

end TauCeti
