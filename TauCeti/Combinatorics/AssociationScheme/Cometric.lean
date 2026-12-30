/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Combinatorics.AssociationScheme.Krein
import TauCeti.Data.Fin.Basic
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

end TauCeti
