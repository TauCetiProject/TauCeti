/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Preorder.Finite
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Ordered products of upper-triangular matrices

If `N₀, …, N_{n-1}` are upper-triangular `n × n` matrices and the `t`-th factor vanishes at the
`t`-th diagonal entry, then the ordered product `N₀ * ⋯ * N_{n-1}` is zero. With all factors equal
this is the nilpotence of a strictly upper-triangular matrix; in general it is the matrix form of
the fact that `N_t` maps the `t + 1`-st space of the standard flag into the `t`-th one.

For upper-triangular matrices `M₀, …, M_{n-1}` with diagonal entries `d_t = M_t t t`, taking
`N_t = M_t - d_t • 1` shows that `(M₀ - d₀) ⋯ (M_{n-1} - d_{n-1}) = 0`: these are the
ordered-product equations of a simultaneously triangularized representation.

The same holds for commuting matrices that are lower triangular for a partial order on the indices
(`X s r = 0` unless `r ≤ s`): the product of such matrices over a finite upper set `S`, whose factor
attached to `u` vanishes at the `u`-th diagonal entry, kills every vector supported on `S`.

## Main results

* `Matrix.list_prod_ofFn_apply_eq_zero_of_isUpperTriangular`: the rows of index at least `s` of the
  ordered product vanish when its `t`-th factor vanishes at the `s + t`-th diagonal entry and the
  factors reach the last index.
* `Matrix.list_prod_ofFn_eq_zero_of_isUpperTriangular`: the ordered product `N₀ * ⋯ * N_{n-1}`
  vanishes when `N_t` vanishes at the `t`-th diagonal entry.
* `Matrix.noncommProd_mulVec_eq_zero_of_isUpperSet`: the partial-order form, for a commuting
  product over an upper set.
* `Matrix.noncommProd_triangular`: a commuting product of matrices lower triangular for a partial
  order is lower triangular, with diagonal entry `1` wherever every factor has one.
-/

public section

namespace Matrix

variable {S : Type*} [Semiring S] {n : ℕ}

/-- In an ordered product of `m` upper-triangular matrices whose `t`-th factor vanishes at the
`s + t`-th diagonal entry, the rows of index at least `s` vanish, provided `n ≤ s + m`. -/
theorem list_prod_ofFn_apply_eq_zero_of_isUpperTriangular {m : ℕ}
    {N : Fin m → Matrix (Fin n) (Fin n) S} (htri : ∀ t, (N t).IsUpperTriangular) (s : ℕ)
    (hdiag : ∀ (t : Fin m) (i : Fin n), i.val = s + t.val → N t i i = 0) (hsm : n ≤ s + m)
    (i j : Fin n) (hi : s ≤ i.val) : (List.ofFn N).prod i j = 0 := by
  induction m generalizing s i j with
  | zero => have := i.isLt; omega
  | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : s + 1 ≤ l.val
      · rw [ih (fun t ↦ htri t.succ) (s + 1)
          (fun t i hi ↦ hdiag t.succ i (by simp only [Fin.val_succ]; omega)) (by omega) l j hl,
          mul_zero]
      · obtain hli | hli | hli := lt_trichotomy l i
        · rw [htri 0 hli, zero_mul]
        · subst hli
          rw [hdiag 0 l (by simp only [Fin.val_zero]; omega), zero_mul]
        · exact absurd (Fin.lt_def.mp hli) (by omega)

/-- **The ordered product of a flag of nilpotent steps vanishes.** If each `N t` is upper
triangular with `N t t t = 0`, then `N 0 * N 1 * ⋯ * N (n - 1) = 0`. -/
theorem list_prod_ofFn_eq_zero_of_isUpperTriangular {N : Fin n → Matrix (Fin n) (Fin n) S}
    (htri : ∀ t, (N t).IsUpperTriangular) (hdiag : ∀ t, N t t t = 0) :
    (List.ofFn N).prod = 0 := by
  ext i j
  exact list_prod_ofFn_apply_eq_zero_of_isUpperTriangular htri 0
    (fun t i hi ↦ by rw [show i = t from Fin.ext (by omega)]; exact hdiag t) (by omega) i j
    (Nat.zero_le _)

section PartialOrder

open Finset

variable {T R : Type*} [Fintype T] [PartialOrder T]

/-- A matrix that is lower triangular for a partial order on the indices maps a vector supported
on an upper set to a vector supported on that upper set. -/
theorem mulVec_apply_eq_zero_of_isUpperSet [NonUnitalNonAssocSemiring R] {Y : Matrix T T R}
    (hY : ∀ s r, ¬ r ≤ s → Y s r = 0) {U : Set T} (hU : IsUpperSet U) {v : T → R}
    (hv : ∀ s, s ∉ U → v s = 0) {s : T} (hs : s ∉ U) : (Y *ᵥ v) s = 0 := by
  simp only [mulVec, dotProduct]
  refine sum_eq_zero fun r _ ↦ ?_
  by_cases hr : r ∈ U
  · rw [hY s r fun hrs ↦ hs (hU hrs hr), zero_mul]
  · rw [hv r hr, mul_zero]

/-- A matrix that is lower triangular for a partial order on the indices acts on the coordinate
of a minimal element of the support of a vector by its diagonal entry. -/
theorem mulVec_apply_of_minimal [NonUnitalNonAssocSemiring R] {Y : Matrix T T R}
    (hY : ∀ s r, ¬ r ≤ s → Y s r = 0) {U : Set T} {v : T → R} (hv : ∀ s, s ∉ U → v s = 0)
    {m : T} (hm : ∀ r ∈ U, r ≤ m → r = m) : (Y *ᵥ v) m = Y m m * v m := by
  simp only [mulVec, dotProduct]
  refine sum_eq_single m (fun r _ hrm ↦ ?_) (by simp)
  by_cases hr : r ∈ U
  · rw [hY m r fun hrm' ↦ hrm (hm r hr hrm'), zero_mul]
  · rw [hv r hr, mul_zero]

variable [Semiring R] [DecidableEq T]

/-- **Products over an upper set kill it**: let `F u` be pairwise commuting matrices, lower
triangular for the partial order, and let `S` be a finite upper set such that `F u u u = 0` for
every `u ∈ S`. Then the product of the `F u` over `S` kills every vector supported on `S`. This is
the partial-order form of the fact that `(N - d₀) ⋯ (N - dₙ₋₁)` vanishes for a triangular `N` with
diagonal entries `dₖ`. -/
theorem noncommProd_mulVec_eq_zero_of_isUpperSet {F : T → Matrix T T R}
    (hF : ∀ u s r, ¬ r ≤ s → F u s r = 0) (S : Finset T)
    (comm : (S : Set T).Pairwise (Function.onFun Commute F)) (hS : IsUpperSet (S : Set T))
    (hdiag : ∀ u ∈ S, F u u u = 0) {v : T → R} (hv : ∀ s, s ∉ S → v s = 0) :
    S.noncommProd F comm *ᵥ v = 0 := by
  induction S using Finset.strongInduction generalizing v with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [noncommProd_empty, one_mulVec]
      exact funext fun s ↦ hv s (notMem_empty s)
    -- Peel off the factor of a minimal element `m`: it kills the coordinate at `m`.
    obtain ⟨m, hm⟩ := S.exists_minimal hne
    have hmin : ∀ r ∈ (S : Set T), r ≤ m → r = m := fun r hr hrm ↦ le_antisymm hrm (hm.2 hr hrm)
    rw [← noncommProd_erase_mul S hm.1 F comm, ← mulVec_mulVec]
    refine ih _ (erase_ssubset hm.1) _ (fun a b hab ha ↦ ?_)
      (fun u hu ↦ hdiag u (mem_of_mem_erase hu)) fun s hs ↦ ?_
    · have ha' := mem_of_mem_erase ha
      refine mem_erase.2 ⟨fun hbm ↦ ?_, hS hab ha'⟩
      subst hbm
      exact ne_of_mem_erase ha (hmin a ha' hab)
    · by_cases hsm : s = m
      · subst hsm
        rw [mulVec_apply_of_minimal (hF s) (U := S) hv hmin, hdiag s hm.1, zero_mul]
      · exact mulVec_apply_eq_zero_of_isUpperSet (hF m) hS hv
          fun hsS ↦ hs (mem_erase.2 ⟨hsm, hsS⟩)

/-- A product of commuting matrices, lower triangular for a partial order on the indices, whose
diagonal entries at `t` are `1` is lower triangular with diagonal entry `1` at `t`. -/
theorem noncommProd_triangular {F : T → Matrix T T R} (hF : ∀ u s r, ¬ r ≤ s → F u s r = 0)
    (S : Finset T) (comm : (S : Set T).Pairwise (Function.onFun Commute F)) {t : T}
    (hdiag : ∀ u ∈ S, F u t t = 1) :
    (∀ s r, ¬ r ≤ s → S.noncommProd F comm s r = 0) ∧ S.noncommProd F comm t t = 1 := by
  refine noncommProd_induction S F comm
    (fun Y ↦ (∀ s r, ¬ r ≤ s → Y s r = 0) ∧ Y t t = 1) (fun Y Z hY hZ ↦ ?_) ?_
    fun u hu ↦ ⟨hF u, hdiag u hu⟩
  · exact ⟨fun s r hrs ↦ mul_apply_eq_zero_of_not_le hY.1 hZ.1 hrs,
      by rw [mul_apply_self_of_triangular hY.1 hZ.1, hY.2, hZ.2, one_mul]⟩
  · exact ⟨fun s r hrs ↦ one_apply_ne fun h ↦ hrs h.ge, one_apply_eq t⟩

end PartialOrder

end Matrix
