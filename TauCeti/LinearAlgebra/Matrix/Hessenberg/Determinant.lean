/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import TauCeti.Data.Finset.CutSeq
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# Determinants of Hessenberg matrices

The determinant of an upper Hessenberg matrix is a signed sum over the ways to cut the index range
into intervals: each interval contributes one entry of the matrix, and each place without a cut
contributes the negative of the subdiagonal entry there.

The basic form of the expansion, `Finset.det_cutSeq_eq_sum_powerset`, is for the matrix
`[e sᵢ sⱼ₊₁]` along the cut sequence `(s₀, …, s_{k+1}) = (0, t₁, …, t_k, n)` of a finite set `T` of
natural numbers: if `e t t' = 0` for `t' < t` in `T`, the determinant is the sum over the subsets
`Y ⊆ T` of the product of `-e t t` over `t ∈ T \ Y` times the product of `e` along the gaps of the
cut sequence of `Y`. This is the form in which inclusion–exclusion produces determinants. The case
`T = {1, …, k}`, `n = k + 1` is the expansion of an upper Hessenberg determinant, stated for a
function of two indices, `TauCeti.det_hessenberg`, and for a matrix,
`Matrix.IsUpperHessenberg.det_eq_sum_powerset`.

When the subdiagonal entries are `1`, the product over `T \ Y` is the sign `(-1) ^ #(T \ Y)`. The
unit cases of the three expansions are `Finset.det_cutSeq_eq_sum_powerset_of_eq_one`,
`TauCeti.det_unitHessenberg` and
`Matrix.IsUpperHessenberg.det_eq_sum_powerset_of_subdiag_eq_one`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press,
  2012, §2.2, the expansion of the determinant in Proposition 2.2.6.
* C. Defant, *EnumerativeCombinatorics*, a formalization of Stanley's book in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The induction proving
  `Finset.det_cutSeq_eq_sum_powerset` is adapted from `EnumerativeCombinatorics.hessDet_cons`,
  `EnumerativeCombinatorics.hessDet_shiftedSort` and
  `EnumerativeCombinatorics.det_boundarySeq_eq_sum` in
  `EnumerativeCombinatorics/InclusionExclusion/Determinant.lean`, removing the largest cut point
  instead of the smallest and allowing any subdiagonal entries.
-/

public section

open Finset

variable {R : Type*} [CommRing R]

namespace Finset

/-- Expansion along the last row: when `m` is appended to a sequence `s` whose terms `s₁, …, s_k`
satisfy `e m (s i) = 0`, only the last two entries of the last row of the matrix of the sequence
`(s, m, n)` survive. -/
private theorem det_snoc_snoc (e : ℕ → ℕ → R) {k : ℕ} (s : Fin (k + 1) → ℕ) (m n : ℕ)
    (h0 : ∀ i : Fin k, e m (s i.succ) = 0) :
    (Matrix.of fun i j : Fin (k + 2) =>
        e ((Fin.snoc (Fin.snoc s m : Fin (k + 2) → ℕ) n : Fin (k + 3) → ℕ) i.castSucc)
          ((Fin.snoc (Fin.snoc s m : Fin (k + 2) → ℕ) n : Fin (k + 3) → ℕ) j.succ)).det =
      (Matrix.of fun i j : Fin (k + 1) =>
        e ((Fin.snoc s m : Fin (k + 2) → ℕ) i.castSucc)
          ((Fin.snoc s m : Fin (k + 2) → ℕ) j.succ)).det * e m n -
      e m m * (Matrix.of fun i j : Fin (k + 1) =>
        e ((Fin.snoc s n : Fin (k + 2) → ℕ) i.castSucc)
          ((Fin.snoc s n : Fin (k + 2) → ℕ) j.succ)).det := by
  rw [Matrix.det_eq_mul_det_submatrix_sub_of_row _ fun j ↦ by simp [← Fin.castSucc_succ, h0],
    mul_comm]
  congr 1
  · -- the last diagonal entry `e m n`, whose minor is the matrix of the sequence `(s, m)`
    refine congr_arg₂ (fun A x ↦ Matrix.det A * x) (Matrix.ext fun i j ↦ ?_) (by simp)
    simp [← Fin.castSucc_succ]
  · -- the subdiagonal entry `e m m`, whose minor is the matrix of the sequence `(s, n)`
    refine congr_arg₂ (fun x A ↦ x * Matrix.det A) (by simp [← Fin.castSucc_succ])
      (Matrix.ext fun i j ↦ ?_)
    cases j using Fin.lastCases <;> simp [← Fin.castSucc_succ]

/-- The recursion of the Hessenberg determinant of a cut sequence, when a new largest cut point `m`
is inserted. -/
private theorem det_cutSeq_insert (T : Finset ℕ) {m : ℕ} (hm : ∀ t ∈ T, t < m) (n : ℕ)
    (e : ℕ → ℕ → R) (h0 : ∀ t ∈ T, e m t = 0) :
    (Matrix.of fun i j : Fin (#(insert m T) + 1) =>
        e ((insert m T).cutSeq n i.castSucc) ((insert m T).cutSeq n j.succ)).det =
      (Matrix.of fun i j : Fin (#T + 1) => e (T.cutSeq m i.castSucc) (T.cutSeq m j.succ)).det *
          e m n -
        e m m * (Matrix.of fun i j : Fin (#T + 1) =>
          e (T.cutSeq n i.castSucc) (T.cutSeq n j.succ)).det := by
  have hc : #(insert m T) + 1 = #T + 1 + 1 := by
    rw [card_insert_of_notMem fun h ↦ (hm m h).false]
  have key := det_snoc_snoc e (Fin.cons 0 (T.orderEmbOfFin rfl)) m n fun i ↦ by
    simpa using h0 _ (T.orderEmbOfFin_mem rfl i)
  simp only [← cutSeq_eq_snoc_cons] at key
  rw [← key, ← Matrix.det_submatrix_equiv_self (finCongr hc)]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [cutSeq_insert_of_forall_lt hm])

/-- **Expansion of the Hessenberg determinant of a cut sequence.** Let `T` be a finite set of
natural numbers with cut sequence `(s₀, …, s_{k+1}) = (0, t₁, …, t_k, n)`, and let `e t t' = 0` for
`t' < t`, where `t` and `t'` are in `T`. Then the determinant of the matrix `[e sᵢ sⱼ₊₁]`,
`0 ≤ i, j ≤ k`, is the sum over `Y ⊆ T` of the product of `-e t t` over `t ∈ T \ Y` times the
product of the values of `e` at consecutive terms of the cut sequence of `Y`. -/
theorem det_cutSeq_eq_sum_powerset (T : Finset ℕ) (n : ℕ) (e : ℕ → ℕ → R)
    (h0 : ∀ t ∈ T, ∀ t' ∈ T, t' < t → e t t' = 0) :
    (Matrix.of fun i j : Fin (#T + 1) => e (T.cutSeq n i.castSucc) (T.cutSeq n j.succ)).det =
      ∑ Y ∈ T.powerset, (∏ t ∈ T \ Y, -e t t) *
        ∏ i : Fin (#Y + 1), e (Y.cutSeq n i.castSucc) (Y.cutSeq n i.succ) := by
  induction T using Finset.induction_on_max generalizing n with
  | empty =>
    have : Subsingleton (Fin (#(∅ : Finset ℕ) + 1)) := Fin.subsingleton_iff_le_one.2 (by simp)
    rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin (#(∅ : Finset ℕ) + 1)), Matrix.of_apply,
      ← Fintype.prod_subsingleton (fun i : Fin (#(∅ : Finset ℕ) + 1) ↦
        e ((∅ : Finset ℕ).cutSeq n i.castSucc) ((∅ : Finset ℕ).cutSeq n i.succ)) 0,
      powerset_empty, sum_singleton, sdiff_self, bot_eq_empty, prod_empty, one_mul]
  | insert m T hm ih =>
    have hmT : m ∉ T := fun h ↦ (hm m h).false
    have ih (n : ℕ) := ih n fun t ht t' ht' ↦
      h0 t (mem_insert_of_mem ht) t' (mem_insert_of_mem ht')
    rw [det_cutSeq_insert T hm n e fun t ht ↦
        h0 m (mem_insert_self m T) t (mem_insert_of_mem ht) (hm t ht),
      ih, ih, sum_powerset_insert hmT, sum_mul, sub_eq_neg_add, mul_sum, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun Y hY ↦ ?_
    · rw [insert_sdiff_of_notMem _ fun h ↦ hmT (mem_powerset.1 hY h),
        prod_insert fun h ↦ hmT (mem_sdiff.1 h).1, neg_mul, neg_mul, mul_assoc]
    · rw [insert_sdiff_insert, sdiff_insert_of_notMem hmT,
        prod_cutSeq_insert_of_forall_lt fun t ht ↦ hm t (mem_powerset.1 hY ht), mul_assoc]

/-- If `g` is `1` on `T`, the product of `-g` over `T \ Y` is a sign. -/
private theorem prod_neg_sdiff_eq {T : Finset ℕ} (Y : Finset ℕ) {g : ℕ → R}
    (hg : ∀ t ∈ T, g t = 1) : ∏ t ∈ T \ Y, -g t = (-1) ^ #(T \ Y) := by
  rw [prod_neg, prod_eq_one fun t ht ↦ hg t (mem_sdiff.1 ht).1, mul_one]

/-- The unit case of `Finset.det_cutSeq_eq_sum_powerset`: if moreover `e t t = 1` for `t ∈ T`, then
the determinant of `[e sᵢ sⱼ₊₁]`, with `s` the cut sequence of `T`, is the sum over `Y ⊆ T` of
`(-1) ^ #(T \ Y)` times the product of the values of `e` at consecutive terms of the cut sequence of
`Y`. -/
theorem det_cutSeq_eq_sum_powerset_of_eq_one (T : Finset ℕ) (n : ℕ) (e : ℕ → ℕ → R)
    (h1 : ∀ t ∈ T, e t t = 1) (h0 : ∀ t ∈ T, ∀ t' ∈ T, t' < t → e t t' = 0) :
    (Matrix.of fun i j : Fin (#T + 1) => e (T.cutSeq n i.castSucc) (T.cutSeq n j.succ)).det =
      ∑ Y ∈ T.powerset, (-1 : R) ^ #(T \ Y) *
        ∏ i : Fin (#Y + 1), e (Y.cutSeq n i.castSucc) (Y.cutSeq n i.succ) := by
  simp only [det_cutSeq_eq_sum_powerset T n e h0, prod_neg_sdiff_eq _ h1]

end Finset

/-- The matrices `[f sᵢ sⱼ₊₁]`, with `s` the cut sequence of `{1, …, k}` in `[0, k + 1]`, and
`[f i (j + 1)]` have the same determinant. -/
private theorem det_cutSeq_Icc_one (k : ℕ) (f : ℕ → ℕ → R) :
    (Matrix.of fun i j : Fin (#(Icc 1 k) + 1) =>
        f ((Icc 1 k).cutSeq (k + 1) i.castSucc) ((Icc 1 k).cutSeq (k + 1) j.succ)).det =
      (Matrix.of fun i j : Fin (k + 1) => f i (j + 1)).det := by
  have hk : k + 1 = #(Icc 1 k) + 1 := by simp
  rw [← Matrix.det_submatrix_equiv_self (finCongr hk)]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)

namespace TauCeti

/-- **Expansion of a Hessenberg determinant.** If `f i j = 0` for `1 ≤ j < i ≤ k`, then the
determinant of the matrix `[f i (j + 1)]`, `0 ≤ i, j ≤ k`, is the sum over the subsets `Y` of
`{1, …, k}` of the product of `-f t t` over `t ∈ {1, …, k} \ Y` times `f t₀ t₁ * f t₁ t₂ * ⋯`, where
`(t₀, t₁, …) = (0, …, k + 1)` is the cut sequence of `Y`. -/
theorem det_hessenberg {k : ℕ} (f : ℕ → ℕ → R)
    (h0 : ∀ i j, 1 ≤ j → j < i → i ≤ k → f i j = 0) :
    (Matrix.of fun i j : Fin (k + 1) => f i (j + 1)).det =
      ∑ Y ∈ (Icc 1 k).powerset, (∏ t ∈ Icc 1 k \ Y, -f t t) *
        ∏ i : Fin (#Y + 1), f (Y.cutSeq (k + 1) i.castSucc) (Y.cutSeq (k + 1) i.succ) := by
  rw [← det_cutSeq_Icc_one, det_cutSeq_eq_sum_powerset]
  exact fun t ht t' ht' hlt ↦ h0 t t' (mem_Icc.1 ht').1 hlt (mem_Icc.1 ht).2

/-- **Expansion of a unit Hessenberg determinant** (Stanley, §2.2). If `f i i = 1` for
`1 ≤ i ≤ k` and `f i j = 0` for `1 ≤ j < i ≤ k`, then the determinant of the matrix `[f i (j + 1)]`,
`0 ≤ i, j ≤ k`, is the sum over the subsets `Y` of `{1, …, k}` of `(-1) ^ (k - #Y)` times
`f t₀ t₁ * f t₁ t₂ * ⋯`, where `(t₀, t₁, …) = (0, …, k + 1)` is the cut sequence of `Y`. -/
theorem det_unitHessenberg {k : ℕ} (f : ℕ → ℕ → R) (h1 : ∀ i, 1 ≤ i → i ≤ k → f i i = 1)
    (h0 : ∀ i j, 1 ≤ j → j < i → i ≤ k → f i j = 0) :
    (Matrix.of fun i j : Fin (k + 1) => f i (j + 1)).det =
      ∑ Y ∈ (Icc 1 k).powerset, (-1 : R) ^ (k - #Y) *
        ∏ i : Fin (#Y + 1), f (Y.cutSeq (k + 1) i.castSucc) (Y.cutSeq (k + 1) i.succ) := by
  rw [det_hessenberg f h0]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [prod_neg_sdiff_eq Y fun t ht ↦ h1 t (mem_Icc.1 ht).1 (mem_Icc.1 ht).2,
    card_sdiff_of_subset (mem_powerset.1 hY), Nat.card_Icc, Nat.add_sub_cancel]

end TauCeti

namespace Matrix.IsUpperHessenberg

variable {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) R}

/-- An upper Hessenberg matrix, read as a function of two natural numbers with the columns numbered
from `1`, satisfies the vanishing condition of `TauCeti.det_hessenberg`. -/
private theorem apply_ofNat_eq_zero (hM : M.IsUpperHessenberg) (i j : ℕ) (hj : 1 ≤ j) (hji : j < i)
    (hik : i ≤ k) : M (Fin.ofNat (k + 1) i) (Fin.ofNat (k + 1) (j - 1)) = 0 := by
  refine isUpperHessenberg_fin_iff.1 hM _ _ ?_
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Expansion of the determinant of an upper Hessenberg matrix.** If `M` is upper Hessenberg
with rows and columns `0, …, k`, then `det M` is the sum over the subsets `Y` of `{1, …, k}` of the
product of the negated subdiagonal entries `-M t (t - 1)` over `t ∈ {1, …, k} \ Y` times the
product of the entries `M tₗ (tₗ₊₁ - 1)`, where `(t₀, t₁, …) = (0, …, k + 1)` is the cut sequence of
`Y`. All these indices are at most `k`, so `Fin.ofNat (k + 1)` does not change them. -/
theorem det_eq_sum_powerset (hM : M.IsUpperHessenberg) :
    M.det = ∑ Y ∈ (Icc 1 k).powerset,
      (∏ t ∈ Icc 1 k \ Y, -M (Fin.ofNat (k + 1) t) (Fin.ofNat (k + 1) (t - 1))) *
        ∏ i : Fin (#Y + 1), M (Fin.ofNat (k + 1) (Y.cutSeq (k + 1) i.castSucc))
          (Fin.ofNat (k + 1) (Y.cutSeq (k + 1) i.succ - 1)) := by
  rw [← TauCeti.det_hessenberg (fun i j ↦ M (Fin.ofNat (k + 1) i) (Fin.ofNat (k + 1) (j - 1)))
    hM.apply_ofNat_eq_zero]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)

/-- **Expansion of the determinant of a unit upper Hessenberg matrix.** If `M` is upper Hessenberg
with rows and columns `0, …, k` and all subdiagonal entries `1`, then `det M` is the sum over the
subsets `Y` of `{1, …, k}` of `(-1) ^ (k - #Y)` times the product of the entries
`M tₗ (tₗ₊₁ - 1)`, where `(t₀, t₁, …) = (0, …, k + 1)` is the cut sequence of `Y`. All these
indices are at most `k`, so `Fin.ofNat (k + 1)` does not change them. -/
theorem det_eq_sum_powerset_of_subdiag_eq_one (hM : M.IsUpperHessenberg)
    (h1 : ∀ i : Fin k, M i.succ i.castSucc = 1) :
    M.det = ∑ Y ∈ (Icc 1 k).powerset, (-1 : R) ^ (k - #Y) *
      ∏ i : Fin (#Y + 1), M (Fin.ofNat (k + 1) (Y.cutSeq (k + 1) i.castSucc))
        (Fin.ofNat (k + 1) (Y.cutSeq (k + 1) i.succ - 1)) := by
  rw [← TauCeti.det_unitHessenberg (fun i j ↦ M (Fin.ofNat (k + 1) i) (Fin.ofNat (k + 1) (j - 1)))
    (fun i hi hik ↦ ?_) hM.apply_ofNat_eq_zero]
  · exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hr : Fin.ofNat (k + 1) (j + 1) = (⟨j, hik⟩ : Fin k).succ := Fin.ext (by simpa using hik)
    have hc : Fin.ofNat (k + 1) (j + 1 - 1) = (⟨j, hik⟩ : Fin k).castSucc :=
      Fin.ext (by simpa using Nat.le_of_succ_le hik)
    rw [hr, hc, h1]

end Matrix.IsUpperHessenberg
