/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.List.Sort
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Schur matrices for one-row diagrams and symmetric powers

For a one-row Young diagram `oneRowDiagram a` of length `a`, the bounded semistandard tableaux in
`N` letters correspond bijectively (`TauCeti.DualWeylModule.oneRowEquiv`) to exponent vectors
`α : Fin N →₀ ℕ` with `∑ s, α s = a`. Under this bijection, the standard bideterminant of `T` is
the monomial `∏ s, X (s, 0) ^ (oneRowEquiv N a T).val s`, and the Schur matrix entry
`schurMatrix (oneRowDiagram a) z T U` is the coefficient of `(oneRowEquiv N a U).val` in
`∏ s, (∑ t, C (z s t) * X t) ^ (oneRowEquiv N' a T).val s` — identifying the one-row Schur matrix
with the `a`-th symmetric power over every commutative ring and for arbitrary rectangular matrices.

## Main definitions and results

* `TauCeti.DualWeylModule.oneRowDiagram`, `mem_oneRowDiagram_iff`,
  `colLen_zero_oneRowDiagram_le`, `rowLen_zero_oneRowDiagram`: the one-row Young diagram of
  length `a` and its cell/row/column lengths.
* `TauCeti.DualWeylModule.oneRowContent`, `oneRowEntries`, `length_oneRowEntries`,
  `pairwise_le_oneRowEntries`, `count_oneRowEntries`, `oneRowTableau`, `oneRowTableau_apply`,
  `oneRowTableau_oneRowContent`, `oneRowContent_oneRowTableau`, `oneRowEquiv`: bijection between
  `BoundedSSYT N (oneRowDiagram a)` and `{α : Fin N →₀ ℕ // ∑ s, α s = a}`.
* `TauCeti.DualWeylModule.bideterminant_oneRowDiagram`: the standard bideterminant of a one-row
  tableau is the monomial `∏ s, X (s, 0) ^ (oneRowEquiv N a T).val s`.
* `TauCeti.DualWeylModule.schurMatrix_oneRowDiagram`: for every commutative ring `R` and matrix
  `z : Matrix (Fin N') (Fin N) R`, `schurMatrix (oneRowDiagram a) z T U` is the coefficient of
  `(oneRowEquiv N a U).val` in `∏ s, (∑ t, C (z s t) * X t) ^ (oneRowEquiv N' a T).val s`.

## Provenance

Adapted and generalized from `New.exists_equiv_schur_one_row_eq_symPowMatrix` in
`src/Lib/GLn/SchurModule/SchurMatrix.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
statement was proved for square matrices over `ℂ` with `N > 1`; here it holds over any
commutative ring `R` and for any rectangular matrix `z : Matrix (Fin N') (Fin N) R`.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

/-- The one-row Young diagram with a single row of length `a`. -/
def oneRowDiagram (a : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ a) antitone_const

/-- A cell `(i, c)` lies in `oneRowDiagram a` iff `i = 0` and `c < a`. -/
@[simp]
theorem mem_oneRowDiagram_iff {a i c : ℕ} : (i, c) ∈ oneRowDiagram a ↔ i = 0 ∧ c < a := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases i with _ | i
  · have h0 : (0 : ℕ) = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := rfl
    rw [h0, oneRowDiagram, YoungDiagram.rowLen_ofRowLensFin]
    simp
  · rw [oneRowDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _
      (Nat.succ_le_succ (Nat.zero_le i))]
    simp

/-- `oneRowDiagram a` has at most `1` row. -/
theorem colLen_zero_oneRowDiagram_le (a : ℕ) : (oneRowDiagram a).colLen 0 ≤ 1 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- `oneRowDiagram a` has row `0` of length `a`. -/
@[simp]
theorem rowLen_zero_oneRowDiagram (a : ℕ) : (oneRowDiagram a).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, Nat.zero_lt_one⟩

/-- The content exponent vector `Fin N →₀ ℕ` of a one-row bounded semistandard tableau. -/
noncomputable def oneRowContent {N a : ℕ} (T : BoundedSSYT N (oneRowDiagram a)) :
    {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a} :=
  ⟨∑ j : Fin a, Finsupp.single ⟨T.val 0 j, T.entry_lt (mem_oneRowDiagram_iff.mpr ⟨rfl, j.isLt⟩)⟩ 1,
    by
      classical
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_comm]
      simp⟩

/-- The sorted list of row entries of a one-row tableau determined by an exponent vector `α`. -/
def oneRowEntries {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) : List ℕ :=
  (List.finRange N).flatMap fun s ↦ List.replicate (α.val s) s.val

/-- The list `oneRowEntries α` has length `a`. -/
theorem length_oneRowEntries {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) :
    (oneRowEntries α).length = a := by
  simp only [oneRowEntries, List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def,
    α.property]

/-- The list `oneRowEntries α` is weakly increasing. -/
theorem pairwise_le_oneRowEntries {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) :
    (oneRowEntries α).Pairwise (· ≤ ·) := by
  rw [oneRowEntries, List.pairwise_flatMap]
  refine ⟨fun s _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine List.Pairwise.imp (fun {s t} hst x hx y hy ↦ ?_) (List.pairwise_lt_finRange N)
  rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
  exact Nat.le_of_lt hst

/-- Multiplicity of `x` in `oneRowEntries α`. -/
theorem count_oneRowEntries {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) (x : ℕ) :
    (oneRowEntries α).count x = if hx : x < N then α.val ⟨x, hx⟩ else 0 := by
  simp only [oneRowEntries, List.count_flatMap, Function.comp_def, List.count_replicate,
    ← Fin.sum_univ_def]
  by_cases hx : x < N
  · rw [dite_eq_left hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro s _ hs
      have hsx : s.val ≠ x := fun h ↦ hs (Fin.ext h)
      simp [hsx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hx]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hsx : s.val ≠ x := fun h ↦ hx (h ▸ s.isLt)
    simp [hsx]

/-- The one-row bounded semistandard tableau with content `α`. -/
def oneRowTableau {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) :
    BoundedSSYT N (oneRowDiagram a) :=
  ⟨{ entry i j := if h : i = 0 ∧ j < a then
        (oneRowEntries α)[j]'(by rw [length_oneRowEntries]; exact h.right) else 0
     row_weak' := fun {i j₁ j₂} hj hmem ↦ by
       obtain ⟨rfl, hj₂⟩ := mem_oneRowDiagram_iff.mp hmem
       have hj₁ : j₁ < a := hj.trans hj₂
       simp only [hj₁, hj₂, and_self, ↓reduceDIte]
       exact List.pairwise_iff_getElem.mp (pairwise_le_oneRowEntries α) j₁ j₂ _ _ hj
     col_strict' := fun {i₁ i₂ j} hi hmem ↦ by
       obtain ⟨rfl, _⟩ := mem_oneRowDiagram_iff.mp hmem
       exact absurd hi (Nat.not_lt_zero i₁)
     zeros' := fun {i j} hmem ↦ by
       rw [mem_oneRowDiagram_iff] at hmem
       exact dite_eq_right hmem },
    fun i j hmem ↦ by
      obtain ⟨rfl, hj⟩ := mem_oneRowDiagram_iff.mp hmem
      have hmemL : (oneRowEntries α)[j]'(by rw [length_oneRowEntries]; exact hj) ∈
          oneRowEntries α := List.getElem_mem _
      simp only [oneRowEntries, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_replicate] at hmemL
      obtain ⟨s, _, hs⟩ := hmemL
      exact (dite_eq_left ⟨rfl, hj⟩).trans_lt (hs ▸ s.isLt)⟩

/-- Entry `0, j` of `oneRowTableau α` for `j < a`. -/
@[simp]
theorem oneRowTableau_apply {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a})
    (j : ℕ) (hj : j < a) :
    (oneRowTableau α).val 0 j = (oneRowEntries α)[j]'(by rw [length_oneRowEntries]; exact hj) :=
  dite_eq_left ⟨rfl, hj⟩

/-- Left inverse: reconstructing a one-row tableau from its content recovers the tableau. -/
@[simp]
theorem oneRowTableau_oneRowContent {N a : ℕ} (T : BoundedSSYT N (oneRowDiagram a)) :
    oneRowTableau (oneRowContent T) = T := by
  classical
  have hcount : ∀ {m : ℕ} (f : Fin m → ℕ) (x : ℕ),
      (List.ofFn f).count x = ∑ k : Fin m, if f k = x then 1 else 0 := by
    intro m f x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, add_comm]
      simp [beq_iff_eq]
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
  by_cases hmem : (i, j) ∈ oneRowDiagram a
  · obtain ⟨rfl, hj⟩ := mem_oneRowDiagram_iff.mp hmem
    let L₁ : List ℕ := List.ofFn fun k : Fin a ↦ T.val 0 k
    let L₂ : List ℕ := oneRowEntries (oneRowContent T)
    have hlen₁ : L₁.length = a := List.length_ofFn
    have hlen₂ : L₂.length = a := length_oneRowEntries (oneRowContent T)
    have hsort₁ : L₁.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun p q hp hq hpq ↦ by
      simp only [L₁, List.getElem_ofFn]
      exact T.val.row_weak hpq (mem_oneRowDiagram_iff.mpr ⟨rfl, hlen₁ ▸ hq⟩)
    have hperm : L₁.Perm L₂ := by
      rw [List.perm_iff_count]
      intro x
      rw [hcount, count_oneRowEntries]
      by_cases hx : x < N
      · rw [dite_eq_left hx]
        simp only [oneRowContent, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
          Fin.ext_iff]
      · rw [dite_eq_right hx]
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hkx ↦ ?_
        exact hx (hkx ▸ T.entry_lt (mem_oneRowDiagram_iff.mpr ⟨rfl, k.isLt⟩))
    have heq : L₁ = L₂ := hperm.eq_of_pairwise' hsort₁ (pairwise_le_oneRowEntries _)
    have hget : L₂[j]'(hlen₂ ▸ hj) = L₁[j]'(hlen₁ ▸ hj) :=
      (List.getElem_of_eq heq (hlen₁ ▸ hj)).symm
    rw [oneRowTableau_apply _ j hj, hget]
    exact List.getElem_ofFn (by rw [List.length_ofFn]; exact hj)
  · rw [T.val.zeros hmem, (oneRowTableau (oneRowContent T)).val.zeros hmem]

/-- Right inverse: the content of `oneRowTableau α` is `α`. -/
@[simp]
theorem oneRowContent_oneRowTableau {N a : ℕ} (α : {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a}) :
    oneRowContent (oneRowTableau α) = α := by
  classical
  have hcount : ∀ {m : ℕ} (f : Fin m → ℕ) (x : ℕ),
      (List.ofFn f).count x = ∑ k : Fin m, if f k = x then 1 else 0 := by
    intro m f x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, add_comm]
      simp [beq_iff_eq]
  refine Subtype.ext (Finsupp.ext fun s ↦ ?_)
  have hcnt : (oneRowEntries α).count s.val = α.val s := by
    rw [count_oneRowEntries, dite_eq_left s.isLt]
  have hlen := length_oneRowEntries α
  have hL : oneRowEntries α =
      List.ofFn fun j : Fin a ↦ (oneRowEntries α)[j.val]'(by rw [hlen]; exact j.isLt) :=
    List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
  rw [← hcnt, hL, hcount]
  simp only [oneRowContent, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Fin.ext_iff]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [oneRowTableau_apply α j.val j.isLt]

/-- **Bijection for one-row tableaux.** Bounded semistandard tableaux of shape `oneRowDiagram a`
in `N` letters correspond bijectively to exponent vectors `α : Fin N →₀ ℕ` with `∑ s, α s = a`. -/
noncomputable def oneRowEquiv (N a : ℕ) :
    BoundedSSYT N (oneRowDiagram a) ≃ {α : Fin N →₀ ℕ // ∑ s : Fin N, α s = a} where
  toFun := oneRowContent
  invFun := oneRowTableau
  left_inv := oneRowTableau_oneRowContent
  right_inv := oneRowContent_oneRowTableau

variable {R : Type*} [CommRing R]

/-- For a one-row diagram `oneRowDiagram a`, the standard bideterminant of `T` is the monomial
`∏ s, X (s, 0) ^ (oneRowEquiv N a T).val s` in the first-column variables. -/
theorem bideterminant_oneRowDiagram {N a : ℕ} (T : BoundedSSYT N (oneRowDiagram a)) :
    bideterminant R (oneRowDiagram a) (colLen_zero_oneRowDiagram_le a) (ssytFilling T) =
      ∏ s : Fin N, (X (s, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) ^
        (oneRowEquiv N a T).val s := by
  classical
  rw [bideterminant_eq_prod_range R (oneRowDiagram a) _ _ le_rfl, rowLen_zero_oneRowDiagram]
  have hcol (j : ℕ) (hj : j < a) :
      columnMinor R (oneRowDiagram a) (colLen_zero_oneRowDiagram_le a) (ssytFilling T) j =
        X (⟨T.val 0 j, T.entry_lt (mem_oneRowDiagram_iff.mpr ⟨rfl, hj⟩)⟩, (0 : Fin 1)) := by
    have hc : (oneRowDiagram a).colLen j = 1 := by
      have h1 : 1 ≤ (oneRowDiagram a).colLen j :=
        YoungDiagram.mem_iff_lt_colLen.mp (mem_oneRowDiagram_iff.mpr ⟨rfl, hj⟩)
      have h2 : (oneRowDiagram a).colLen j ≤ 1 :=
        ((oneRowDiagram a).colLen_anti 0 j (Nat.zero_le _)).trans (colLen_zero_oneRowDiagram_le a)
      omega
    rw [columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix,
      ← Matrix.det_reindex_self (finCongr hc)]
    simp only [Matrix.det_fin_one, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, Matrix.mvPolynomialX_apply]
    congr 1
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  have hprod : ∀ (s : Finset (Fin a)) (f : Fin a → Fin N),
      ∏ j ∈ s, (X (f j, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) =
        ∏ t : Fin N, X (t, (0 : Fin 1)) ^ (∑ j ∈ s, Finsupp.single (f j) 1) t := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ih]
      have hX : (X (f j, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) =
          ∏ t : Fin N, X (t, (0 : Fin 1)) ^ (Finsupp.single (f j) 1 t) := by
        rw [Finset.prod_eq_single (f j)]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hX, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_insert hj, Finsupp.add_apply, pow_add]
  rw [← Fin.prod_univ_eq_prod_range
    (fun j ↦ columnMinor R (oneRowDiagram a) (colLen_zero_oneRowDiagram_le a) (ssytFilling T) j) a]
  rw [Finset.prod_congr rfl fun j _ ↦ hcol j.val j.isLt]
  simpa [oneRowEquiv, oneRowContent] using hprod Finset.univ
    fun j : Fin a ↦ ⟨T.val 0 j, T.entry_lt (mem_oneRowDiagram_iff.mpr ⟨rfl, j.isLt⟩)⟩

/-- **One-row Schur matrix as a symmetric power.** Over every commutative ring `R`, for any
rectangular matrix `z : Matrix (Fin N') (Fin N) R` and one-row tableaux `T, U` of length `a`,
`schurMatrix (oneRowDiagram a) z T U` is the coefficient of `(oneRowEquiv N a U).val` in
`∏ s, (∑ t, C (z s t) * X t) ^ (oneRowEquiv N' a T).val s`. -/
theorem schurMatrix_oneRowDiagram {N' N a : ℕ} (z : Matrix (Fin N') (Fin N) R)
    (T : BoundedSSYT N' (oneRowDiagram a)) (U : BoundedSSYT N (oneRowDiagram a)) :
    schurMatrix (oneRowDiagram a) z T U =
      (∏ s : Fin N', (∑ t : Fin N, C (z s t) * X t) ^ (oneRowEquiv N' a T).val s).coeff
        (oneRowEquiv N a U).val := by
  classical
  have hexp := mvPolynomialMulLeft_bideterminant (oneRowDiagram a)
    (colLen_zero_oneRowDiagram_le a) z T
  rw [bideterminant_oneRowDiagram] at hexp
  simp_rw [bideterminant_oneRowDiagram] at hexp
  have hren_prod : mvPolynomialMulLeft z
      (∏ s : Fin N', (X (s, (0 : Fin 1)) : MvPolynomial (Fin N' × Fin 1) R) ^
        (oneRowEquiv N' a T).val s) =
      MvPolynomial.rename (fun t : Fin N ↦ (t, (0 : Fin 1)))
        (∏ s : Fin N', (∑ t : Fin N, C (z s t) * X t) ^ (oneRowEquiv N' a T).val s) := by
    simp only [map_prod, map_pow, map_sum, map_mul, rename_C, rename_X, mvPolynomialMulLeft_X]
  have hren_rhs : ∑ V : BoundedSSYT N (oneRowDiagram a),
      schurMatrix (oneRowDiagram a) z T V •
        ∏ t : Fin N, (X (t, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) ^
          (oneRowEquiv N a V).val t =
      MvPolynomial.rename (fun t : Fin N ↦ (t, (0 : Fin 1)))
        (∑ V : BoundedSSYT N (oneRowDiagram a),
          schurMatrix (oneRowDiagram a) z T V • monomial (oneRowEquiv N a V).val (1 : R)) := by
    simp only [map_sum, smul_eq_C_mul, map_mul, rename_C, rename_monomial]
    refine Finset.sum_congr rfl fun V _ ↦ congrArg (C _ * ·) ?_
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index_inj
      (fun _ _ h ↦ (Prod.mk.inj h).left), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hren_prod, hren_rhs] at hexp
  have hinj : Function.Injective (fun t : Fin N ↦ (t, (0 : Fin 1))) :=
    fun _ _ h ↦ (Prod.mk.inj h).left
  have hpoly := MvPolynomial.rename_injective _ hinj hexp
  have hcoeff := congrArg (fun p : MvPolynomial (Fin N) R ↦ p.coeff (oneRowEquiv N a U).val) hpoly
  rw [coeff_sum, Finset.sum_eq_single U] at hcoeff
  · simpa [smul_eq_C_mul, coeff_C_mul] using hcoeff.symm
  · intro V _ hVU
    rw [smul_eq_C_mul, coeff_C_mul, coeff_monomial,
      ite_eq_right (fun h ↦ hVU ((oneRowEquiv N a).injective (Subtype.ext h))), mul_zero]
  · intro hU
    exact absurd (Finset.mem_univ U) hU

end DualWeylModule

end TauCeti
