/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Recursive
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Sparse
public import TauCeti.LinearAlgebra.Matrix.Echelon.PivotColumns
import Mathlib.Basic.Sign.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Adaptive sign determination by pivot selection

An oracle gives a rational moment for each ternary exponent word. Starting with the unit
moment, `adaptiveTable` works from the last test to the first. Each step extends only the
rows retained at the previous step. The exponent-zero extensions use the saved answers.
The tensor inverse of `signInverse_kronecker_inv_mulVec_moments` gives the new counts,
and the pivots of the transposed matrix on the positive columns select the next rows.

The table records the distinct oracle inputs. Agreement on these inputs suffices to replay
the whole computation, including its row choices. For moments of a sample of size `r` the
table gives the occurrence counts and uses at most `1 + 2sr` queries for `s` tests.
Matching moments on the recorded inputs force matching counts
(`exists_finset_card_le_forall_occCount_eq`). For samples of monoid homomorphisms,
it suffices to match the sums of signs of the corresponding products
(`exists_finset_card_le_forall_occCount_sign_eq`).

This is a mathematical recursion, noncomputable because it uses finite enumerations and
matrix inversion. The pivot selection itself works with any supplied enumerations.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*, second edition](https://doi.org/10.1007/3-540-33099-2),
  Algorithm 10.11, pp. 390–391.
* K. Cordwell, Y. K. Tan, A. Platzer,
  [*A Verified Decision Procedure for Univariate Real Arithmetic with the BKR Algorithm*]
  (https://doi.org/10.4230/LIPIcs.ITP.2021.14), §§2.3.1–2.3.4.
-/

public section

open scoped Matrix Kronecker
open Function (occCount)

namespace TauCeti.SignDetermination

/-- The result for one suffix. The positive entries of the rational count table index
both the retained rows and their saved moments. The trace of queries includes rows used
at earlier stages, padded on the left by zeros. -/
@[ext]
structure AdaptiveTable (s : ℕ) where
  /-- Reconstructed counts, rational since the input oracle may be arbitrary. -/
  count : (Fin s → SignType) → ℚ
  /-- One exponent word per positive count. -/
  rows : {σ // 0 < count σ} → Fin s → Fin 3
  /-- Moment values saved for the next stage. -/
  values : {σ // 0 < count σ} → ℚ
  /-- All exponent words queried so far. -/
  queries : Finset (Fin s → Fin 3)
  /-- All retained rows have been queried. -/
  rows_mem : ∀ i, rows i ∈ queries
  /-- The retained rows are adapted to the positive columns. -/
  isUnit : IsUnit ((fullMatrix (Fin s)).submatrix rows
    (Subtype.val : {σ // 0 < count σ} → _))

namespace AdaptiveTable

attribute [simp] rows_mem

variable {s : ℕ} (T : AdaptiveTable s)

/-- The next query set keeps the old inputs and adds just the two nonzero extensions
of each retained row. -/
def nextQueries : Finset (Fin (s + 1) → Fin 3) :=
  T.queries.image (Fin.cons 0) ∪
    Finset.image₂ (fun a i => Fin.cons (α := fun _ => Fin 3) a (T.rows i))
      (Finset.univ.erase 0) Finset.univ

/-- The query set for the next step, in terms of the current trace and retained rows. -/
theorem nextQueries_def :
    T.nextQueries = T.queries.image (Fin.cons 0) ∪
      Finset.image₂ (fun a i => Fin.cons (α := fun _ => Fin 3) a (T.rows i))
        (Finset.univ.erase 0) Finset.univ := (rfl)

/-- An exponent word is queried exactly when it repeats a previous input with leading
zero or extends a retained row. -/
theorem cons_mem_nextQueries_iff (a : Fin 3) (e : Fin s → Fin 3) :
    Fin.cons (α := fun _ => Fin 3) a e ∈ T.nextQueries ↔
      a = 0 ∧ e ∈ T.queries ∨ e ∈ Set.range T.rows := by
  rw [nextQueries_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_image₂, Finset.mem_erase,
    Finset.mem_univ, and_true, Fin.cons_inj, Set.mem_range]
  by_cases ha : a = 0
  · subst a
    simp only [true_and, exists_eq_right]
    grind [rows_mem]
  · simp [ha, Ne.symm ha]

/-- All three extensions are available after the step, including the saved one. -/
@[simp]
theorem cons_mem_nextQueries (a : Fin 3) (i : {σ // 0 < T.count σ}) :
    Fin.cons (α := fun _ => Fin 3) a (T.rows i) ∈ T.nextQueries :=
  (T.cons_mem_nextQueries_iff a _).mpr (.inr ⟨i, rfl⟩)

/-- Exactly two fresh inputs per positive column, even when there are no such columns. -/
theorem card_nextQueries :
    T.nextQueries.card = T.queries.card + 2 * Fintype.card {σ // 0 < T.count σ} := by
  have hr := Matrix.injective_row_indices_of_det_submatrix_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp T.isUnit).ne_zero
  have hinj : Function.Injective2 (fun (a : Fin 3) i =>
      Fin.cons (α := fun _ => Fin 3) a (T.rows i)) := by
    intro a b i j h
    exact (Fin.cons_inj.mp h).imp_right (fun hij => hr hij)
  rw [nextQueries_def, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
    (Fin.cons_right_injective _), Finset.card_image₂ hinj, Finset.card_univ]
  · simp
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, ha, i, _, h⟩ := Finset.mem_image₂.mp he'
    exact Finset.ne_of_mem_erase ha (Fin.cons_inj.mp h).1

variable (v : Fin 3 × {σ // 0 < T.count σ} → ℚ)

/-- The tensor inverse recovers the counts on the candidates. Words with unsupported
tails have count zero. -/
noncomputable def nextCount (σ : Fin (s + 1) → SignType) : ℚ :=
  if h : 0 < T.count (Fin.tail σ) then
    ((signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix T.rows
      (Subtype.val : {σ // 0 < T.count σ} → _))⁻¹) *ᵥ v)
      (σ 0, ⟨Fin.tail σ, h⟩)
  else 0

/-- On a candidate, the output is the corresponding entry of the inverse product. -/
@[simp]
theorem nextCount_cons (a : SignType) (σ : Fin s → SignType) (h : 0 < T.count σ) :
    T.nextCount v (Fin.cons a σ) =
      ((signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix T.rows
        (Subtype.val : {σ // 0 < T.count σ} → _))⁻¹) *ᵥ v)
        (a, ⟨σ, h⟩) := by
  simp [nextCount, h]

/-- No extension of an unsupported word has positive count. -/
@[simp]
theorem nextCount_eq_zero (σ : Fin (s + 1) → SignType) (h : ¬ 0 < T.count (Fin.tail σ)) :
    T.nextCount v σ = 0 := by
  simp [nextCount, h]

private theorem tail_pos (i : {σ // 0 < T.nextCount v σ}) : 0 < T.count (Fin.tail i.val) := by
  by_contra h
  exact i.property.ne' (T.nextCount_eq_zero v _ h)

/-- Restriction to the positive columns leaves independent columns on the candidate rows. -/
theorem linearIndependent_fullMatrix_submatrix_nextCount_col :
    LinearIndependent ℚ ((fullMatrix (Fin (s + 1))).submatrix
      (fun p : Fin 3 × {σ // 0 < T.count σ} => Fin.cons (α := fun _ => Fin 3) p.1 (T.rows p.2))
      (Subtype.val : {σ // 0 < T.nextCount v σ} → _)).col :=
  linearIndependent_fullMatrix_submatrix_cons_col_of_tail Subtype.val T.rows T.isUnit
    Subtype.val Subtype.val_injective (fun i => ⟨⟨_, T.tail_pos v i⟩, rfl⟩)

/-- Positions in the candidate vector selected by row reducing the transpose on the
positive columns. The same positions select both exponent words and moments. -/
noncomputable def pivots :
    {σ // 0 < T.nextCount v σ} ↪ Fin 3 × {σ // 0 < T.count σ} :=
  let M := (fullMatrix (Fin (s + 1))).submatrix
    (fun p : Fin 3 × {σ // 0 < T.count σ} => Fin.cons (α := fun _ => Fin 3) p.1 (T.rows p.2))
    (Subtype.val : {σ // 0 < T.nextCount v σ} → _)
  Mᵀ.pivotColumnEmbedding (Fintype.equivFin _).symm (Fintype.equivFin _).symm
    (T.linearIndependent_fullMatrix_submatrix_nextCount_col v)

/-- The retained positions are the pivot columns in the enumerations given by
`Fintype.equivFin`. -/
theorem pivots_def :
    T.pivots v =
      let M := (fullMatrix (Fin (s + 1))).submatrix
        (fun p : Fin 3 × {σ // 0 < T.count σ} =>
          Fin.cons (α := fun _ => Fin 3) p.1 (T.rows p.2))
        (Subtype.val : {σ // 0 < T.nextCount v σ} → _)
      Mᵀ.pivotColumnEmbedding (Fintype.equivFin _).symm (Fintype.equivFin _).symm
        (T.linearIndependent_fullMatrix_submatrix_nextCount_col v) := (rfl)

/-- The pivot positions give a square invertible restriction on the new support. -/
theorem isUnit_pivots :
    IsUnit ((fullMatrix (Fin (s + 1))).submatrix
      (fun i => Fin.cons (α := fun _ => Fin 3) (T.pivots v i).1 (T.rows (T.pivots v i).2))
      (Subtype.val : {σ // 0 < T.nextCount v σ} → _)) := by
  let M := (fullMatrix (Fin (s + 1))).submatrix
    (fun p : Fin 3 × {σ // 0 < T.count σ} => Fin.cons (α := fun _ => Fin 3) p.1 (T.rows p.2))
    (Subtype.val : {σ // 0 < T.nextCount v σ} → _)
  rw [← Matrix.isUnit_transpose]
  exact Mᵀ.isUnit_submatrix_pivotColumnEmbedding (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm (T.linearIndependent_fullMatrix_submatrix_nextCount_col v)

/-- Update from the vector of candidate moments, retaining only the rows and answers
at the pivot positions. -/
noncomputable def extend : AdaptiveTable (s + 1) where
  count := T.nextCount v
  rows i := Fin.cons (T.pivots v i).1 (T.rows (T.pivots v i).2)
  values i := v (T.pivots v i)
  queries := T.nextQueries
  rows_mem _ := T.cons_mem_nextQueries _ _
  isUnit := T.isUnit_pivots v

@[simp]
theorem extend_count : (T.extend v).count = T.nextCount v := (rfl)

@[simp]
theorem extend_queries : (T.extend v).queries = T.nextQueries := (rfl)

/-- Each retained row extends the old row at the selected pivot. -/
@[simp]
theorem extend_rows (i : {σ // 0 < (T.extend v).count σ}) :
    (T.extend v).rows i =
      Fin.cons (T.pivots v ⟨i.val, by simpa only [extend_count] using i.property⟩).1
        (T.rows (T.pivots v ⟨i.val, by simpa only [extend_count] using i.property⟩).2) := (rfl)

/-- The saved moment is the candidate answer at the selected pivot. -/
@[simp]
theorem extend_values (i : {σ // 0 < (T.extend v).count σ}) :
    (T.extend v).values i =
      v (T.pivots v ⟨i.val, by simpa only [extend_count] using i.property⟩) := (rfl)

/-- Candidate moments from the saved values and the oracle on nonzero extensions. -/
def answers (Q : (Fin (s + 1) → Fin 3) → ℚ) (p : Fin 3 × {σ // 0 < T.count σ}) : ℚ :=
  if p.1 = 0 then T.values p.2 else Q (Fin.cons p.1 (T.rows p.2))

/-- Only the nonzero extensions require oracle answers. -/
theorem answers_apply (Q : (Fin (s + 1) → Fin 3) → ℚ) (p : Fin 3 × {σ // 0 < T.count σ}) :
    T.answers Q p = if p.1 = 0 then T.values p.2 else Q (Fin.cons p.1 (T.rows p.2)) := (rfl)

@[simp]
theorem answers_zero (Q : (Fin (s + 1) → Fin 3) → ℚ) (i : {σ // 0 < T.count σ}) :
    T.answers Q (0, i) = T.values i := by
  simp [answers_apply]

@[simp]
theorem answers_of_ne_zero (Q : (Fin (s + 1) → Fin 3) → ℚ) {a : Fin 3} (ha : a ≠ 0)
    (i : {σ // 0 < T.count σ}) :
    T.answers Q (a, i) = Q (Fin.cons a (T.rows i)) := by
  simp [answers_apply, ha]

end AdaptiveTable

/-- Compute a count table from a moment oracle, retaining pivot rows for further tests.
The oracle for the tail is the restriction to words with leading exponent zero. -/
noncomputable def adaptiveTable : (s : ℕ) → ((Fin s → Fin 3) → ℚ) → AdaptiveTable s
  | 0, Q =>
    { count := fun _ => Q default
      rows := fun _ => default
      values := fun _ => Q default
      queries := Finset.univ
      rows_mem := fun _ => Finset.mem_univ _
      isUnit := by
        convert isUnit_one (M := Matrix {_σ : Fin 0 → SignType // 0 < Q default}
          {_σ : Fin 0 → SignType // 0 < Q default} ℚ) using 1
        ext i j
        simp [Matrix.one_apply, Subsingleton.elim i j] }
  | s + 1, Q =>
    let T := adaptiveTable s (Q ∘ Fin.cons (α := fun _ => Fin 3) 0)
    T.extend (T.answers Q)

variable {s : ℕ}

/-- The sole input for the empty tuple is the unit moment. -/
@[simp]
theorem adaptiveTable_zero_count (Q : (Fin 0 → Fin 3) → ℚ) (σ : Fin 0 → SignType) :
    (adaptiveTable 0 Q).count σ = Q default := (rfl)

@[simp]
theorem adaptiveTable_zero_queries (Q : (Fin 0 → Fin 3) → ℚ) :
    (adaptiveTable 0 Q).queries = Finset.univ := (rfl)

/-- Each new coordinate contributes a single adaptive update. -/
theorem adaptiveTable_succ (Q : (Fin (s + 1) → Fin 3) → ℚ) :
    adaptiveTable (s + 1) Q =
      let T := adaptiveTable s (Q ∘ Fin.cons (α := fun _ => Fin 3) 0)
      T.extend (T.answers Q) := (rfl)

/-- The saved values at the selected rows agree with the oracle, including when their
leading zeros caused them to be queried at an earlier stage. -/
@[simp]
theorem adaptiveTable_values (Q : (Fin s → Fin 3) → ℚ)
    (i : {σ // 0 < (adaptiveTable s Q).count σ}) :
    (adaptiveTable s Q).values i = Q ((adaptiveTable s Q).rows i) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    revert i
    rw [adaptiveTable_succ]
    intro i
    rw [AdaptiveTable.extend_values, AdaptiveTable.extend_rows, AdaptiveTable.answers_apply]
    split
    · rename_i ha
      rw [ha]
      exact ih _ _
    · rfl

/-- Changing answers outside the recorded query set leaves the entire run unchanged.
In particular, the row choices depend only on answers obtained during the run. -/
theorem adaptiveTable_eq_of_eqOn {Q Q' : (Fin s → Fin 3) → ℚ}
    (h : Set.EqOn Q Q' (adaptiveTable s Q).queries) :
    adaptiveTable s Q = adaptiveTable s Q' := by
  induction s with
  | zero =>
    rw [adaptiveTable_zero_queries] at h
    exact congrArg (adaptiveTable 0) (funext fun e => h (Finset.mem_univ e))
  | succ s ih =>
    rw [adaptiveTable_succ, AdaptiveTable.extend_queries] at h
    let T := adaptiveTable s (Q ∘ Fin.cons (α := fun _ => Fin 3) 0)
    have ht : T = adaptiveTable s (Q' ∘ Fin.cons (α := fun _ => Fin 3) 0) := by
      apply ih
      intro e he
      apply h
      exact (T.cons_mem_nextQueries_iff 0 e).mpr (.inl ⟨rfl, he⟩)
    have hv : T.answers Q = T.answers Q' := by
      funext p
      rw [AdaptiveTable.answers_apply, AdaptiveTable.answers_apply,
        h (T.cons_mem_nextQueries p.1 p.2)]
    rw [adaptiveTable_succ, adaptiveTable_succ, ← ht]
    exact congrArg T.extend hv

/-- For a recursively constructed table, the cached vector gives the oracle's values
on all candidate rows. -/
theorem adaptiveTable_answers (Q : (Fin (s + 1) → Fin 3) → ℚ) :
    let T := adaptiveTable s (Q ∘ Fin.cons (α := fun _ => Fin 3) 0)
    T.answers Q = fun p => Q (Fin.cons p.1 (T.rows p.2)) := by
  funext p
  rw [AdaptiveTable.answers_apply, adaptiveTable_values]
  simp only [Function.comp_apply]
  split
  · rename_i ha
    rw [ha]
  · rfl

section Sample

variable {X : Type*} [Fintype X]

private theorem tail_moments (obs : X → Fin (s + 1) → SignType)
    {Q : (Fin (s + 1) → Fin 3) → ℚ}
    (hQ : ∀ e ∈ (adaptiveTable (s + 1) Q).queries, Q e = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) :
    let q := Q ∘ Fin.cons (α := fun _ => Fin 3) 0
    ∀ e ∈ (adaptiveTable s q).queries, q e = ∑ x, ∏ j, (Fin.tail (obs x) j : ℚ) ^ (e j).val := by
  rw [adaptiveTable_succ, AdaptiveTable.extend_queries] at hQ
  intro q e he
  have hm := hQ _ (((adaptiveTable s q).cons_mem_nextQueries_iff 0 e).mpr (.inl ⟨rfl, he⟩))
  simpa [q, Fin.prod_univ_succ, Fin.tail] using hm

/-- If the oracle is correct on the queried words, the algorithm returns the exact
occurrence count of every sign word. No support or sample size is given to the algorithm. -/
theorem adaptiveTable_count_eq_occCount (obs : X → Fin s → SignType)
    {Q : (Fin s → Fin 3) → ℚ}
    (hQ : ∀ e ∈ (adaptiveTable s Q).queries, Q e = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val)
    (σ : Fin s → SignType) :
    (adaptiveTable s Q).count σ = (occCount obs σ : ℚ) := by
  induction s with
  | zero =>
    rw [adaptiveTable_zero_queries] at hQ
    rw [adaptiveTable_zero_count, hQ _ (Finset.mem_univ _)]
    simp [Nat.card_eq_fintype_card]
  | succ s ih =>
    let T := adaptiveTable s (Q ∘ Fin.cons (α := fun _ => Fin 3) 0)
    have ht (τ : Fin s → SignType) : 0 < T.count τ ↔ ∃ x, Fin.tail (obs x) = τ := by
      have hc : T.count τ = (occCount (fun x => Fin.tail (obs x)) τ : ℚ) :=
        ih _ (tail_moments obs hQ) τ
      rw [hc, Nat.cast_pos, Function.occCount_pos]
    have cover (x : X) : ∃ i : {τ // 0 < T.count τ}, i.val = Fin.tail (obs x) :=
      ⟨⟨_, (ht _).mpr ⟨x, rfl⟩⟩, rfl⟩
    rw [adaptiveTable_succ, AdaptiveTable.extend_count]
    by_cases h : 0 < T.count (Fin.tail σ)
    · rw [adaptiveTable_succ, AdaptiveTable.extend_queries] at hQ
      have hv : T.answers Q = fun p => ∑ x, ∏ j, (obs x j : ℚ) ^
          (Fin.cons (α := fun _ => Fin 3) p.1 (T.rows p.2) j).val := by
        refine (adaptiveTable_answers Q).trans ?_
        exact funext fun p => hQ _ (T.cons_mem_nextQueries p.1 p.2)
      have hm := signInverse_kronecker_inv_mulVec_moments obs T.rows Subtype.val T.isUnit cover
      rw [← Fin.cons_self_tail σ, AdaptiveTable.nextCount_cons _ _ _ _ h, hv, hm]
    · have hσ : σ ∉ Set.range obs := by
        rintro ⟨x, rfl⟩
        exact h ((ht _).mpr ⟨x, rfl⟩)
      rw [AdaptiveTable.nextCount_eq_zero _ _ _ h, Function.occCount_of_notMem_range _ _ hσ,
        Nat.cast_zero]

/-- There are at most as many retained rows as sample points. -/
theorem card_adaptiveTable_pos_le (obs : X → Fin s → SignType)
    {Q : (Fin s → Fin 3) → ℚ}
    (hQ : ∀ e ∈ (adaptiveTable s Q).queries, Q e = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) :
    Fintype.card {σ // 0 < (adaptiveTable s Q).count σ} ≤ Fintype.card X := by
  classical
  have hp (σ) : 0 < (adaptiveTable s Q).count σ ↔ 0 < occCount obs σ := by
    rw [adaptiveTable_count_eq_occCount obs hQ, Nat.cast_pos]
  let e := Equiv.subtypeEquivRight hp
  rw [Fintype.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using Function.card_occCount_pos_le obs

/-- **Adaptive query bound.** One unit query and at most two queries per sample point
per test suffice, including for an empty sample. -/
theorem card_adaptiveTable_queries_le (obs : X → Fin s → SignType)
    {Q : (Fin s → Fin 3) → ℚ}
    (hQ : ∀ e ∈ (adaptiveTable s Q).queries, Q e = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) :
    (adaptiveTable s Q).queries.card ≤ 1 + 2 * s * Fintype.card X := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hq := tail_moments obs hQ
    rw [adaptiveTable_succ, AdaptiveTable.extend_queries, AdaptiveTable.card_nextQueries]
    refine (add_le_add (ih _ hq) (Nat.mul_le_mul_left 2 (card_adaptiveTable_pos_le _ hq))).trans ?_
    exact le_of_eq (by ring)

end Sample

/-- **The `1 + 2sr` query bound.** For a family of sign words of length `s` indexed by `r`
points, there is a set of at most `1 + 2sr` exponent words such that every finite family with
the same moments on that set has the same count table. -/
theorem exists_finset_card_le_forall_occCount_eq {X : Type*} [Fintype X]
    (obs : X → Fin s → SignType) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Fintype.card X ∧
      ∀ {Y : Type*} [Fintype Y] (obs' : Y → Fin s → SignType),
        (∀ e ∈ T, ∑ y, ∏ j, (obs' y j : ℚ) ^ (e j).val = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) →
          occCount obs' = occCount obs := by
  let Q := fun e : Fin s → Fin 3 => ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val
  refine ⟨(adaptiveTable s Q).queries, card_adaptiveTable_queries_le obs (fun _ _ => rfl),
    fun obs' h => funext fun σ => ?_⟩
  have h' := adaptiveTable_count_eq_occCount (Q := Q) obs' (fun e he => (h e he).symm) σ
  exact_mod_cast h'.symm.trans (adaptiveTable_count_eq_occCount obs (fun _ _ => rfl) σ)

section Sample

variable {S B R : Type*} [Fintype S] [CommMonoid B] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- **The `1 + 2sr` query bound for samples.** For `s` tests on `r` sample points, there is a
set of at most `1 + 2sr` exponent words such that every finite sample of monoid homomorphisms
and tests with the same sums of signs at these words has the same sign word counts. -/
theorem exists_finset_card_le_forall_occCount_sign_eq (ev : S → B →* R) (q : Fin s → B) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Fintype.card S ∧
      ∀ {S' B' R' : Type*} [Fintype S'] [CommMonoid B'] [CommRing R'] [LinearOrder R']
        [IsStrictOrderedRing R'] (ev' : S' → B' →* R') (q' : Fin s → B'),
        (∀ e ∈ T, ∑ a, (SignType.sign (ev' a (∏ j, q' j ^ (e j).val)) : ℤ) =
          ∑ a, (SignType.sign (ev a (∏ j, q j ^ (e j).val)) : ℤ)) →
        occCount (fun a j => SignType.sign (ev' a (q' j))) =
          occCount (fun a j => SignType.sign (ev a (q j))) := by
  obtain ⟨T, hT, hdet⟩ :=
    exists_finset_card_le_forall_occCount_eq fun a j => SignType.sign (ev a (q j))
  refine ⟨T, hT, fun ev' q' h => hdet _ fun e he => ?_⟩
  have h' := congrArg (Int.cast : ℤ → ℚ) (h e he)
  simp only [Int.cast_sum, SignType.intCast_cast] at h'
  rwa [sum_sign_prod_pow, sum_sign_prod_pow] at h'

end Sample

end TauCeti.SignDetermination

namespace Finset

open Polynomial TauCeti.SignDetermination

/-- The pivot algorithm and univariate recursive sign determination agree on all counts,
although they need not choose the same rows. -/
theorem adaptiveTable_count_eq_determineSigns {s : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (Z : Finset R) (q : Fin s → R[X]) (σ : Fin s → SignType) :
    (adaptiveTable s (fun e => (Z.signSum (∏ j, q j ^ (e j).val) : ℚ))).count σ =
      determineSigns (fun p => (Z.signSum p : ℚ)) s q σ := by
  rw [determineSigns_eq_signCount, Finset.signCount_eq_occCount]
  exact adaptiveTable_count_eq_occCount _
    (fun e _ => Z.signSum_prod_pow q (fun j => (e j).val)) σ

end Finset
