/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
import TauCeti.Data.Matrix.Mul

/-!
# Column reductions and the pairing lemma

The *low* of column `j` of a matrix `R` with linearly ordered rows is the largest row in which
column `j` has a nonzero entry, or `⊥` for a zero column. A matrix is *reduced* when distinct
nonzero columns have distinct lows. The standard persistence algorithm brings a boundary matrix
`D` to a reduced matrix `R = D V` by adding columns to columns further right, so that `V` is upper
triangular with nonzero diagonal.

For a matrix `D` with rows and columns indexed by `Fin m` and `Fin n`, `cornerRank D i j` is the
rank of the lower-left block of `D` formed by the rows `≥ i` and the columns `< j`. The pairing
lemma says that the lows of a reduction `R = D V` are determined by these ranks of `D`: row `i` is
the low of column `j` of `R` exactly when
`r(i, j + 1) - r(i + 1, j + 1) + r(i + 1, j) - r(i, j) = 1`, with `r = cornerRank D`. In
particular the lows do not depend on the chosen reduction.

## Main definitions

* `Matrix.low R j`: the lowest row with a nonzero entry in column `j`, in `WithBot`.
* `Matrix.IsColumnReduced R`: distinct nonzero columns have distinct lows.
* `Matrix.cornerRank D i j`: the rank of the block of rows `≥ i` and columns `< j`.

## Main results

* `Matrix.IsColumnReduced.linearIndependent_col`: over a ring without zero divisors, the nonzero
  columns of a reduced matrix are linearly independent.
* `Matrix.IsColumnReduced.rank_eq_card`: over a commutative domain, the rank of a reduced matrix
  is its number of nonzero columns.
* `Matrix.cornerRank_mul_eq_left_of_blockTriangular`: right multiplication by an upper triangular
  matrix with non-zero-divisor diagonal preserves every `cornerRank`, and so does left
  multiplication (`Matrix.cornerRank_mul_eq_right_of_blockTriangular`).
* `Matrix.cornerRank_antitranspose`: the corner ranks of the reflection in the antidiagonal.
* `Matrix.IsColumnReduced.cornerRank_eq_card`: for a reduced matrix, `cornerRank R i j` counts the
  columns `< j` whose low is at least `i`.
* `Matrix.low_eq_iff_cornerRank`: the pairing lemma, over any commutative domain.
* `Matrix.low_eq_low_of_eq_mul`: two reductions of the same matrix have the same lows.

## References

* H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, AMS, 2010,
  §VII.1 (Pairing Lemma, p. 183).
* T. K. Dey and Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press,
  2022, Proposition 3.5, p. 82.

The proofs are adapted from `CKSD/Geometry/MatrixReduction/Basic.lean` of the project
`lean-CKSD` (https://github.com/bjbraams/lean-CKSD), where lows are a predicate and the corner
blocks are zero-padded matrices.
-/

public section

noncomputable section

open Finset

namespace Matrix

section Low

variable {ι ι' κ κ' α : Type*} [Fintype ι] [LinearOrder ι] [Zero α]

open scoped Classical in
/-- The *low* of column `j` of `R`: the largest row `i` with `R i j ≠ 0`, or `⊥` when column `j`
is zero. -/
def low (R : Matrix ι κ α) (j : κ) : WithBot ι :=
  (univ.filter fun i => R i j ≠ 0).max

open scoped Classical in
/-- The defining formula of `Matrix.low`. -/
theorem low_def (R : Matrix ι κ α) (j : κ) :
    low R j = (univ.filter fun i => R i j ≠ 0).max :=
  (rfl)

/-- The low of column `j` is `⊥` exactly when column `j` is zero. -/
@[simp]
theorem low_eq_bot_iff {R : Matrix ι κ α} {j : κ} : low R j = ⊥ ↔ ∀ i, R i j = 0 := by
  classical
  rw [low_def, Finset.max_eq_bot, Finset.filter_eq_empty_iff]
  simp

/-- Row `i` is the low of column `j` exactly when `R i j ≠ 0` and column `j` vanishes below
row `i`. -/
theorem low_eq_coe_iff {R : Matrix ι κ α} {i : ι} {j : κ} :
    low R j = i ↔ R i j ≠ 0 ∧ ∀ k, i < k → R k j = 0 := by
  classical
  rw [low_def]
  constructor
  · intro h
    refine ⟨(mem_filter.mp (Finset.mem_of_max h)).2, fun k hik => ?_⟩
    by_contra hk
    exact absurd (Finset.le_max_of_eq (mem_filter.mpr ⟨mem_univ k, hk⟩) h) (not_le.mpr hik)
  · rintro ⟨hi, hbelow⟩
    refine le_antisymm (Finset.max_le fun k hk => ?_)
      (Finset.le_max (mem_filter.mpr ⟨mem_univ i, hi⟩))
    by_contra hki
    exact (mem_filter.mp hk).2 (hbelow k (WithBot.coe_lt_coe.mp (not_le.mp hki)))

/-- The entries of column `j` below its low vanish. -/
theorem apply_eq_zero_of_low_lt {R : Matrix ι κ α} {j : κ} {k : ι} (h : low R j < k) :
    R k j = 0 := by
  classical
  by_contra hk
  rw [low_def] at h
  exact absurd (Finset.le_max (mem_filter.mpr ⟨mem_univ k, hk⟩)) (not_le.mpr h)

/-- A matrix is *reduced* when distinct nonzero columns have distinct lows. -/
def IsColumnReduced (R : Matrix ι κ α) : Prop :=
  ∀ j k, j ≠ k → low R j ≠ ⊥ → low R j ≠ low R k

/-- The defining condition of `Matrix.IsColumnReduced`. -/
theorem isColumnReduced_def {R : Matrix ι κ α} :
    IsColumnReduced R ↔ ∀ j k, j ≠ k → low R j ≠ ⊥ → low R j ≠ low R k :=
  (Iff.rfl)

/-- A matrix is reduced exactly when its lows are injective on its nonzero columns. -/
theorem isColumnReduced_iff_injOn {R : Matrix ι κ α} :
    IsColumnReduced R ↔ Set.InjOn (low R) {j | low R j ≠ ⊥} := by
  rw [isColumnReduced_def]
  refine ⟨fun h j hj k _ hjk => ?_, fun h j k hjk hj hlow =>
    hjk (h hj (hlow ▸ hj : low R k ≠ ⊥) hlow)⟩
  by_contra hne
  exact h j k hne hj hjk

/-- Restricting the rows to a final segment: if `f` is strictly monotone with upward closed range,
then the low of column `c` of `R.submatrix f g` is `k` exactly when the low of column `g c` of
`R` is `f k`. -/
theorem low_submatrix_eq_coe_iff [Fintype ι'] [LinearOrder ι'] {R : Matrix ι κ α} {f : ι' → ι}
    (hf : StrictMono f) (hup : IsUpperSet (Set.range f)) (g : κ' → κ) {c : κ'} {k : ι'} :
    low (R.submatrix f g) c = k ↔ low R (g c) = f k := by
  simp only [low_eq_coe_iff, submatrix_apply]
  refine and_congr_right fun _ => ⟨fun h r hr => ?_, fun h k' hk' => h _ (hf hk')⟩
  obtain ⟨k', rfl⟩ := hup hr.le ⟨k, rfl⟩
  exact h k' (hf.lt_iff_lt.mp hr)

/-- Restricting a reduced matrix to a final segment of rows and to a set of columns, along
injective maps, gives a reduced matrix. -/
theorem IsColumnReduced.submatrix [Fintype ι'] [LinearOrder ι'] {R : Matrix ι κ α}
    (hR : IsColumnReduced R)
    {f : ι' → ι} (hf : StrictMono f) (hup : IsUpperSet (Set.range f)) {g : κ' → κ}
    (hg : Function.Injective g) : IsColumnReduced (R.submatrix f g) := by
  rw [isColumnReduced_def]
  intro c c' hcc' hc hlow
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hc
  have h1 := (low_submatrix_eq_coe_iff hf hup g).mp hk.symm
  have h2 := (low_submatrix_eq_coe_iff hf hup g).mp (hlow ▸ hk.symm)
  exact (isColumnReduced_def.mp hR) (g c) (g c') (hg.ne hcc') (by simp [h1]) (h1.trans h2.symm)

end Low

section Rank

variable {ι κ 𝕜 : Type*} [Fintype ι] [LinearOrder ι]

/-- Over a ring without zero divisors, the nonzero columns of a reduced matrix are linearly
independent. -/
theorem IsColumnReduced.linearIndependent_col [Ring 𝕜] [NoZeroDivisors 𝕜] {R : Matrix ι κ 𝕜}
    (hR : IsColumnReduced R) : LinearIndependent 𝕜 fun j : {j // low R j ≠ ⊥} => R.col j := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hcon
  push Not at hcon
  -- Among the columns with nonzero coefficient, take one with the largest low `k₀`.
  obtain ⟨j₀, hj₀T, hmax⟩ :=
    Finset.exists_max_image (s.filter fun j => g j ≠ 0) (fun j => low R j)
      (by obtain ⟨j, hj, hgj⟩ := hcon; exact ⟨j, mem_filter.mpr ⟨hj, hgj⟩⟩)
  obtain ⟨k₀, hk₀⟩ := WithBot.ne_bot_iff_exists.mp j₀.property
  have hrow := congrFun hsum k₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col_apply] at hrow
  rw [Finset.sum_eq_single j₀] at hrow
  · exact mul_ne_zero (mem_filter.mp hj₀T).2 (low_eq_coe_iff.mp hk₀.symm).1 hrow
  · intro j hj hne
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hlt : low R j < k₀ := hk₀ ▸ (hmax j (mem_filter.mpr ⟨hj, hgj⟩)).lt_of_ne
          fun heq => hne (Subtype.ext (isColumnReduced_iff_injOn.mp hR j.property
            j₀.property heq))
      rw [apply_eq_zero_of_low_lt hlt, mul_zero]
  · exact fun h => absurd (mem_filter.mp hj₀T).1 h

variable [Fintype κ] [CommRing 𝕜] [IsDomain 𝕜]

/-- Over a commutative domain, the rank of a reduced matrix is the number of its nonzero
columns. -/
theorem IsColumnReduced.rank_eq_card {R : Matrix ι κ 𝕜} (hR : IsColumnReduced R) :
    R.rank = #{j | low R j ≠ ⊥} := by
  classical
  let v : {j // low R j ≠ ⊥} → ι → 𝕜 := fun j => R.col j
  have hspan : Submodule.span 𝕜 (Set.range R.col) = Submodule.span 𝕜 (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases hj : low R j = ⊥
      · have : R.col j = 0 := funext fun i => by simpa using low_eq_bot_iff.mp hj i
        exact this ▸ Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨j.val, rfl⟩
  rw [← finrank_span_range_col, hspan, finrank_span_eq_card hR.linearIndependent_col,
    Fintype.card_subtype]

end Rank

section CornerRank

variable {m n : ℕ}

/-- The rank of the lower-left block of `D`: the rows with index `≥ i` and the columns with
index `< j`. -/
def cornerRank {α : Type*} [Semiring α] (D : Matrix (Fin m) (Fin n) α) (i j : ℕ) : ℕ :=
  rank (D.submatrix (Subtype.val : {a : Fin m // i ≤ a.val} → Fin m)
    (Subtype.val : {b : Fin n // b.val < j} → Fin n))

/-- The defining formula of `Matrix.cornerRank`. -/
theorem cornerRank_def {α : Type*} [Semiring α] (D : Matrix (Fin m) (Fin n) α) (i j : ℕ) :
    cornerRank D i j = rank (D.submatrix (Subtype.val : {a : Fin m // i ≤ a.val} → Fin m)
      (Subtype.val : {b : Fin n // b.val < j} → Fin n)) :=
  (rfl)

/-- The lower-left block with no columns has rank zero. -/
@[simp]
theorem cornerRank_zero_right {α : Type*} [Semiring α] [Nontrivial α]
    (D : Matrix (Fin m) (Fin n) α) (i : ℕ) : cornerRank D i 0 = 0 := by
  have hempty : IsEmpty {b : Fin n // b.val < 0} := ⟨fun b => Nat.not_lt_zero _ b.property⟩
  rw [cornerRank_def]
  have hzero : D.submatrix (Subtype.val : {a : Fin m // i ≤ a.val} → Fin m)
      (Subtype.val : {b : Fin n // b.val < 0} → Fin n) = 0 := by
    ext a b
    exact isEmptyElim b
  rw [hzero, rank_zero]

/-- Taking all rows and at least all columns gives the rank of the whole matrix. -/
@[simp]
theorem cornerRank_zero_left_of_le {α : Type*} [Semiring α]
    (D : Matrix (Fin m) (Fin n) α) {j : ℕ} (h : n ≤ j) : cornerRank D 0 j = D.rank := by
  rw [cornerRank_def]
  -- These equivalences act by subtype inclusion on all rows and columns.
  exact rank_submatrix D (Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _)
    (Equiv.subtypeUnivEquiv fun b => b.isLt.trans_le h)

/-- The corner ranks are at most the number of columns. -/
theorem cornerRank_le_width {α : Type*} [Semiring α] [StrongRankCondition α]
    (D : Matrix (Fin m) (Fin n) α) (i j : ℕ) : cornerRank D i j ≤ n := by
  rw [cornerRank_def]
  exact (rank_le_card_width _).trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))

/-- The reflection in the antidiagonal maps lower-left blocks to lower-left blocks: the rows `≥ i`
become the columns `< n - i`, and the columns `< j` become the rows `≥ n - j`. -/
@[simp]
theorem cornerRank_antitranspose {α : Type*} [Field α] (D : Matrix (Fin n) (Fin n) α) (i j : ℕ) :
    cornerRank D.antitranspose i j = cornerRank D (n - j) (n - i) := by
  let e₁ : {a : Fin n // i ≤ a.val} ≃ {b : Fin n // b.val < n - i} :=
    Fin.revPerm.subtypeEquiv fun a => by rw [Fin.revPerm_apply, Fin.val_rev]; omega
  let e₂ : {b : Fin n // b.val < j} ≃ {a : Fin n // n - j ≤ a.val} :=
    Fin.revPerm.subtypeEquiv fun a => by rw [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [cornerRank_def, cornerRank_def, ← rank_transpose, ← rank_submatrix _ e₂ e₁]
  congr 1
  ext a b
  simp [e₁, e₂]

/-- Right multiplication by an upper triangular matrix whose diagonal entries are
non-zero-divisors preserves every `cornerRank`. -/
theorem cornerRank_mul_eq_left_of_blockTriangular {α : Type*} [CommRing α]
    (D : Matrix (Fin m) (Fin n) α) {V : Matrix (Fin n) (Fin n) α} (hV : V.BlockTriangular id)
    (hVd : ∀ i, V i i ∈ nonZeroDivisors α) (i j : ℕ) :
    cornerRank (D * V) i j = cornerRank D i j := by
  rw [cornerRank_def, cornerRank_def,
    submatrix_mul_of_injective_right D V _ Subtype.val _ Subtype.val_injective fun a b hab =>
      ⟨⟨a, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp
        (le_of_not_gt fun h => hab (hV h))) b.property⟩, rfl⟩]
  refine rank_mul_eq_left_of_det_mem_nonZeroDivisors _ _ ?_
  -- The subtype order is inherited from `Fin n`, so triangularity for `id ∘ Subtype.val`
  -- supplied by `submatrix` is triangularity for the subtype's identity ranking.
  rw [det_of_isUpperTriangular (hV.submatrix (f := Subtype.val))]
  exact prod_mem fun l _ => hVd l

/-- Left multiplication by an upper triangular matrix whose diagonal entries are
non-zero-divisors preserves every `cornerRank`. -/
theorem cornerRank_mul_eq_right_of_blockTriangular {α : Type*} [CommRing α]
    (D : Matrix (Fin m) (Fin n) α) {U : Matrix (Fin m) (Fin m) α} (hU : U.BlockTriangular id)
    (hUd : ∀ i, U i i ∈ nonZeroDivisors α) (i j : ℕ) :
    cornerRank (U * D) i j = cornerRank D i j := by
  rw [cornerRank_def, cornerRank_def,
    submatrix_mul_of_injective U D _ Subtype.val _ Subtype.val_injective fun a b hab =>
      ⟨⟨b, a.property.trans (Fin.le_iff_val_le_val.mp (le_of_not_gt fun h => hab (hU h)))⟩, rfl⟩]
  refine rank_mul_eq_right_of_det_mem_nonZeroDivisors _ _ ?_
  -- As above, the subtype order is inherited from `Fin m`.
  rw [det_of_isUpperTriangular (hU.submatrix (f := Subtype.val))]
  exact prod_mem fun l _ => hUd l

variable {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜]

/-- For a reduced matrix, `cornerRank R i j` is the number of columns `l < j` whose low is a row
`k ≥ i`. -/
theorem IsColumnReduced.cornerRank_eq_card {R : Matrix (Fin m) (Fin n) 𝕜} (hR : IsColumnReduced R)
    (i j : ℕ) :
    cornerRank R i j = #{l : Fin n | l.val < j ∧ ∃ k : Fin m, i ≤ k.val ∧ low R l = k} := by
  have hf : StrictMono (Subtype.val : {a : Fin m // i ≤ a.val} → Fin m) :=
    Subtype.val_strictMono _
  have hup : IsUpperSet (Set.range (Subtype.val : {a : Fin m // i ≤ a.val} → Fin m)) := by
    rintro a b hab ⟨a', rfl⟩
    exact ⟨⟨b, a'.property.trans (Fin.le_iff_val_le_val.mp hab)⟩, rfl⟩
  rw [cornerRank_def, (hR.submatrix hf hup Subtype.val_injective).rank_eq_card]
  refine Finset.card_bij (fun c _ => c.val) (fun c hc => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun l hl => ?_)
  · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _, c.property, k.val, k.property,
      (low_submatrix_eq_coe_iff hf hup Subtype.val).mp hk.symm⟩
  · obtain ⟨hlj, k, hik, hk⟩ := (mem_filter.mp hl).2
    refine ⟨⟨l, hlj⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [((low_submatrix_eq_coe_iff hf hup Subtype.val (k := ⟨k, hik⟩)).mpr hk)]
    exact WithBot.coe_ne_bot

/-- Adding column `j` to the count of `Matrix.IsColumnReduced.cornerRank_eq_card`. -/
private theorem card_lt_succ_eq {α : Type*} [Zero α] (R : Matrix (Fin m) (Fin n) α) (i : ℕ)
    (j : Fin n) :
    (#{l : Fin n | l.val < j.val + 1 ∧ ∃ k : Fin m, i ≤ k.val ∧ low R l = k} : ℤ) =
      #{l : Fin n | l.val < j.val ∧ ∃ k : Fin m, i ≤ k.val ∧ low R l = k} +
        if ∃ k : Fin m, i ≤ k.val ∧ low R j = k then 1 else 0 := by
  have key : ∀ l : Fin n,
      (if l.val < j.val + 1 ∧ ∃ k : Fin m, i ≤ k.val ∧ low R l = k then (1 : ℤ) else 0) =
        (if l.val < j.val ∧ ∃ k : Fin m, i ≤ k.val ∧ low R l = k then 1 else 0) +
          if l = j then (if ∃ k : Fin m, i ≤ k.val ∧ low R l = k then 1 else 0) else 0 := by
    intro l
    rcases lt_trichotomy l.val j.val with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, Fin.ne_of_lt (Fin.lt_def.mpr h)]
    · simp [Fin.ext h]
    · simp [Fin.ne_of_gt (Fin.lt_def.mpr h), not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **The pairing lemma.** Let `R = D V` with `V` upper triangular with nonzero diagonal and `R`
reduced. Then row `i` is the low of column `j` of `R` if and only if
`r(i, j + 1) - r(i + 1, j + 1) + r(i + 1, j) - r(i, j) = 1`, where `r = cornerRank D`
(Edelsbrunner–Harer, §VII.1, p. 183). -/
theorem low_eq_iff_cornerRank (D : Matrix (Fin m) (Fin n) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜)
    (R : Matrix (Fin m) (Fin n) 𝕜) (hRDV : R = D * V) (hV : V.BlockTriangular id)
    (hVd : ∀ i, V i i ≠ 0) (hR : IsColumnReduced R) (i : Fin m) (j : Fin n) :
    low R j = i ↔
      (cornerRank D i (j + 1) : ℤ) - cornerRank D (i + 1) (j + 1) + cornerRank D (i + 1) j
        - cornerRank D i j = 1 := by
  simp only [← cornerRank_mul_eq_left_of_blockTriangular D hV fun i =>
    mem_nonZeroDivisors_of_ne_zero (hVd i), ← hRDV, hR.cornerRank_eq_card,
    card_lt_succ_eq]
  cases h : low R j with
  | bot => simp
  | coe k =>
    simp only [exists_eq_right', WithBot.coe_eq_coe]
    rw [eq_comm, Fin.ext_iff]
    split_ifs <;> omega

/-- **Independence of the reduction.** Two reductions `R = D V` and `R' = D V'` of the same
matrix, with `V`, `V'` upper triangular with nonzero diagonal and `R`, `R'` reduced, have the same
lows; in particular they have the same zero columns. -/
theorem low_eq_low_of_eq_mul {D : Matrix (Fin m) (Fin n) 𝕜} {V V' : Matrix (Fin n) (Fin n) 𝕜}
    {R R' : Matrix (Fin m) (Fin n) 𝕜} (hRDV : R = D * V) (hV : V.BlockTriangular id)
    (hVd : ∀ i, V i i ≠ 0) (hR : IsColumnReduced R) (hRDV' : R' = D * V')
    (hV' : V'.BlockTriangular id) (hVd' : ∀ i, V' i i ≠ 0) (hR' : IsColumnReduced R') (j : Fin n) :
    low R j = low R' j := by
  have key : ∀ i : Fin m, low R j = i ↔ low R' j = i := fun i =>
    (low_eq_iff_cornerRank D V R hRDV hV hVd hR i j).trans
      (low_eq_iff_cornerRank D V' R' hRDV' hV' hVd' hR' i j).symm
  cases h : low R j with
  | bot =>
    cases h' : low R' j with
    | bot => rfl
    | coe k => exact absurd ((key k).mpr h') (by simp [h])
  | coe k => exact ((key k).mp h).symm

end CornerRank

end Matrix
