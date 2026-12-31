/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.GroupTheory.FiniteAbelian.SurjectionCount
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient

/-!
# Enlargements of finite abelian `p`-groups

A class `B` of finite abelian `p`-groups is an `s`-*enlargement* of a class `A` if some
surjection from the representative of `B` onto that of `A` has a kernel of order `p ^ s`.
For `p > 1` this happens exactly when `|B| = p ^ s |A|` and the Young diagram of `A` fits in
that of `B`. The `s`-enlargements of `A` therefore form a finite set `E_s(A)`, with at most as
many elements as there are partitions of `log_p |A| + s`.

Enlargements control the surjection counts from a large group. If `X` surjects onto `A` and is
strictly larger, adding to the diagram of `A` one cell of the diagram of `X` gives a
`1`-enlargement `A'` with `|Sur(X, A')| ≥ (p - 1) |Sur(X, A)|`. Iterating, while
`|X| ≥ p ^ s |A|`, some `A' ∈ E_s(A)` has `|Sur(X, A')| ≥ (p - 1) ^ s |Sur(X, A)|`. For an odd
prime this growth beats the number of enlargements, which is how the tails of surjection
moments are dominated in the moment method of Ellenberg–Venkatesh–Westerland.

The inequality concerns the counts only. A fixed surjection `X → A` need not lift through a
given enlargement `A' → A`, contrary to the pointwise claim in the proof of
[EVW, (8.4.1)]. The proof compares the column products of
`TauCeti.FinAbPGroupClass.surjCard_toGroup` for `A` and `A'`. Adding a cell to column `j` of
the target multiplies the factor of column `j` by `p ^ xⱼ - p ^ aⱼ ≥ p - 1`, and the factor of
column `j - 1` by `p ^ xⱼ₋₁ / (p ^ xⱼ₋₁ - p ^ aⱼ) ≥ 1`. The other factors are unchanged.

## Main definitions

* `TauCeti.FinAbPGroupClass.IsEnlargement p s B A`: `B` is an `s`-enlargement of `A`.
* `TauCeti.FinAbPGroupClass.enlargements s A`: the finite set `E_s(A)` of classes of size
  `A.1 + s` whose diagram contains that of `A`.

## Main results

* `TauCeti.FinAbPGroupClass.isEnlargement_iff`: for `p > 1`, `B` is an `s`-enlargement of
  `A` if and only if `B.1 = A.1 + s` and the diagram of `A` is contained in that of `B`.
* `TauCeti.FinAbPGroupClass.mem_enlargements_iff_isEnlargement`: `E_s(A)` consists of the
  `s`-enlargements of `A`.
* `TauCeti.FinAbPGroupClass.card_enlargements_le`: `E_s(A)` has at most as many elements as there
  are partitions of `A.1 + s`.
* `TauCeti.FinAbPGroupClass.enlargements_nonempty`: every class has `s`-enlargements.
* `TauCeti.FinAbPGroupClass.IsEnlargement.trans`: an `s`-enlargement of a `t`-enlargement is an
  `(s + t)`-enlargement.
* `TauCeti.FinAbPGroupClass.mem_enlargements_add`: a member of `E_t(B)` for some `B ∈ E_s(A)` lies
  in `E_{s+t}(A)`.
* `TauCeti.FinAbPGroupClass.isEnlargement_zero_iff`: the only `0`-enlargement of `A` is `A`.
* `TauCeti.FinAbPGroupClass.sub_one_mul_surjCard_le_of_addCell`: if the diagram of `B` is that
  of `A` with an addable cell of the diagram of `X` added, then
  `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`.
* `TauCeti.FinAbPGroupClass.exists_isEnlargement_sub_one_mul_surjCard_le`: **the aggregate
  enlargement inequality**. If `|X| > |A|`, some `1`-enlargement `A'` of `A` satisfies
  `(p - 1) |Sur(X, A)| ≤ |Sur(X, A')|`.
* `TauCeti.FinAbPGroupClass.exists_mem_enlargements_sub_one_pow_mul_surjCard_le`: its iterate. If
  `|X| ≥ p ^ s |A|`, some `A' ∈ E_s(A)` satisfies `(p - 1) ^ s |Sur(X, A)| ≤ |Sur(X, A')|`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), proof of Lemma 8.4.
-/

public section

namespace TauCeti.FinAbPGroupClass

open YoungDiagram Finset Function

attribute [local instance] AddSubgroup.isFiniteRelIndex_of_finiteIndex

variable {p s t : ℕ} {A B C X : FinAbPGroupClass}

/-! ### Enlargements -/

/-- The class `B` is an **`s`-enlargement** of the class `A` if some surjection from the
representative of `B` onto the representative of `A` has a kernel of order `p ^ s`. -/
def IsEnlargement (p s : ℕ) (B A : FinAbPGroupClass) : Prop :=
  ∃ f : toGroup p B →+ toGroup p A, Surjective f ∧ Nat.card f.ker = p ^ s

theorem isEnlargement_def :
    IsEnlargement p s B A ↔
      ∃ f : toGroup p B →+ toGroup p A, Surjective f ∧ Nat.card f.ker = p ^ s :=
  Iff.rfl

/-- The kernel of a surjection between representatives has order `|B| / |A|`. -/
private theorem natCard_ker_mul_pow {f : toGroup p B →+ toGroup p A}
    (hf : Surjective f) : Nat.card f.ker * p ^ A.1 = p ^ B.1 := by
  rw [← card_toGroup p A, ← card_toGroup p B]
  exact AddSubgroup.card_ker_mul_card_of_surjective hf

/-- **Enlargements by diagrams.** For `p > 1`, the class `B` is an `s`-enlargement of `A`
exactly when `B` has size `A.1 + s` and the Young diagram of `A` fits in that of `B`. -/
theorem isEnlargement_iff (hp : 1 < p) :
    IsEnlargement p s B A ↔ B.1 = A.1 + s ∧ ofPartition A.2 ≤ ofPartition B.2 := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · rintro ⟨f, hf, hk⟩
    have h := natCard_ker_mul_pow hf
    rw [hk, ← pow_add] at h
    refine ⟨by rw [← Nat.pow_right_injective hp h, add_comm], ?_⟩
    -- Each column of `A` is at most the column of `B`, by the cotype of the kernel.
    rw [← transpose_le_iff, le_iff_forall_rowLen_le]
    intro j
    rw [rowLen_transpose, rowLen_transpose]
    have hj := pow_colLen_mul_relIndex_of_quotient
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf) j
    exact (Nat.pow_le_pow_iff_right hp).mp
      (hj ▸ Nat.le_mul_of_pos_right _ AddSubgroup.relIndex_pos)
  · rintro ⟨hBA, hle⟩
    obtain ⟨f, hf⟩ := exists_surjective_of_le p hle
    refine ⟨f, hf, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos A.1) ?_⟩
    rw [natCard_ker_mul_pow hf, hBA, pow_add, mul_comm]

/-- An `s`-enlargement of `A` has size `A.1 + s`. -/
theorem IsEnlargement.fst_eq (hp : 1 < p) (h : IsEnlargement p s B A) : B.1 = A.1 + s :=
  ((isEnlargement_iff hp).mp h).1

/-- The diagram of a class is contained in the diagram of each of its enlargements. -/
theorem IsEnlargement.ofPartition_le (hp : 1 < p) (h : IsEnlargement p s B A) :
    ofPartition A.2 ≤ ofPartition B.2 :=
  ((isEnlargement_iff hp).mp h).2

/-- **Composition of enlargements.** An `s`-enlargement of a `t`-enlargement of `A` is an
`(s + t)`-enlargement of `A`. -/
theorem IsEnlargement.trans (hCB : IsEnlargement p s C B) (hBA : IsEnlargement p t B A) :
    IsEnlargement p (s + t) C A := by
  obtain ⟨f, hf, hfk⟩ := hBA
  obtain ⟨g, hg, hgk⟩ := hCB
  refine ⟨f.comp g, by simpa only [AddMonoidHom.coe_comp] using hf.comp hg, ?_⟩
  -- `ker (f ∘ g) = g⁻¹ (ker f)` contains `ker g`, with quotient `ker f`.
  have h := AddSubgroup.relIndex_mul_relIndex ⊥ g.ker (f.ker.comap g) bot_le (g.ker_le_comap _)
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hg, hgk, hfk] at h
  rw [← AddMonoidHom.comap_ker, ← h, pow_add]

/-- Two classes of the same size whose diagrams are nested are equal: the class-level form of
`YoungDiagram.eq_of_ofPartition_le`. -/
private theorem eq_of_fst_eq_of_ofPartition_le (h₁ : B.1 = A.1)
    (h₂ : ofPartition A.2 ≤ ofPartition B.2) : B = A := by
  obtain ⟨n, μ⟩ := B
  obtain ⟨m, ν⟩ := A
  dsimp only at h₁ h₂
  subst h₁
  rw [eq_of_ofPartition_le h₂]

/-- The only `0`-enlargement of a class is the class itself. -/
theorem isEnlargement_zero_iff (hp : 1 < p) : IsEnlargement p 0 B A ↔ B = A := by
  rw [isEnlargement_iff hp, add_zero]
  exact ⟨fun h ↦ eq_of_fst_eq_of_ofPartition_le h.1 h.2, fun h ↦ h ▸ ⟨rfl, le_rfl⟩⟩

/-! ### The finite set of enlargements -/

open Classical in
/-- The finite set `E_s(A)` of the classes of size `A.1 + s` whose diagram contains the diagram
of `A`. For `p > 1` these are the `s`-enlargements of `A`
(`TauCeti.FinAbPGroupClass.mem_enlargements_iff_isEnlargement`). -/
noncomputable def enlargements (s : ℕ) (A : FinAbPGroupClass) : Finset FinAbPGroupClass :=
  ({μ : Nat.Partition (A.1 + s) | ofPartition A.2 ≤ ofPartition μ} : Finset _).map
    (Embedding.sigmaMk (A.1 + s))

@[simp]
theorem mem_enlargements :
    B ∈ enlargements s A ↔ B.1 = A.1 + s ∧ ofPartition A.2 ≤ ofPartition B.2 := by
  classical
  obtain ⟨n, μ⟩ := B
  simp only [enlargements, mem_map, mem_filter, mem_univ, true_and, Embedding.sigmaMk_apply]
  constructor
  · rintro ⟨ν, hν, h⟩
    cases h
    exact ⟨rfl, hν⟩
  · rintro ⟨rfl, hμ⟩
    exact ⟨μ, hμ, rfl⟩

/-- For `p > 1`, the set `E_s(A)` consists of the `s`-enlargements of `A`. -/
theorem mem_enlargements_iff_isEnlargement (hp : 1 < p) :
    B ∈ enlargements s A ↔ IsEnlargement p s B A := by
  rw [mem_enlargements, isEnlargement_iff hp]

/-- There are at most as many `s`-enlargements of `A` as partitions of `A.1 + s`. -/
theorem card_enlargements_le (s : ℕ) (A : FinAbPGroupClass) :
    #(enlargements s A) ≤ Fintype.card (Nat.Partition (A.1 + s)) := by
  classical
  rw [enlargements, card_map]
  exact card_filter_le _ _

@[simp]
theorem enlargements_zero (A : FinAbPGroupClass) : enlargements 0 A = {A} := by
  ext B
  rw [mem_enlargements, add_zero, mem_singleton]
  exact ⟨fun h ↦ eq_of_fst_eq_of_ofPartition_le h.1 h.2, fun h ↦ h ▸ ⟨rfl, le_rfl⟩⟩

/-- Adding an addable cell to the diagram of a class gives the diagram of a class of size one
more. -/
private theorem exists_fst_eq_ofPartition_eq_addCell {c : ℕ × ℕ}
    (hc : (ofPartition A.2).IsAddable c) :
    ∃ B : FinAbPGroupClass, B.1 = A.1 + 1 ∧ ofPartition B.2 = (ofPartition A.2).addCell c := by
  have h : ((ofPartition A.2).addCell c).card = A.1 + 1 := by
    rw [hc.card_addCell, card_ofPartition]
  exact ⟨⟨A.1 + 1, ((ofPartition A.2).addCell c).toPartition h⟩, rfl,
    ofPartition_toPartition h⟩

/-- A member of `E_t(B)` for some `B ∈ E_s(A)` lies in `E_{s+t}(A)`. -/
theorem mem_enlargements_add (hB : B ∈ enlargements s A) (hC : C ∈ enlargements t B) :
    C ∈ enlargements (s + t) A := by
  rw [mem_enlargements] at hB hC ⊢
  exact ⟨by rw [hC.1, hB.1, add_assoc], hB.2.trans hC.2⟩

/-- Every class has `s`-enlargements: for instance, lengthen its largest part by `s`. -/
theorem enlargements_nonempty (s : ℕ) (A : FinAbPGroupClass) : (enlargements s A).Nonempty := by
  induction s with
  | zero => exact ⟨A, by simp⟩
  | succ s ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC₁, hC₂⟩ := exists_fst_eq_ofPartition_eq_addCell (isAddable_zero_rowLen_zero _)
    refine ⟨C, mem_enlargements_add hB (mem_enlargements.mpr ⟨hC₁, ?_⟩)⟩
    rw [hC₂]
    exact le_addCell _ _

/-! ### The aggregate enlargement inequality -/

/-- Moving the lower end of the product of a column factor of
`TauCeti.FinAbPGroupClass.surjCard_toGroup` up by one does not decrease the factor. -/
private theorem colFactor_le_succ (p x : ℕ) {b a : ℕ} (hba : b < a) :
    p ^ (x * b) * ∏ k ∈ Ico b a, (p ^ x - p ^ k) ≤
      p ^ (x * (b + 1)) * ∏ k ∈ Ico (b + 1) a, (p ^ x - p ^ k) := by
  rw [prod_eq_prod_Ico_succ_bot hba, mul_add_one, pow_add, mul_assoc]
  gcongr
  exact Nat.sub_le _ _

/-- Lengthening the target column of a column factor of
`TauCeti.FinAbPGroupClass.surjCard_toGroup` by one, below the source column, multiplies the
factor by at least `p - 1`. -/
private theorem sub_one_mul_colFactor_le {p x b a : ℕ} (hp : 1 ≤ p) (hba : b ≤ a) (hax : a < x) :
    (p - 1) * (p ^ (x * b) * ∏ k ∈ Ico b a, (p ^ x - p ^ k)) ≤
      p ^ (x * b) * ∏ k ∈ Ico b (a + 1), (p ^ x - p ^ k) := by
  rw [prod_Ico_succ_top hba, mul_left_comm, mul_comm (p - 1)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  -- `p - 1 ≤ p ^ a (p - 1) = p ^ (a + 1) - p ^ a ≤ p ^ x - p ^ a`.
  calc p - 1 ≤ p ^ a * (p - 1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)
    _ = p ^ (a + 1) - p ^ a := by rw [Nat.mul_sub, mul_one, pow_succ]
    _ ≤ p ^ x - p ^ a := Nat.sub_le_sub_right (Nat.pow_le_pow_right hp hax) _

/-- **Explicit enlargement inequality.** If the diagram of `B` is that of `A` with an addable cell
of the diagram of `X` added, then `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`. -/
theorem sub_one_mul_surjCard_le_of_addCell (hp : p.Prime) {c : ℕ × ℕ}
    (hc : (ofPartition A.2).IsAddable c) (hcX : c ∈ ofPartition X.2)
    (hB : ofPartition B.2 = (ofPartition A.2).addCell c) :
    (p - 1) * surjCard (toGroup p X) (toGroup p A) ≤ surjCard (toGroup p X) (toGroup p B) := by
  set a := ofPartition A.2
  obtain ⟨r, j⟩ := c
  have hr : r = a.colLen j := hc.fst_eq_colLen
  have hcol (i : ℕ) : (ofPartition B.2).colLen i = if j = i then a.colLen i + 1 else a.colLen i :=
    hB ▸ hc.colLen_addCell i
  -- Compare the two column products over the columns of the larger diagram. Column `j` grows
  -- by a factor of at least `p - 1`, and no other column factor decreases.
  have hNA : a.rowLen 0 ≤ (ofPartition B.2).rowLen 0 :=
    rowLen_le_of_le (hB ▸ le_addCell a (r, j)) 0
  have hj : j < (ofPartition B.2).rowLen 0 := by
    have : (r, j) ∈ ofPartition B.2 := hB ▸ mem_addCell_self a (r, j)
    exact mem_iff_lt_rowLen.mp ((ofPartition B.2).up_left_mem (Nat.zero_le r) le_rfl this)
  rw [surjCard_toGroup hp X A hNA, surjCard_toGroup hp X B le_rfl,
    ← mul_prod_erase _ _ (mem_range.mpr hj), ← mul_prod_erase _ _ (mem_range.mpr hj), ← mul_assoc]
  refine Nat.mul_le_mul ?_ (prod_le_prod fun i hi ↦ ?_)
  · -- Column `j` gains the factor `p ^ xⱼ - p ^ aⱼ`.
    rw [hcol, hcol, ite_eq_left rfl, ite_eq_right (by omega)]
    exact sub_one_mul_colFactor_le hp.one_lt.le (a.colLen_anti _ _ (Nat.le_succ j))
      (hr ▸ mem_iff_lt_colLen.mp hcX)
  · rw [hcol, hcol, ite_eq_right (Ne.symm (ne_of_mem_erase hi))]
    split_ifs with hij'
    · -- Column `j - 1` loses the factor `p ^ xⱼ₋₁ - p ^ aⱼ` and gains `p ^ xⱼ₋₁`.
      subst hij'
      exact colFactor_le_succ p _ (hr ▸ mem_iff_lt_colLen.mp (hc.mem_left rfl))
    · exact le_rfl

/-- **Aggregate enlargement inequality.** If `X` is larger than `A`, some `1`-enlargement `A'`
of `A` receives at least `p - 1` times as many surjections from `X` as `A` does:
`(p - 1) |Sur(X, A)| ≤ |Sur(X, A')|`. When `X` surjects onto `A`, one may take for `A'` the
diagram of `A` with one cell of the diagram of `X` added
(`TauCeti.FinAbPGroupClass.sub_one_mul_surjCard_le_of_addCell`). -/
theorem exists_isEnlargement_sub_one_mul_surjCard_le (hp : p.Prime) (h : A.1 < X.1) :
    ∃ B, IsEnlargement p 1 B A ∧
      (p - 1) * surjCard (toGroup p X) (toGroup p A) ≤ surjCard (toGroup p X) (toGroup p B) := by
  set a := ofPartition A.2
  by_cases hax : a ≤ ofPartition X.2
  · -- The diagram of `X` is strictly larger, so it has a cell addable to the diagram of `A`.
    have hxa : ¬ ofPartition X.2 ≤ a := fun hxa ↦ by
      have h' := congrArg YoungDiagram.card (le_antisymm hax hxa)
      rw [card_ofPartition, card_ofPartition] at h'
      omega
    obtain ⟨c, hcX, hc⟩ := exists_isAddable_of_not_le hxa
    obtain ⟨B, hB₁, hB₂⟩ := exists_fst_eq_ofPartition_eq_addCell hc
    exact ⟨B, (isEnlargement_iff hp.one_lt).mpr ⟨hB₁, hB₂ ▸ le_addCell _ _⟩,
      sub_one_mul_surjCard_le_of_addCell hp hc hcX hB₂⟩
  · -- There are no surjections onto `A`, and every class has a `1`-enlargement.
    obtain ⟨B, hB₁, hB₂⟩ := exists_fst_eq_ofPartition_eq_addCell (isAddable_zero_rowLen_zero a)
    have h0 : surjCard (toGroup p X) (toGroup p A) = 0 := by
      rwa [← Nat.le_zero, ← not_lt, surjCard_toGroup_pos_iff hp]
    refine ⟨B, (isEnlargement_iff hp.one_lt).mpr ⟨hB₁, hB₂ ▸ le_addCell _ _⟩, ?_⟩
    rw [h0, mul_zero]
    exact Nat.zero_le _

/-- **Iterated enlargement inequality.** If `|X| ≥ p ^ s |A|`, some `s`-enlargement `A'` of `A`
receives at least `(p - 1) ^ s` times as many surjections from `X` as `A` does:
`(p - 1) ^ s |Sur(X, A)| ≤ |Sur(X, A')|` for some `A' ∈ E_s(A)`. -/
theorem exists_mem_enlargements_sub_one_pow_mul_surjCard_le (hp : p.Prime) (h : A.1 + s ≤ X.1) :
    ∃ B ∈ enlargements s A,
      (p - 1) ^ s * surjCard (toGroup p X) (toGroup p A) ≤
        surjCard (toGroup p X) (toGroup p B) := by
  induction s with
  | zero => exact ⟨A, by simp⟩
  | succ s ih =>
    obtain ⟨B, hB, hle⟩ := ih (by omega)
    have hBX : B.1 < X.1 := by rw [(mem_enlargements.mp hB).1]; omega
    obtain ⟨C, hC, hle'⟩ := exists_isEnlargement_sub_one_mul_surjCard_le hp hBX
    refine ⟨C, mem_enlargements_add hB ((mem_enlargements_iff_isEnlargement hp.one_lt).mpr hC), ?_⟩
    rw [pow_succ, mul_comm _ (p - 1), mul_assoc]
    exact (Nat.mul_le_mul_left _ hle).trans hle'

end TauCeti.FinAbPGroupClass
