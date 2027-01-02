/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.GroupTheory.FiniteAbelian.SurjectionCount

import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Combinatorics.Young.Covers
import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient
import TauCeti.GroupTheory.Index.Comap
import TauCeti.Order.Grade

/-!
# Enlargements of finite abelian `p`-groups

An **`s`-enlargement** of a finite abelian `p`-group `A` is a finite abelian `p`-group `B` with a
surjection `B → A` whose kernel has order `p ^ s`. In terms of partitions, `B` has `s` more cells
than `A` and its Young diagram contains that of `A`, so `A` has finitely many classes of
`s`-enlargements, at most the number of partitions of `log_p |A| + s`.

Enlargements control the number of surjections from a large group. If `X` has order at least
`p ^ s |A|`, then some `s`-enlargement `B` of `A` satisfies
`(p - 1) p ^ s |Sur(X, A)| ≤ p |Sur(X, B)|`. The surjections onto `A` are thus exponentially
outnumbered by those onto its enlargements, while the number of enlargements grows
subexponentially. Applied to a random group `X`, this
bounds the contribution of large groups to the expected number of surjections onto `A` by the
expected numbers of surjections onto the finitely many enlargements of `A`.

The inequality compares the total numbers of surjections. For a fixed surjection `B → A`, a given
surjection `X → A` need not lift to `B`: this fails for `X = B = ℤ/9 × ℤ/3` and `A = (ℤ/3)²`.

One cell at a time, if the diagram of `B` is that of `A` with an addable cell of the diagram of `X`
added, then `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`. Iterating gives an `s`-enlargement `B` with
`(p - 1) ^ s |Sur(X, A)| ≤ |Sur(X, B)|`, the growth used by Ellenberg–Venkatesh–Westerland.

## Main definitions

* `TauCeti.FinAbPGroupClass.IsEnlargement p s B A`: `B` is an `s`-enlargement of `A`.
* `TauCeti.FinAbPGroupClass.enlargements s A`: the finite set of classes of `s`-enlargements of
  `A`, which does not depend on the prime `p`.

## Main results

* `TauCeti.FinAbPGroupClass.isEnlargement_iff`: the description of enlargements by diagrams,
  for `p > 1`.
* `TauCeti.FinAbPGroupClass.IsEnlargement.trans`, `TauCeti.FinAbPGroupClass.mem_enlargements_add`:
  enlargements compose, and the numbers of added cells add up.
* `TauCeti.FinAbPGroupClass.card_enlargements_le`: there are at most as many classes of
  `s`-enlargements of `A` as partitions of `log_p |A| + s`.
* `TauCeti.FinAbPGroupClass.tendsto_inv_pow_mul_sum_enlargements`: for bounded weights `M`, the
  sums `p ^ (-s) ∑_B M(B)` over the `s`-enlargements `B` of `A` tend to zero.
* `TauCeti.FinAbPGroupClass.exists_isEnlargement_mul_pow_mul_surjCard_le`: the growth of the
  number of surjections along some enlargement.
* `TauCeti.FinAbPGroupClass.sub_one_mul_surjCard_le_of_addCell`: the growth of the number of
  surjections when one given cell is added.
* `TauCeti.FinAbPGroupClass.exists_isEnlargement_sub_one_mul_surjCard_le`: if `|X| > |A|`, some
  `1`-enlargement `B` of `A` satisfies `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`.
* `TauCeti.FinAbPGroupClass.exists_mem_enlargements_sub_one_pow_mul_surjCard_le`: the iterate, with
  the factor `(p - 1) ^ s` for `s`-enlargements.
* `TauCeti.FinAbPGroupClass.pow_mul_surjCard_le_two_mul_sum_enlargements`: the resulting bound for
  `|Sur(X, A)|` by a sum over all `s`-enlargements of `A`.
* `TauCeti.FinAbPGroupClass.exists_finset_surjCard_le_mul_average`: the number of surjections from
  a large group onto `A` is an arbitrarily small multiple of the average number of surjections
  onto the members of a finite set of classes.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Lemma 8.4 and its
  proof, for odd `p` and with the growth factor `(p - 1) ^ s`.
-/

public section

namespace TauCeti.FinAbPGroupClass

open YoungDiagram

attribute [local instance] AddSubgroup.isFiniteRelIndex_of_finiteIndex

variable {p s t : ℕ} {A B C X : FinAbPGroupClass}

/-! ### Enlargements -/

/-- The class `B` is an `s`-enlargement of the class `A` if some surjective homomorphism from the
representative of `B` to that of `A` has a kernel of order `p ^ s`. -/
def IsEnlargement (p s : ℕ) (B A : FinAbPGroupClass) : Prop :=
  ∃ f : toGroup p B →+ toGroup p A, Function.Surjective f ∧ Nat.card f.ker = p ^ s

theorem isEnlargement_def : IsEnlargement p s B A ↔
    ∃ f : toGroup p B →+ toGroup p A, Function.Surjective f ∧ Nat.card f.ker = p ^ s :=
  Iff.rfl

/-- An `s`-enlargement of `A` has order `p ^ s |A|`. -/
theorem IsEnlargement.natCard_toGroup (h : IsEnlargement p s B A) :
    Nat.card (toGroup p B) = p ^ s * Nat.card (toGroup p A) := by
  obtain ⟨f, hf, hker⟩ := h
  rw [← hker, AddSubgroup.card_ker_mul_card_of_surjective hf]

/-- The partition of an `s`-enlargement has `s` more cells. -/
theorem IsEnlargement.fst_eq (hp : 1 < p) (h : IsEnlargement p s B A) : B.1 = A.1 + s := by
  have h' := h.natCard_toGroup
  rw [card_toGroup, card_toGroup, ← pow_add] at h'
  rw [Nat.pow_right_injective hp h', Nat.add_comm]

/-- **Enlargements and Young diagrams.** For `p > 1`, the class `B` is an `s`-enlargement of `A`
exactly when its diagram has `s` more cells than that of `A` and contains it, that is, no column of
`A` is longer than the corresponding column of `B`. -/
theorem isEnlargement_iff (hp : 1 < p) :
    IsEnlargement p s B A ↔ B.1 = A.1 + s ∧ ofPartition A.2 ≤ ofPartition B.2 := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun h ↦ ⟨h.fst_eq hp, ?_⟩, ?_⟩
  · obtain ⟨f, hf, -⟩ := h
    -- Each column of `A` is at most the column of `B`, by the cotype of the kernel.
    rw [← transpose_le_iff, le_iff_forall_rowLen_le]
    intro j
    rw [rowLen_transpose, rowLen_transpose]
    have hj := pow_colLen_mul_relIndex_of_quotient
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf) j
    exact (Nat.pow_le_pow_iff_right hp).1 (hj ▸ Nat.le_mul_of_pos_right _ AddSubgroup.relIndex_pos)
  · rintro ⟨hB, hle⟩
    obtain ⟨f, hf⟩ := exists_surjective_of_le p hle
    refine ⟨f, hf, Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := toGroup p A)) ?_⟩
    rw [AddSubgroup.card_ker_mul_card_of_surjective hf, card_toGroup, card_toGroup, hB, pow_add,
      mul_comm]

/-- The diagram of a class is contained in the diagram of each of its enlargements. -/
theorem IsEnlargement.ofPartition_le (hp : 1 < p) (h : IsEnlargement p s B A) :
    ofPartition A.2 ≤ ofPartition B.2 :=
  ((isEnlargement_iff hp).1 h).2

/-- An `s`-enlargement of a `t`-enlargement is an `(s + t)`-enlargement. -/
theorem IsEnlargement.trans (hCB : IsEnlargement p s C B) (hBA : IsEnlargement p t B A) :
    IsEnlargement p (s + t) C A := by
  obtain ⟨f, hf, hfker⟩ := hCB
  obtain ⟨g, hg, hgker⟩ := hBA
  refine ⟨g.comp f, hg.comp hf, ?_⟩
  rw [← AddMonoidHom.comap_ker, AddSubgroup.natCard_comap, hfker, f.range_eq_top.2 hf, top_inf_eq,
    hgker, pow_add]

/-- The only `0`-enlargement of `A` is `A` itself. -/
@[simp]
theorem isEnlargement_zero_iff (hp : 1 < p) : IsEnlargement p 0 B A ↔ B = A := by
  rw [← nonempty_addEquiv_toGroup_iff hp]
  refine ⟨fun ⟨f, hf, hker⟩ ↦ ⟨AddEquiv.ofBijective f ⟨?_, hf⟩⟩, fun ⟨e⟩ ↦
    ⟨e.toAddMonoidHom, e.surjective, ?_⟩⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, ← AddSubgroup.card_eq_one, hker, pow_zero]
  · rw [pow_zero, AddSubgroup.card_eq_one, AddMonoidHom.ker_eq_bot_iff]
    exact e.injective

/-! ### The finite set of enlargements -/

open scoped Classical in
/-- The finite set of the classes of `s`-enlargements of `A`: the partitions with `s` more cells
whose Young diagram contains that of `A`. -/
noncomputable def enlargements (s : ℕ) (A : FinAbPGroupClass) : Finset FinAbPGroupClass :=
  (Finset.univ.filter fun μ : (A.1 + s).Partition ↦ ofPartition A.2 ≤ ofPartition μ).map
    (.sigmaMk (A.1 + s))

open scoped Classical in
/-- The defining equality of `enlargements`, for rewriting sums and cardinalities. -/
theorem enlargements_def (s : ℕ) (A : FinAbPGroupClass) : enlargements s A =
    (Finset.univ.filter fun μ : (A.1 + s).Partition ↦ ofPartition A.2 ≤ ofPartition μ).map
      (.sigmaMk (A.1 + s)) := (rfl)

@[simp]
theorem mem_enlargements :
    B ∈ enlargements s A ↔ B.1 = A.1 + s ∧ ofPartition A.2 ≤ ofPartition B.2 := by
  obtain ⟨n, μ⟩ := B
  simp only [enlargements, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.sigmaMk_apply]
  constructor
  · rintro ⟨μ', hμ', h⟩
    cases h
    exact ⟨rfl, hμ'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨μ, h, rfl⟩

/-- For `p > 1`, the members of `enlargements s A` are the `s`-enlargements of `A`. -/
theorem mem_enlargements_iff_isEnlargement (hp : 1 < p) :
    B ∈ enlargements s A ↔ IsEnlargement p s B A := by
  rw [mem_enlargements, isEnlargement_iff hp]

/-- A `t`-enlargement of an `s`-enlargement of `A` is an `(s + t)`-enlargement of `A`. -/
theorem mem_enlargements_add (hB : B ∈ enlargements s A) (hC : C ∈ enlargements t B) :
    C ∈ enlargements (s + t) A := by
  rw [mem_enlargements] at hB hC ⊢
  exact ⟨by rw [hC.1, hB.1, add_assoc], hB.2.trans hC.2⟩

/-- The number of classes of `s`-enlargements of `A` is at most the number of partitions of
`log_p |A| + s`. -/
theorem card_enlargements_le (s : ℕ) (A : FinAbPGroupClass) :
    (enlargements s A).card ≤ Fintype.card (A.1 + s).Partition := by
  rw [enlargements, Finset.card_map]
  exact Finset.card_le_univ _

/-- The only `0`-enlargement of `A` is `A` itself. -/
@[simp]
theorem enlargements_zero (A : FinAbPGroupClass) : enlargements 0 A = {A} := by
  ext B
  rw [mem_enlargements_iff_isEnlargement one_lt_two, isEnlargement_zero_iff one_lt_two,
    Finset.mem_singleton]

/-- Between `A` and a larger diagram `μ` there is an `s`-enlargement of `A`, for every `s` that
the number of cells of `μ` allows. -/
private theorem exists_mem_enlargements_le {μ : YoungDiagram} (hA : ofPartition A.2 ≤ μ)
    (hs : A.1 + s ≤ μ.card) : ∃ B ∈ enlargements s A, ofPartition B.2 ≤ μ := by
  obtain ⟨ν, hν, hcard⟩ := hA.exists_mem_Icc_grade_eq (k := A.1 + s)
    (by rw [grade_eq_card, card_ofPartition]; exact Nat.le_add_right _ _) (by rwa [grade_eq_card])
  rw [grade_eq_card] at hcard
  refine ⟨⟨A.1 + s, ν.toPartition hcard⟩, mem_enlargements.2 ⟨rfl, ?_⟩, ?_⟩
  · rw [ofPartition_toPartition]
    exact hν.1
  · rw [ofPartition_toPartition]
    exact hν.2

/-- Every class has `s`-enlargements, for every `s`. -/
@[simp]
theorem enlargements_nonempty (s : ℕ) (A : FinAbPGroupClass) : (enlargements s A).Nonempty := by
  -- Join the diagram of `A` with a single row of `|A| + s` cells.
  let r := ofPartition (Nat.Partition.indiscrete (A.1 + s))
  obtain ⟨B, hB, -⟩ := exists_mem_enlargements_le (A := A) (s := s) (μ := ofPartition A.2 ⊔ r)
    le_sup_left <| calc
      A.1 + s = r.card := (card_ofPartition _).symm
      _ ≤ _ := Finset.card_le_card (cells_subset_iff.2 le_sup_right)
  exact ⟨B, hB⟩

open Filter in
open scoped ENNReal Topology in
/-- **Enlargements grow subexponentially.** Let `p > 1` and let `M` be a bounded weight on the
classes. Then `p ^ (-s) ∑_B M(B) → 0` as `s → ∞`, where `B` runs over the `s`-enlargements of
`A`. -/
theorem tendsto_inv_pow_mul_sum_enlargements (hp : 1 < p) {M : FinAbPGroupClass → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hM : ∀ B, M B ≤ C) (A : FinAbPGroupClass) :
    Tendsto (fun s ↦ ((p : ℝ≥0∞) ^ s)⁻¹ * ∑ B ∈ enlargements s A, M B) atTop (𝓝 0) := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.2 (one_pos.trans hp)
  have hx : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 hp₀)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have h := ENNReal.Tendsto.mul_const (b := C)
    (ENNReal.tendsto_ofReal (tendsto_card_partition_add_mul_pow hx A.1)) (.inr hC)
  rw [ENNReal.ofReal_zero, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun s ↦ ?_
  have hsum : ∑ B ∈ enlargements s A, M B ≤ Fintype.card (s + A.1).Partition * C := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun B _ ↦ hM B).trans ?_
    rw [nsmul_eq_mul, Nat.add_comm s]
    gcongr
    exact card_enlargements_le s A
  calc _ ≤ ((p : ℝ≥0∞) ^ s)⁻¹ * (Fintype.card (s + A.1).Partition * C) := by gcongr
    _ = _ := by
      simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos (pow_pos hp₀ s),
        mul_left_comm, mul_assoc]

/-! ### Growth of the number of surjections -/

/-- If `X` maps onto an `s`-enlargement `B` of `A`, then
`(p - 1) p ^ s |Sur(X, A)| ≤ p |Sur(X, B)|`. -/
theorem IsEnlargement.mul_pow_mul_surjCard_le (hp : p.Prime) (h : IsEnlargement p s B A)
    (hX : 0 < surjCard (toGroup p X) (toGroup p B)) :
    (p - 1) * p ^ s * surjCard (toGroup p X) (toGroup p A) ≤
      p * surjCard (toGroup p X) (toGroup p B) := by
  obtain ⟨hB, hAB⟩ := (isEnlargement_iff hp.one_lt).1 h
  simpa [hB] using mul_pow_mul_surjCard_toGroup_le hp hAB ((surjCard_toGroup_pos_iff hp X B).1 hX)

/-- **The aggregate enlargement inequality.** If `X` has order at least `p ^ s |A|`, then some
`s`-enlargement `B` of `A` satisfies `(p - 1) p ^ s |Sur(X, A)| ≤ p |Sur(X, B)|`. For `s = 1` this
says `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`. -/
theorem exists_isEnlargement_mul_pow_mul_surjCard_le (hp : p.Prime) (hs : A.1 + s ≤ X.1) :
    ∃ B, IsEnlargement p s B A ∧ (p - 1) * p ^ s * surjCard (toGroup p X) (toGroup p A) ≤
      p * surjCard (toGroup p X) (toGroup p B) := by
  rcases Nat.eq_zero_or_pos (surjCard (toGroup p X) (toGroup p A)) with h | h
  · obtain ⟨B, hB⟩ := enlargements_nonempty s A
    exact ⟨B, (mem_enlargements_iff_isEnlargement hp.one_lt).1 hB, by
      rw [h, mul_zero]; exact zero_le⟩
  obtain ⟨B, hB, hBX⟩ := exists_mem_enlargements_le ((surjCard_toGroup_pos_iff hp X A).1 h)
    (by rwa [card_ofPartition])
  rw [mem_enlargements_iff_isEnlargement hp.one_lt] at hB
  exact ⟨B, hB, hB.mul_pow_mul_surjCard_le hp ((surjCard_toGroup_pos_iff hp X B).2 hBX)⟩

/-- **Adding one cell.** If the diagram of `B` is that of `A` with an addable cell of the diagram of
`X` added, then `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`. -/
theorem sub_one_mul_surjCard_le_of_addCell (hp : p.Prime) {c : ℕ × ℕ}
    (hc : (ofPartition A.2).IsAddable c) (hcX : c ∈ ofPartition X.2)
    (hB : ofPartition B.2 = (ofPartition A.2).addCell c) :
    (p - 1) * surjCard (toGroup p X) (toGroup p A) ≤ surjCard (toGroup p X) (toGroup p B) := by
  rcases Nat.eq_zero_or_pos (surjCard (toGroup p X) (toGroup p A)) with h | h
  · rw [h, mul_zero]
    exact Nat.zero_le _
  have hAX := (surjCard_toGroup_pos_iff hp X A).1 h
  have hBX : ofPartition B.2 ≤ ofPartition X.2 := by
    rw [hB]
    exact addCell_le_iff.2 ⟨hAX, hcX⟩
  have hcard : B.1 - A.1 = 1 := by
    rw [← card_ofPartition B.2, hB, hc.card_addCell, card_ofPartition, Nat.add_sub_cancel_left]
  have hle := mul_pow_mul_surjCard_toGroup_le hp (hB ▸ le_addCell _ c) hBX
  rw [hcard, pow_one, mul_comm (p - 1) p, mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left hle hp.pos

/-- **The aggregate enlargement inequality for one cell.** If `X` is larger than `A`, some
`1`-enlargement `B` of `A` satisfies `(p - 1) |Sur(X, A)| ≤ |Sur(X, B)|`. When `X` surjects onto
`A`, one may take for `B` the diagram of `A` with any addable cell of the diagram of `X` added
(`TauCeti.FinAbPGroupClass.sub_one_mul_surjCard_le_of_addCell`). -/
theorem exists_isEnlargement_sub_one_mul_surjCard_le (hp : p.Prime) (h : A.1 < X.1) :
    ∃ B, IsEnlargement p 1 B A ∧
      (p - 1) * surjCard (toGroup p X) (toGroup p A) ≤ surjCard (toGroup p X) (toGroup p B) := by
  obtain ⟨B, hB, hle⟩ := exists_isEnlargement_mul_pow_mul_surjCard_le (s := 1) hp h
  rw [pow_one, mul_comm (p - 1) p, mul_assoc] at hle
  exact ⟨B, hB, Nat.le_of_mul_le_mul_left hle hp.pos⟩

/-- **Iterated enlargement inequality.** If `X` has order at least `p ^ s |A|`, some `s`-enlargement
`B` of `A` satisfies `(p - 1) ^ s |Sur(X, A)| ≤ |Sur(X, B)|`. -/
theorem exists_mem_enlargements_sub_one_pow_mul_surjCard_le (hp : p.Prime) (h : A.1 + s ≤ X.1) :
    ∃ B ∈ enlargements s A,
      (p - 1) ^ s * surjCard (toGroup p X) (toGroup p A) ≤
        surjCard (toGroup p X) (toGroup p B) := by
  induction s with
  | zero => exact ⟨A, by simp⟩
  | succ s ih =>
    obtain ⟨B, hB, hle⟩ := ih (by omega)
    have hBX : B.1 < X.1 := by rw [(mem_enlargements.1 hB).1]; omega
    obtain ⟨C, hC, hle'⟩ := exists_isEnlargement_sub_one_mul_surjCard_le hp hBX
    refine ⟨C, mem_enlargements_add hB ((mem_enlargements_iff_isEnlargement hp.one_lt).2 hC), ?_⟩
    rw [pow_succ, mul_comm _ (p - 1), mul_assoc]
    exact (Nat.mul_le_mul_left _ hle).trans hle'

/-- **Domination by enlargements.** If `X` has order at least `p ^ s |A|`, then `p ^ s` times the
number of surjections from `X` onto `A` is at most twice the number of surjections from `X` onto
all the `s`-enlargements of `A`. -/
theorem pow_mul_surjCard_le_two_mul_sum_enlargements (hp : p.Prime) (hs : A.1 + s ≤ X.1) :
    p ^ s * surjCard (toGroup p X) (toGroup p A) ≤
      2 * ∑ B ∈ enlargements s A, surjCard (toGroup p X) (toGroup p B) := by
  obtain ⟨B, hB, hle⟩ := exists_isEnlargement_mul_pow_mul_surjCard_le hp hs
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (Finset.single_le_sum
    (f := fun B ↦ surjCard (toGroup p X) (toGroup p B)) (fun _ _ ↦ Nat.zero_le _)
    ((mem_enlargements_iff_isEnlargement hp.one_lt).2 hB)))
  -- Cancel `p - 1`, using `p ≤ 2 (p - 1)`.
  have hp₂ := hp.two_le
  refine Nat.le_of_mul_le_mul_left (c := p - 1) ?_ (by omega)
  calc (p - 1) * (p ^ s * surjCard (toGroup p X) (toGroup p A))
      ≤ p * surjCard (toGroup p X) (toGroup p B) := by rwa [← mul_assoc]
    _ ≤ (p - 1) * 2 * surjCard (toGroup p X) (toGroup p B) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_assoc _ _ _

/-- **Finite domination of the surjections from large groups.** Let `p` be a prime and `ε > 0`.
For every class `A` there are a bound `c` and a finite nonempty set `M` of classes such that every
`X` with `|X| > c` has at most `ε` times as many surjections onto `A` as it has on average onto
the members of `M`. -/
theorem exists_finset_surjCard_le_mul_average (hp : p.Prime) (A : FinAbPGroupClass) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ℕ) (M : Finset FinAbPGroupClass), M.Nonempty ∧
      ∀ X : FinAbPGroupClass, c < Nat.card (toGroup p X) →
        (surjCard (toGroup p X) (toGroup p A) : ℝ) ≤
          ε * ((∑ B ∈ M, (surjCard (toGroup p X) (toGroup p B) : ℝ)) / M.card) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := one_pos.trans hp₁
  -- Choose `s` with `p(s + log_p |A|) p ^ (-s) < ε / 2`, where `p(n)` is the partition number.
  have hx : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 hp₀)]
    exact inv_lt_one_of_one_lt₀ hp₁
  obtain ⟨s, hs⟩ :=
    ((tendsto_card_partition_add_mul_pow hx A.1).eventually_lt_const (half_pos hε)).exists
  refine ⟨p ^ (A.1 + s), enlargements s A, enlargements_nonempty s A, fun X hX ↦ ?_⟩
  rw [card_toGroup, Nat.pow_lt_pow_iff_right hp.one_lt] at hX
  have h : (p : ℝ) ^ s * surjCard (toGroup p X) (toGroup p A) ≤
      2 * ∑ B ∈ enlargements s A, (surjCard (toGroup p X) (toGroup p B) : ℝ) := by
    exact_mod_cast pow_mul_surjCard_le_two_mul_sum_enlargements hp hX.le
  have hcard : ((enlargements s A).card : ℝ) ≤ ε / 2 * (p : ℝ) ^ s := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hp₀ s), Nat.add_comm] at hs
    exact (Nat.cast_le.2 (card_enlargements_le s A)).trans hs.le
  rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.2 (enlargements_nonempty s A).card_pos)]
  calc (surjCard (toGroup p X) (toGroup p A) : ℝ) * (enlargements s A).card
      ≤ surjCard (toGroup p X) (toGroup p A) * (ε / 2 * (p : ℝ) ^ s) := by gcongr
    _ = ε / 2 * ((p : ℝ) ^ s * surjCard (toGroup p X) (toGroup p A)) := by ring
    _ ≤ ε / 2 * (2 * ∑ B ∈ enlargements s A, (surjCard (toGroup p X) (toGroup p B) : ℝ)) := by
        gcongr
    _ = _ := by ring

end TauCeti.FinAbPGroupClass
