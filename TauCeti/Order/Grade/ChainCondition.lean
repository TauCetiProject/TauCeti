/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Grade
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.Preorder.Chain

import TauCeti.Order.Grade
import TauCeti.Order.Grade.Height
import TauCeti.Order.Grade.MaxChain
import TauCeti.Order.Height
import TauCeti.Order.KrullDimension

/-!
# Uniformly graded posets and the δ- and λ-chain conditions

A finite poset `P` of length `ℓ` is *uniformly graded* when all its maximal chains have the same
number of elements, which is then `ℓ + 1`. Stanley splits this condition in two.

* The *δ-chain condition*: every principal lower set `Set.Iic t` is uniformly graded. Equivalently,
  the height rises by exactly one along every covering pair, and this is the case exactly when `P`
  has a grading by `ℕ` with minimal elements in grade zero.
* The *λ-chain condition*: every element lies on a chain of `ℓ + 1` elements. Equivalently, the
  height and the coheight of every element add up to `ℓ`.

A finite poset is uniformly graded exactly when it satisfies both. Neither condition implies the
other: `{a < b} ⊔ {c}` satisfies only the first, and `{a < b < c, d < e < f, d < c}` only the
second. The conditions decide when shifting monotone maps by the height gives all strictly monotone
maps, and so they are visible in the polynomials that count these maps.

## Main definitions

* `TauCeti.IsUniformlyGraded P`: all maximal chains of `P` have the same number of elements.
* `TauCeti.DeltaChainCondition P`: every principal lower set of `P` is uniformly graded.
* `TauCeti.LambdaChainCondition P`: every element of `P` lies on a strict chain of maximal length.

## Main results

* `TauCeti.deltaChainCondition_iff_nonempty_gradeMinOrder`,
  `TauCeti.deltaChainCondition_iff_height_eq_add_one`: the δ-chain condition in terms of gradings
  and in terms of heights.
* `TauCeti.lambdaChainCondition_iff_height_add_coheight`: the λ-chain condition in terms of heights
  and coheights.
* `TauCeti.deltaChainCondition_iff_toNat_height_eq_add_one`,
  `TauCeti.lambdaChainCondition_iff_toNat_height_add_toNat_coheight`: the same two criteria with
  natural-number valued heights.
* `TauCeti.isUniformlyGraded_of_linearOrder`: a linear order is uniformly graded.
* `TauCeti.isUniformlyGraded_iff_forall_ncard_eq`: a poset of length `ℓ` is uniformly graded
  exactly when all its maximal chains have `ℓ + 1` elements.
* `TauCeti.isUniformlyGraded_iff`: a finite poset is uniformly graded exactly when it satisfies the
  δ-chain and the λ-chain condition.
* `TauCeti.IsUniformlyGraded.deltaChainCondition`,
  `TauCeti.IsUniformlyGraded.lambdaChainCondition`: the two conditions for a uniformly graded poset.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15.4. Stanley's
  P-partitions are order-reversing, so his δ-chain condition is about the principal upper sets
  `Set.Ici t`: it is `TauCeti.DeltaChainCondition Pᵒᵈ` here. The λ-chain condition and uniform
  gradedness are the same for `P` and for `Pᵒᵈ`.
-/

public section

namespace TauCeti

open _root_.Order Set

variable (P : Type*)

section Def

variable [Preorder P]

/-- A finite order is **uniformly graded** when all its maximal chains have the same number of
elements. -/
def IsUniformlyGraded : Prop :=
  ∀ ⦃C D : Set P⦄, IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D → C.ncard = D.ncard

/-- The **δ-chain condition** on a finite order: every principal lower set is uniformly graded. -/
def DeltaChainCondition : Prop :=
  ∀ t : P, IsUniformlyGraded (Iic t)

/-- The **λ-chain condition** on a finite order: every element lies on a strict chain whose length
is the length `Order.krullDim P` of the order. -/
def LambdaChainCondition : Prop :=
  ∀ t : P, ∃ p : LTSeries P, t ∈ p ∧ (p.length : WithBot ℕ∞) = krullDim P

variable {P}

/-- All maximal chains of a finite order have the same number of elements. -/
theorem isUniformlyGraded_def :
    IsUniformlyGraded P ↔
      ∀ ⦃C D : Set P⦄, IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D → C.ncard = D.ncard :=
  Iff.rfl

/-- The δ-chain condition says that every principal lower set is uniformly graded. -/
theorem deltaChainCondition_def : DeltaChainCondition P ↔ ∀ t : P, IsUniformlyGraded (Iic t) :=
  Iff.rfl

/-- The λ-chain condition says that every element lies on a strict chain of length
`Order.krullDim P`. -/
theorem lambdaChainCondition_def :
    LambdaChainCondition P ↔
      ∀ t : P, ∃ p : LTSeries P, t ∈ p ∧ (p.length : WithBot ℕ∞) = krullDim P :=
  Iff.rfl

/-- **The λ-chain condition in terms of heights**: every element lies on a strict chain of length
`Order.krullDim P` exactly when the height and the coheight of every element add up to it. -/
theorem lambdaChainCondition_iff_height_add_coheight [Finite P] :
    LambdaChainCondition P ↔ ∀ t : P, ((height t + coheight t : ℕ∞) : WithBot ℕ∞) = krullDim P := by
  refine forall_congr' fun t =>
    ⟨fun ⟨p, ht, hp⟩ => (height_add_coheight_le_krullDim t).antisymm ?_, fun h => ?_⟩
  · obtain ⟨i, rfl⟩ := RelSeries.mem_def.mp ht
    rw [← hp, ← WithBot.coe_natCast, WithBot.coe_le_coe]
    calc (p.length : ℕ∞) = (i : ℕ) + (i.rev : ℕ) := by
          rw [← Nat.cast_add, Fin.val_rev]; congr 1; omega
      _ ≤ _ := add_le_add (index_le_height p i) (rev_index_le_coheight p i)
  · obtain ⟨p, hp, hm⟩ := exists_series_of_height_eq_coe t (natCast_toNat_height t).symm
    obtain ⟨q, hq, hn⟩ := exists_series_of_coheight_eq_coe t (natCast_toNat_coheight t).symm
    refine ⟨p.smash q (hp.trans hq.symm), ?_, ?_⟩
    · exact RelSeries.mem_def.mpr
        ⟨_, (RelSeries.smash_castLE (hp.trans hq.symm) (Fin.last _)).trans hp⟩
    · rw [← h, ← natCast_toNat_height, ← natCast_toNat_coheight, ← hm, ← hn, RelSeries.smash_length]
      norm_cast

/-- The λ-chain condition in an order of length `ℓ`, in natural numbers. -/
theorem lambdaChainCondition_iff_toNat_height_add_toNat_coheight [Finite P] {ℓ : ℕ}
    (hℓ : krullDim P = ℓ) :
    LambdaChainCondition P ↔ ∀ t : P, (height t).toNat + (coheight t).toNat = ℓ := by
  rw [lambdaChainCondition_iff_height_add_coheight]
  refine forall_congr' fun t => ?_
  rw [hℓ, ← natCast_toNat_height t, ← natCast_toNat_coheight t]
  norm_cast

end Def

variable {P}

/-- A linear order is uniformly graded, since its only maximal chain is the whole order. -/
theorem isUniformlyGraded_of_linearOrder [LinearOrder P] : IsUniformlyGraded P :=
  fun C D hC hD => congrArg (fun F : Flag P => (F : Set P).ncard)
    (Subsingleton.elim (.ofIsMaxChain C hC) (.ofIsMaxChain D hD))

/-- **The common size of the maximal chains**: a poset of length `ℓ` is uniformly graded exactly
when all its maximal chains have `ℓ + 1` elements. -/
theorem isUniformlyGraded_iff_forall_ncard_eq [PartialOrder P] {ℓ : ℕ} (hℓ : krullDim P = ℓ) :
    IsUniformlyGraded P ↔ ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = ℓ + 1 := by
  refine ⟨fun h C hC => ?_, fun h C D hC hD => (h C hC).trans (h D hD).symm⟩
  -- extend a strict chain with `ℓ + 1` elements to a maximal chain `D`
  obtain ⟨s, hs, hcard⟩ := le_krullDim_iff_exists_isChain.mp hℓ.ge
  obtain ⟨D, hD, hsD⟩ := (hs.mono_rel fun _ _ => le_of_lt).exists_maxChain
  -- `D` has no more elements, since the finite chains have at most `ℓ + 1` elements
  have hle : D.encard ≤ (ℓ + 1 : ℕ) := by
    refine (encard_le_chainHeight_of_isChain univ D (subset_univ D) hD.isChain).trans
      (chainHeight_le_natCast_iff.mpr fun C _ hC => ?_)
    by_contra! hlt
    obtain ⟨t, htC, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    have hdim := le_krullDim_iff_exists_isChain.mpr
      ⟨t, (hC.mono (Finset.coe_subset.mpr htC)).lt_of_le, ht⟩
    rw [hℓ, Nat.cast_le] at hdim
    omega
  have hDfin : D.Finite := finite_of_encard_le_coe hle
  rw [h hC hD]
  refine le_antisymm ?_ ?_
  · rwa [← hDfin.cast_ncard_eq, Nat.cast_le] at hle
  · rw [← hcard, ← ncard_coe_finset]
    exact ncard_le_ncard hsD hDfin

section Finite

variable [PartialOrder P] [Finite P]

/-- **The δ-chain condition says that `P` is graded**: it holds for a finite poset exactly when the
poset has a grading by `ℕ` with minimal elements in grade zero. -/
theorem deltaChainCondition_iff_nonempty_gradeMinOrder :
    DeltaChainCondition P ↔ Nonempty (GradeMinOrder ℕ P) :=
  (nonempty_gradeMinOrder_iff fun _ => toFinite _).symm

/-- **The δ-chain condition in terms of heights**: it holds for a finite poset exactly when the
height rises by one along every covering pair. -/
theorem deltaChainCondition_iff_height_eq_add_one :
    DeltaChainCondition P ↔ ∀ ⦃s t : P⦄, s ⋖ t → height t = height s + 1 := by
  rw [deltaChainCondition_iff_nonempty_gradeMinOrder]
  refine ⟨fun ⟨_⟩ s t hst => ?_, fun h => ⟨.ofCovBy (fun t => (height t).toNat) ?_ ?_⟩⟩
  · rw [← grade_eq_height, ← grade_eq_height, hst.grade_eq_add_one, Nat.cast_add_one]
  · intro a ha
    simp [height_eq_zero.mpr ha]
  · intro a b hab
    rw [← ENat.natCast_inj, Nat.cast_add_one, natCast_toNat_height, natCast_toNat_height, h hab]

/-- The δ-chain condition in terms of heights, in natural numbers. -/
theorem deltaChainCondition_iff_toNat_height_eq_add_one :
    DeltaChainCondition P ↔ ∀ ⦃s t : P⦄, s ⋖ t → (height t).toNat = (height s).toNat + 1 := by
  rw [deltaChainCondition_iff_height_eq_add_one]
  refine forall₂_congr fun s t => forall_congr' fun _ => ?_
  rw [← natCast_toNat_height t, ← natCast_toNat_height s]
  norm_cast

/-- **A finite poset is uniformly graded exactly when it satisfies the δ-chain and the λ-chain
condition.** -/
theorem isUniformlyGraded_iff :
    IsUniformlyGraded P ↔ DeltaChainCondition P ∧ LambdaChainCondition P := by
  rcases isEmpty_or_nonempty P with hP | hP
  · refine iff_of_true (fun C D _ _ => ?_) ⟨isEmptyElim, isEmptyElim⟩
    rw [Subsingleton.elim C D]
  rw [deltaChainCondition_iff_nonempty_gradeMinOrder, lambdaChainCondition_iff_height_add_coheight]
  constructor
  · intro h
    -- the common number of elements `n + 1` of the maximal chains makes `P` graded of rank `n`
    obtain ⟨C, hC, -⟩ := (IsChain.empty (r := (· ≤ · : P → P → Prop))).exists_maxChain
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      ((ncard_pos (toFinite C)).mpr (hC.nonempty_iff.mp hP)).ne'
    obtain ⟨g, hg⟩ := (forall_isMaxChain_ncard_eq_iff n).mp fun D hD => (h hD hC).trans hn
    refine ⟨⟨g⟩, fun t => (height_add_coheight_le_krullDim t).antisymm ?_⟩
    rw [krullDim_eq_iSup_height_of_nonempty, WithBot.coe_le_coe]
    -- a saturated chain from `t` to a maximal element `m` has `n - grade ℕ t` steps
    obtain ⟨m, htm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : P => True) t trivial
    obtain ⟨s, rfl, rfl⟩ := Order.IsCatenary.exists_covBy_series htm
    have hlen := s.length_eq_grade_last_sub_grade_head
    rw [hg _ (maximal_true.mp hm)] at hlen
    have hco : (s.length : ℕ∞) ≤ coheight s.head :=
      length_le_coheight_head (p := s.map ⟨id, fun h => CovBy.lt h⟩)
    calc ⨆ a : P, height a ≤ (n : ℕ∞) := iSup_le fun a => by
          rw [← grade_eq_height, Nat.cast_le]
          exact grade_le_of_forall_isMax (fun b hb => (hg b hb).le) a
      _ ≤ (grade ℕ s.head : ℕ∞) + s.length := by exact_mod_cast (by omega)
      _ ≤ _ := add_le_add (grade_eq_height _).le hco
  · rintro ⟨⟨g⟩, h⟩ C D hC hD
    -- all maximal elements have grade `Order.krullDim P`
    have hmax {a : P} (ha : IsMax a) : ((grade ℕ a : ℕ∞) : WithBot ℕ∞) = krullDim P := by
      rw [← h a, coheight_eq_zero.mpr ha, add_zero, grade_eq_height]
    obtain ⟨m, -, hm⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : P => True) hP.some trivial
    have key := (forall_isMaxChain_ncard_eq_iff (grade ℕ m)).mpr ⟨g, fun a ha => by
      exact_mod_cast (hmax ha).trans (hmax (maximal_true.mp hm)).symm⟩
    rw [key C hC, key D hD]

/-- A uniformly graded finite poset satisfies the δ-chain condition. -/
theorem IsUniformlyGraded.deltaChainCondition (h : IsUniformlyGraded P) : DeltaChainCondition P :=
  (isUniformlyGraded_iff.mp h).1

/-- A uniformly graded finite poset satisfies the λ-chain condition. -/
theorem IsUniformlyGraded.lambdaChainCondition (h : IsUniformlyGraded P) :
    LambdaChainCondition P :=
  (isUniformlyGraded_iff.mp h).2

end Finite

end TauCeti
