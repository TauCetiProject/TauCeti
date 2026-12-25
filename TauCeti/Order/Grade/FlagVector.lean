/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.Defs
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.Order.Chain
import TauCeti.Order.Grade.Height

/-!
# Flag f-vectors, flag h-vectors and rank-selected subposets

Let `P` be a poset graded by `ℕ`. For a finite set `S : Finset ℕ` of grades, the **flag f-vector**
`flagF P S` counts the chains of `P` whose set of grades is `S`, and the **flag h-vector** is
`flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. By subset inversion, the flag f-vector is
recovered from the flag h-vector by `flagF P S = ∑_{T ⊆ S} flagH P T`
(`TauCeti.flagF_eq_sum_flagH`).

For a finite set `S : Finset ℕ` of grades, the **rank-selected subposet** `TauCeti.RankSelect P S`
is `{t : P // grade ℕ t ∈ S}` with the induced order. In a bounded poset with minimal elements in
grade zero, inserting `0` or `grade ℕ ⊤` into `S` does not change `flagF`, so `flagF P S` depends
only on `S ∩ Ioo 0 (grade ℕ ⊤)` for `S ⊆ {0, …, grade ℕ ⊤}`, and `flagH P S` vanishes whenever
`0 ∈ S` or `grade ℕ ⊤ ∈ S`. Moreover, for `S ⊆ {0, …, grade ℕ ⊤}`, the chains of `P` with grade
set `S` are precisely the maximal chains of `RankSelect P S`, so `flagF P S` counts the maximal
chains `Flag (RankSelect P S)` (`TauCeti.flagF_eq_natCard_flag`).

## Main definitions

* `TauCeti.flagF P S`: the flag f-vector of `P` at `S`.
* `TauCeti.flagH P S`: the flag h-vector of `P` at `S`.
* `TauCeti.RankSelect P S`: the rank-selected subposet `{t : P // grade ℕ t ∈ S}`.

## Main results

* `TauCeti.flagF_eq_natCard_subtype`: the flag f-vector at `S` is the number of chains with grade
  set `S` in any subposet that contains every element with grade in `S`.
* `TauCeti.flagF_eq_sum_flagH`: `flagF P S = ∑_{T ⊆ S} flagH P T` in `ℤ`.
* `TauCeti.flagH_eq_of_forall_flagF_eq_sum`: if `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`,
  then `flagH P S = γ S`. A count `flagF P T` of objects whose descent set lies in `T` thus
  makes `flagH P S` the count of those whose descent set is exactly `S`.
* `OrderIso.flagF_eq`, `OrderIso.flagH_eq`: isomorphic `ℕ`-graded posets with minimal elements in
  grade zero have the same flag f- and h-vectors.
* `TauCeti.flagF_insert_zero`, `TauCeti.flagF_insert_grade_top`, `TauCeti.flagF_eq_inter_Ioo`:
  inserting `0` or `grade ℕ ⊤` does not change `flagF`.
* `TauCeti.flagH_eq_zero_of_zero_mem`, `TauCeti.flagH_eq_zero_of_grade_top_mem`,
  `TauCeti.flagH_eq_zero_of_not_subset_Ioo`: `flagH` vanishes when `0` or `grade ℕ ⊤` lies in `S`.
* `TauCeti.isMaxChain_rankSelect_iff`, `TauCeti.flagF_eq_natCard_flag`: for `S ⊆ {0, …, grade ℕ ⊤}`,
  `flagF P S` is the number of maximal chains of `RankSelect P S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13.
-/

public section

namespace TauCeti

open Finset

section FlagVectors

variable (P : Type*) [PartialOrder P] [GradeOrder ℕ P]

/-- The **flag f-vector** of `P`: `flagF P S` is the number of chains of `P` whose set of grades
is `S`. -/
noncomputable def flagF (S : Finset ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S}

/-- The **flag h-vector** of `P`: `flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`. -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ)

theorem flagH_def (S : Finset ℕ) :
    flagH P S = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (flagF P T : ℤ) := by rw [flagH]

/-- The flag f-vector counts the chains whose set of grades is `S`. -/
theorem flagF_eq_natCard (S : Finset ℕ) :
    flagF P S = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S} := by
  rw [flagF]

/-- The flag f-vector at `S` is the number of chains with grade set `S` in any subposet of `P` that
contains every element with grade in `S`. Grades are taken in `P`. -/
theorem flagF_eq_natCard_subtype {p : P → Prop} {S : Finset ℕ} (h : ∀ x : P, grade ℕ x ∈ S → p x) :
    flagF P S = Nat.card {C : Finset {x // p x} //
      IsChain (· ≤ ·) (C : Set {x // p x}) ∧
        C.image (fun x : {x // p x} => grade ℕ (x : P)) = S} := by
  classical
  have hp {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = S) :
      ∀ x ∈ C, p x := fun x hx => h x (hC.2 ▸ mem_image_of_mem _ hx)
  rw [flagF_eq_natCard]
  refine (Nat.card_congr (((Equiv.finsetSubtypeComm p).subtypeEquiv fun C => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtype hp))).symm
  have hC : (Equiv.finsetSubtypeComm p C : Finset P) = C.map (Function.Embedding.subtype p) := rfl
  rw [hC, coe_map, map_eq_image, image_image]
  exact and_congr (IsChain.image_embedding_iff (φ := OrderEmbedding.subtype p)).symm Iff.rfl

/-- The empty chain is the unique chain of `P` with empty grade set. -/
@[simp]
theorem flagF_empty : flagF P ∅ = 1 := by
  rw [flagF_eq_natCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨∅, by simp, by simp⟩⟩⟩
  have hA : A.val = ∅ := Finset.image_eq_empty.1 A.property.2
  have hB : B.val = ∅ := Finset.image_eq_empty.1 B.property.2
  rw [hA, hB]

/-- The flag h-vector at the empty set of grades is `1`. -/
@[simp]
theorem flagH_empty : flagH P ∅ = 1 := by
  simp [flagH_def]

/-- **The flag h-vector inverts the flag f-vector over subsets.** If `γ` is a function of finite
sets of grades with `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`, then `flagH P S = γ S`. -/
theorem flagH_eq_of_forall_flagF_eq_sum {S : Finset ℕ} (γ : Finset ℕ → ℤ)
    (h : ∀ T ⊆ S, (flagF P T : ℤ) = ∑ U ∈ T.powerset, γ U) : flagH P S = γ S := by
  rw [flagH_def, (sum_subset_eq_iff γ fun T => ∑ U ∈ T.powerset, γ U).1 (fun _ => rfl) S]
  exact sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT), smul_eq_mul]

/-- **The flag f-vector is the subset sum of the flag h-vector** [Stanley, EC1 (3.53)]:
`flagF P S = ∑_{T ⊆ S} flagH P T`. -/
theorem flagF_eq_sum_flagH (S : Finset ℕ) :
    (flagF P S : ℤ) = ∑ T ∈ S.powerset, flagH P T :=
  (sum_subset_eq_iff (flagH P) (fun T => (flagF P T : ℤ))).2
    (fun T => by simpa only [smul_eq_mul] using flagH_def P T) S

/-- An order isomorphism that preserves grades preserves the flag f-vector. -/
theorem _root_.OrderIso.flagF_eq_of_grade_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [GradeOrder ℕ P] [GradeOrder ℕ Q] (e : P ≃o Q) (hgrade : ∀ x, grade ℕ (e x) = grade ℕ x)
    (S : Finset ℕ) : flagF P S = flagF Q S := by
  classical
  rw [flagF_eq_natCard, flagF_eq_natCard]
  refine Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun C => ?_)
  rw [Equiv.finsetCongr_apply, coe_map, map_eq_image, image_image]
  refine and_congr IsChain.image_iso_iff.symm ?_
  have hcomp : grade ℕ ∘ ⇑e.toEquiv.toEmbedding = grade ℕ := funext hgrade
  rw [hcomp]

/-- An order isomorphism that preserves grades preserves the flag h-vector. -/
theorem _root_.OrderIso.flagH_eq_of_grade_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [GradeOrder ℕ P] [GradeOrder ℕ Q] (e : P ≃o Q) (hgrade : ∀ x, grade ℕ (e x) = grade ℕ x)
    (S : Finset ℕ) : flagH P S = flagH Q S := by
  simp only [flagH_def, e.flagF_eq_of_grade_eq hgrade]

/-- An order isomorphism between `ℕ`-graded posets with minimal elements in grade zero preserves the
flag f-vector. -/
theorem _root_.OrderIso.flagF_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] (e : P ≃o Q) (S : Finset ℕ) :
    flagF P S = flagF Q S :=
  e.flagF_eq_of_grade_eq e.grade_apply S

/-- An order isomorphism between `ℕ`-graded posets with minimal elements in grade zero preserves the
flag h-vector. -/
theorem _root_.OrderIso.flagH_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] (e : P ≃o Q) (S : Finset ℕ) :
    flagH P S = flagH Q S :=
  e.flagH_eq_of_grade_eq e.grade_apply S

/-- If `u` is comparable with every element of `P` and is the unique element of its grade, then
inserting `grade ℕ u` into `S` does not change `flagF P S`. -/
private theorem flagF_insert_grade_eq {u : P} (hcomp : ∀ x : P, u ≤ x ∨ x ≤ u)
    (huniq : ∀ x : P, grade ℕ x = grade ℕ u → x = u) (S : Finset ℕ) :
    flagF P (insert (grade ℕ u) S) = flagF P S := by
  classical
  by_cases hu : grade ℕ u ∈ S
  · rw [insert_eq_of_mem hu]
  rw [flagF_eq_natCard, flagF_eq_natCard]
  symm
  refine Nat.card_congr
    { toFun := fun C => ⟨insert u C.val, ?_, ?_⟩
      invFun := fun D => ⟨D.val.erase u, D.property.1.mono (by simp), ?_⟩
      left_inv := fun C => Subtype.ext (erase_insert fun h =>
        hu (C.property.2 ▸ mem_image_of_mem _ h))
      right_inv := fun D => Subtype.ext (insert_erase ?_) }
  · rw [coe_insert]
    exact C.property.1.insert fun x _ _ => hcomp x
  · rw [image_insert, C.property.2]
  · ext k
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, ⟨hxu, hxD⟩, rfl⟩
      have hk := D.property.2 ▸ mem_image_of_mem (grade ℕ) hxD
      exact (mem_insert.1 hk).resolve_left fun h => hxu (huniq x h)
    · intro hk
      obtain ⟨x, hxD, rfl⟩ := mem_image.1 (D.property.2.symm ▸ mem_insert_of_mem hk)
      exact ⟨x, ⟨fun h => hu (h ▸ hk), hxD⟩, rfl⟩
  · obtain ⟨x, hxD, hx⟩ := mem_image.1 (D.property.2.symm ▸ mem_insert_self (grade ℕ u) S)
    exact huniq x hx ▸ hxD

/-- If `a ∈ S` and inserting `a` leaves `flagF P` unchanged on subsets of `S.erase a`, then
`flagH P S = 0`. -/
private theorem flagH_eq_zero_of_insert_eq {S : Finset ℕ} {a : ℕ} (ha : a ∈ S)
    (h : ∀ T ⊆ S.erase a, flagF P (insert a T) = flagF P T) : flagH P S = 0 := by
  have hS : insert a (S.erase a) = S := insert_erase ha
  have ha' : a ∉ S.erase a := notMem_erase a S
  have hdisj : Disjoint (S.erase a).powerset ((S.erase a).powerset.image (insert a)) :=
    disjoint_left.2 fun T hT hT' => by
      obtain ⟨U, -, rfl⟩ := mem_image.1 hT'
      exact ha' (mem_powerset.1 hT (mem_insert_self a U))
  have hinj : Set.InjOn (insert a) ((S.erase a).powerset : Set (Finset ℕ)) :=
    fun T hT U hU hTU => by
      have hTa : a ∉ T := fun hm => ha' (mem_powerset.1 hT hm)
      have hUa : a ∉ U := fun hm => ha' (mem_powerset.1 hU hm)
      simpa [erase_insert hTa, erase_insert hUa] using congrArg (·.erase a) hTU
  rw [flagH_def, ← hS, powerset_insert, sum_union hdisj, sum_image hinj, ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  have hTsub : T ⊆ S.erase a := mem_powerset.1 hT
  have hTa : a ∉ T := fun hm => ha' (hTsub hm)
  have hsdiff : insert a (S.erase a) \ T = insert a (insert a (S.erase a) \ insert a T) := by
    rw [sdiff_insert, insert_erase (mem_sdiff.2 ⟨mem_insert_self a _, hTa⟩)]
  have hnotmem : a ∉ insert a (S.erase a) \ insert a T := fun hm =>
    (mem_sdiff.1 hm).2 (mem_insert_self a T)
  rw [h T hTsub, hsdiff, card_insert_of_notMem hnotmem, pow_succ, mul_neg_one, neg_mul,
    neg_add_cancel]

/-- In a poset with a top element, `flagF P S` vanishes whenever `S` contains a number larger than
`grade ℕ ⊤`. -/
theorem flagF_eq_zero_of_grade_top_lt [OrderTop P] {S : Finset ℕ}
    (hS : ∃ a ∈ S, grade ℕ (⊤ : P) < a) : flagF P S = 0 := by
  rw [flagF_eq_natCard, Nat.card_eq_zero]
  refine Or.inl ⟨fun C => ?_⟩
  obtain ⟨a, haS, ha⟩ := hS
  obtain ⟨x, -, rfl⟩ := mem_image.1 (C.property.2.symm ▸ haS)
  exact ha.not_ge (grade_mono le_top)

/-- In a poset with a top element, inserting `grade ℕ ⊤` does not change `flagF`. -/
@[simp]
theorem flagF_insert_grade_top [OrderTop P] (S : Finset ℕ) :
    flagF P (insert (grade ℕ (⊤ : P)) S) = flagF P S :=
  flagF_insert_grade_eq P (u := (⊤ : P)) (fun _ => Or.inr le_top)
    (fun x hx => by
      by_contra hne
      exact (grade_strictMono (lt_top_iff_ne_top.2 hne)).ne hx) S

/-- In a poset with a top element, `flagH P S = 0` whenever `grade ℕ ⊤ ∈ S`. -/
theorem flagH_eq_zero_of_grade_top_mem [OrderTop P] {S : Finset ℕ}
    (htop : grade ℕ (⊤ : P) ∈ S) : flagH P S = 0 :=
  flagH_eq_zero_of_insert_eq P htop fun T _ => flagF_insert_grade_top P T

end FlagVectors

section FlagVectorsMin

variable (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P]

/-- In a poset with a bottom element of grade zero, inserting `0` does not change `flagF`. -/
@[simp]
theorem flagF_insert_zero [OrderBot P] (S : Finset ℕ) :
    flagF P (insert 0 S) = flagF P S := by
  simpa only [grade_bot, Nat.bot_eq_zero] using
    flagF_insert_grade_eq P (u := (⊥ : P)) (fun _ => Or.inl bot_le)
      (fun x hx => grade_eq_bot_iff.1 (by simpa only [grade_bot] using hx)) S

/-- In a bounded poset with minimal elements in grade zero, for `S ⊆ {0, …, grade ℕ ⊤}`, the flag
f-vector at `S` equals the flag f-vector at `S ∩ Ioo 0 (grade ℕ ⊤)`. -/
theorem flagF_eq_inter_Ioo [BoundedOrder P] {S : Finset ℕ}
    (hS : ∀ a ∈ S, a ≤ grade ℕ (⊤ : P)) :
    flagF P S = flagF P (S ∩ Ioo 0 (grade ℕ (⊤ : P))) := by
  set T := S ∩ Ioo 0 (grade ℕ (⊤ : P))
  have h1 : insert 0 (insert (grade ℕ (⊤ : P)) S) = insert 0 (insert (grade ℕ (⊤ : P)) T) := by
    ext a
    simp only [T, mem_insert, mem_inter, mem_Ioo]
    constructor
    · rintro (rfl | rfl | ha)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases h0 : a = 0
        · exact Or.inl h0
        · by_cases hn : a = grade ℕ (⊤ : P)
          · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr ⟨ha, Nat.pos_of_ne_zero h0, (hS a ha).lt_of_ne hn⟩)
    · rintro (rfl | rfl | ⟨ha, -⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ha)
  have h2 := congrArg (flagF P) h1
  simpa only [flagF_insert_zero, flagF_insert_grade_top] using h2

/-- In a poset with a bottom element of grade zero, `flagH P S = 0` whenever `0 ∈ S`. -/
theorem flagH_eq_zero_of_zero_mem [OrderBot P] {S : Finset ℕ} (h0 : 0 ∈ S) :
    flagH P S = 0 :=
  flagH_eq_zero_of_insert_eq P h0 fun T _ => flagF_insert_zero P T

/-- In a bounded poset with minimal elements in grade zero, for `S ⊆ {0, …, grade ℕ ⊤}`,
`flagH P S = 0` unless `S ⊆ Ioo 0 (grade ℕ ⊤)`. -/
theorem flagH_eq_zero_of_not_subset_Ioo [BoundedOrder P] {S : Finset ℕ}
    (hS : ∀ a ∈ S, a ≤ grade ℕ (⊤ : P)) (hnot : ¬S ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagH P S = 0 := by
  obtain ⟨a, haS, ha⟩ := not_subset.1 hnot
  rw [mem_Ioo] at ha
  have hle := hS a haS
  by_cases h0 : a = 0
  · exact flagH_eq_zero_of_zero_mem P (h0 ▸ haS)
  · have htop : a = grade ℕ (⊤ : P) := by omega
    exact flagH_eq_zero_of_grade_top_mem P (htop ▸ haS)

end FlagVectorsMin

section RankSelect

/-- The **rank-selected subposet** `P_S = {t : P // grade ℕ t ∈ S}` of a poset graded by `ℕ`,
carrying the induced order. -/
abbrev RankSelect (P : Type*) [Preorder P] [GradeOrder ℕ P] (S : Finset ℕ) : Type _ :=
  {t : P // grade ℕ t ∈ S}

/-- Every chain in a rank-selected subposet `RankSelect P S` is finite, because the grade is
injective on it and takes values in the finite set `S`. -/
theorem _root_.IsChain.finite_rankSelect {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {S : Finset ℕ} {C : Set (RankSelect P S)} (hC : IsChain (· ≤ ·) C) : C.Finite :=
  Set.Finite.of_finite_image (S.finite_toSet.subset fun _ ⟨x, _, hx⟩ => hx ▸ x.property)
    (hC.injOn_of_strictMonoOn
      ((grade_strictMono.comp (Subtype.val_strictMono _)).strictMonoOn C))

variable (P : Type*) [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P]

/-- Every finite chain `C` in `RankSelect P S` missing a grade `k ∈ S` with `k ≤ grade ℕ ⊤` can be
strictly extended by an element of `RankSelect P S` of grade `k`. -/
private theorem exists_comparable_grade_eq {S : Finset ℕ} {C : Finset (RankSelect P S)}
    (hC : IsChain (· ≤ ·) (C : Set (RankSelect P S))) {k : ℕ} (hk : k ≤ grade ℕ (⊤ : P))
    (hkC : k ∉ C.image (fun x : RankSelect P S => grade ℕ (x : P))) :
    ∃ z : P, grade ℕ z = k ∧ ∀ x ∈ C, (x : P) ≤ z ∨ z ≤ (x : P) := by
  classical
  let A : Finset (RankSelect P S) := C.filter fun x => grade ℕ (x : P) < k
  let B : Finset (RankSelect P S) := C.filter fun x => k < grade ℕ (x : P)
  have hA_bound : ∃ a : P, grade ℕ a ≤ k ∧ (∀ x ∈ A, (x : P) ≤ a) ∧
      (a = ⊥ ∨ ∃ x ∈ A, (x : P) = a) := by
    rcases A.eq_empty_or_nonempty with hA | hA
    · exact ⟨⊥, by simp, fun x hx => absurd hx (by simp [hA]), Or.inl rfl⟩
    · obtain ⟨x, hxA, hxmax⟩ := (hC.mono (coe_subset.2 (filter_subset _ C))).exists_isGreatest
        A.finite_toSet (coe_nonempty.2 hA)
      exact ⟨x, (mem_filter.1 hxA).2.le, fun y hy => hxmax hy, Or.inr ⟨x, hxA, rfl⟩⟩
  have hB_bound : ∃ b : P, k ≤ grade ℕ b ∧ (∀ y ∈ B, b ≤ (y : P)) ∧
      (b = ⊤ ∨ ∃ y ∈ B, (y : P) = b) := by
    rcases B.eq_empty_or_nonempty with hB | hB
    · exact ⟨⊤, hk, fun y hy => absurd hy (by simp [hB]), Or.inl rfl⟩
    · obtain ⟨y, hyB, hymin⟩ := (hC.mono (coe_subset.2 (filter_subset _ C))).exists_isLeast
        B.finite_toSet (coe_nonempty.2 hB)
      exact ⟨y, (mem_filter.1 hyB).2.le, fun z hz => hymin hz, Or.inr ⟨y, hyB, rfl⟩⟩
  obtain ⟨a, hak, hAa, ha_cases⟩ := hA_bound
  obtain ⟨b, hkb, hBb, hb_cases⟩ := hB_bound
  have hab : a ≤ b := by
    rcases ha_cases with rfl | ⟨x, hxA, rfl⟩
    · exact bot_le
    · rcases hb_cases with rfl | ⟨y, hyB, rfl⟩
      · exact le_top
      · exact (hC.total (mem_filter.1 hxA).1 (mem_filter.1 hyB).1).elim id fun hyx =>
          absurd ((grade_mono (Subtype.coe_le_coe.2 hyx)).trans_lt (mem_filter.1 hxA).2)
            (mem_filter.1 hyB).2.not_gt
  obtain ⟨z, ⟨haz, hzb⟩, hz⟩ := exists_mem_Icc_grade_eq hab hak hkb
  refine ⟨z, hz, fun x hxC => ?_⟩
  rcases lt_or_gt_of_ne (fun h => hkC (mem_image.2 ⟨x, hxC, h⟩)) with hlt | hgt
  · exact Or.inl ((hAa x (mem_filter.2 ⟨hxC, hlt⟩)).trans haz)
  · exact Or.inr (hzb.trans (hBb x (mem_filter.2 ⟨hxC, hgt⟩)))

/-- In a bounded poset graded by `ℕ` with minimal elements in grade zero, for
`S ⊆ {0, …, grade ℕ ⊤}`, a finite subset `C` of `RankSelect P S` is a maximal chain of
`RankSelect P S` if and only if `C` is a chain whose set of grades is `S`. -/
theorem isMaxChain_rankSelect_iff {S : Finset ℕ} (hS : ∀ a ∈ S, a ≤ grade ℕ (⊤ : P))
    (C : Finset (RankSelect P S)) :
    IsMaxChain (· ≤ ·) (C : Set (RankSelect P S)) ↔
      IsChain (· ≤ ·) (C : Set (RankSelect P S)) ∧
        C.image (fun x : RankSelect P S => grade ℕ (x : P)) = S := by
  classical
  refine ⟨fun hC => ⟨hC.isChain, Subset.antisymm
    (fun k hk => by obtain ⟨x, -, rfl⟩ := mem_image.1 hk; exact x.property) fun k hk => ?_⟩,
    fun ⟨hch, himg⟩ => ⟨hch, fun D hD hCD => Set.Subset.antisymm hCD fun x hxD => ?_⟩⟩
  · by_contra hkC
    obtain ⟨z, hz, hcomp⟩ := exists_comparable_grade_eq P hC.isChain (hS k hk) hkC
    let z' : RankSelect P S := ⟨z, hz ▸ hk⟩
    have hmem (x : RankSelect P S) :
        x ∈ Flag.ofIsMaxChain (C : Set (RankSelect P S)) hC ↔ x ∈ C := by
      rw [← SetLike.mem_coe, Flag.coe_ofIsMaxChain, mem_coe]
    have hzC : z' ∈ C := (hmem z').1 <|
      (Flag.mem_iff_forall_le_or_ge (s := .ofIsMaxChain (C : Set (RankSelect P S)) hC)).2
        fun x hx => (hcomp x ((hmem x).1 hx)).symm
    exact hkC (mem_image.2 ⟨z', hzC, hz⟩)
  · have hximg : grade ℕ (x : P) ∈ C.image (fun y : RankSelect P S => grade ℕ (y : P)) := by
      rw [himg]; exact x.property
    obtain ⟨y, hyC, hyx⟩ := mem_image.1 hximg
    have hxy := hD.injOn_of_strictMonoOn
      ((grade_strictMono.comp (Subtype.val_strictMono _)).strictMonoOn D) (hCD hyC) hxD hyx
    exact hxy ▸ hyC

/-- **Stanley's maximal-chain description of the flag f-vector**: in a bounded poset graded by `ℕ`
with minimal elements in grade zero, for `S ⊆ {0, …, grade ℕ ⊤}`, `flagF P S` is the number of
maximal chains of the rank-selected subposet `RankSelect P S`. -/
theorem flagF_eq_natCard_flag {S : Finset ℕ} (hS : ∀ a ∈ S, a ≤ grade ℕ (⊤ : P)) :
    flagF P S = Nat.card (Flag (RankSelect P S)) := by
  classical
  rw [flagF_eq_natCard_subtype P (p := fun x => grade ℕ x ∈ S) fun _ h => h]
  refine Nat.card_congr
    { toFun := fun C => Flag.ofIsMaxChain (C.val : Set (RankSelect P S))
        ((isMaxChain_rankSelect_iff P hS C.val).2 C.property)
      invFun := fun f => ⟨f.maxChain.isChain.finite_rankSelect.toFinset,
        (isMaxChain_rankSelect_iff P hS _).1 (by simpa using f.maxChain)⟩
      left_inv := fun C => Subtype.ext (by ext x; simp)
      right_inv := fun f => SetLike.coe_injective (by simp) }

end RankSelect

end TauCeti
