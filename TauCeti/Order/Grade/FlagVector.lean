/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.Data.Finset.Sort
import TauCeti.Order.Grade
import TauCeti.Order.Chain

/-!
# Flag f-vectors and flag h-vectors of graded posets

Let `P` be a poset graded by `ℕ`. For a finite set `S : Finset ℕ` of grades, the **flag f-vector**
`flagF P S` counts the chains of `P` whose set of grades is `S`, and the **flag h-vector** is
`flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

If `P` has a greatest element, of grade `n`, then `flagF P S = 0` as soon as `S` has an element
larger than `n` (`TauCeti.flagF_eq_zero_of_grade_top_lt`), and for finite `P` with minimal elements
of grade `0` this is the only case in which it vanishes (`TauCeti.flagF_eq_zero_iff`). The flag
h-vector need not vanish at such `S`: each element of `S` larger than `n` contributes a factor `-1`
(`TauCeti.flagH_eq_neg_one_pow_mul_flagH_filter`).

## Main definitions

* `TauCeti.flagF P S`: the flag f-vector of `P` at `S`.
* `TauCeti.flagH P S`: the flag h-vector of `P` at `S`.

## Main results

* `TauCeti.flagF_eq_natCard_subtype`: the flag f-vector at `S` is the number of chains with grade
  set `S` in any subposet that contains every element with grade in `S`.
* `TauCeti.flagF_eq_natCard_monotone`: the flag f-vector at `S` is the number of weakly increasing
  sequences whose grades are the elements of `S` in increasing order.
* `TauCeti.flagF_singleton`, `TauCeti.flagF_pair`: at one grade the flag f-vector counts elements,
  and at two grades it counts pairs `x < y`.
* `TauCeti.flagH_singleton`, `TauCeti.flagH_pair`: the flag h-vector at one and at two grades, in
  terms of the flag f-vector.
* `TauCeti.flagH_eq_of_forall_flagF_eq_sum`: if `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`,
  then `flagH P S = γ S`. A count `flagF P T` of objects whose descent set lies in `T` thus
  makes `flagH P S` the count of those whose descent set is exactly `S`.
* `OrderIso.flagF_eq`, `OrderIso.flagH_eq`: the flag vectors are invariant under order
  isomorphisms that preserve the grade.
* `TauCeti.sum_powerset_flagH`: `∑_{T ⊆ S} flagH P T = flagF P S`.
* `TauCeti.flagF_insert_grade`: adding the grade of an element comparable to all others, for example
  `⊥` or `⊤`, does not change the flag f-vector.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13.
* `OrderIso.flagF_eq` and `OrderIso.flagH_eq` are adapted from `flagF_eq_of_orderIso` and
  `flagH_eq_of_orderIso` in `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache 2.0, by Colin Defant), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
* `TauCeti.sum_powerset_flagH` is adapted from the lemma of the same name in
  `EnumerativeCombinatorics/Poset/Eulerian/ABIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
* C. Defant, [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  `EnumerativeCombinatorics/Poset/Eulerian/PolygonFaces.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). The statements of
  `flagF_singleton` and `flagF_pair`, and `flagH_singleton` and `flagH_pair` with their proofs, are
  adapted from there.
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

/-- The flag f-vector at a set `S` with `k` elements counts the weakly increasing sequences of `k`
elements of `P` whose grades are the elements of `S` in increasing order. -/
theorem flagF_eq_natCard_monotone {S : Finset ℕ} {k : ℕ} (h : #S = k) :
    flagF P S =
      Nat.card {x : Fin k → P // Monotone x ∧ ∀ i, grade ℕ (x i) = S.orderEmbOfFin h i} := by
  classical
  have hmono (C : Set P) : StrictMonoOn (grade ℕ) C := grade_strictMono.strictMonoOn C
  have himage {x : Fin k → P} (hx : ∀ i, grade ℕ (x i) = S.orderEmbOfFin h i) :
      (univ.image x).image (grade ℕ) = S := by
    simpa only [image_image, Function.comp_def, hx] using S.image_orderEmbOfFin_univ h
  rw [flagF_eq_natCard]
  refine (Nat.card_eq_of_bijective (fun x => ⟨univ.image x.val,
    by simpa using x.property.1.isChain_range, himage x.property.2⟩) ⟨fun x y hxy => ?_, ?_⟩).symm
  · -- A chain has at most one element of each grade.
    have hC := x.property.1.isChain_range.injOn_of_strictMonoOn (hmono _)
    refine Subtype.ext (funext fun i => hC (Set.mem_range_self i) ?_ ?_)
    · simpa using congrArg (y.val i ∈ ·.val) hxy
    · rw [x.property.2, y.property.2]
  · rintro ⟨C, hC, hCS⟩
    have hex (i : Fin k) : ∃ x ∈ C, grade ℕ x = S.orderEmbOfFin h i :=
      mem_image.1 (hCS ▸ S.orderEmbOfFin_mem h i)
    choose x hxC hx using hex
    refine ⟨⟨x, fun i j hij => ?_, hx⟩, Subtype.ext ?_⟩
    · rw [hC.le_iff_le_of_strictMonoOn (hmono _) (hxC i) (hxC j), hx, hx]
      exact (S.orderEmbOfFin h).monotone hij
    · exact (image_eq_image_iff_of_injOn (hC.injOn_of_strictMonoOn (hmono _))
        (image_subset_iff.2 fun i _ => hxC i) Subset.rfl).1 ((himage hx).trans hCS.symm)

/-- The empty chain is the unique chain of `P` with empty grade set. -/
@[simp]
theorem flagF_empty : flagF P ∅ = 1 := by
  rw [flagF_eq_natCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨∅, by simp, by simp⟩⟩⟩
  have hA : A.val = ∅ := Finset.image_eq_empty.1 A.property.2
  have hB : B.val = ∅ := Finset.image_eq_empty.1 B.property.2
  rw [hA, hB]

variable {P} in
/-- The flag f-vector vanishes at every set of grades with an element larger than the grade
of `⊤`. -/
theorem flagF_eq_zero_of_grade_top_lt [OrderTop P] {S : Finset ℕ} {k : ℕ} (hk : k ∈ S)
    (h : grade ℕ (⊤ : P) < k) : flagF P S = 0 := by
  rw [flagF_eq_natCard, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨C, _, hC⟩ => ?_⟩
  obtain ⟨x, -, rfl⟩ := mem_image.1 (hC ▸ hk)
  exact h.not_ge (grade_mono le_top)

/-- If `P` has a greatest element, the elements of `S` larger than its grade only change the sign
of the flag h-vector at `S`. In particular `flagH P {k} = -1` for every `k` larger than the grade
of `⊤`. -/
theorem flagH_eq_neg_one_pow_mul_flagH_filter [OrderTop P] (S : Finset ℕ) :
    flagH P S = (-1) ^ #{k ∈ S | grade ℕ (⊤ : P) < k} *
      flagH P {k ∈ S | k ≤ grade ℕ (⊤ : P)} := by
  rw [flagH_def, flagH_def, mul_sum]
  refine (sum_subset (powerset_mono.2 (filter_subset _ S)) fun T hT hT' => ?_).symm.trans
    (sum_congr rfl fun T hT => ?_)
  · -- The omitted subsets have an element larger than the grade of `⊤`.
    obtain ⟨k, hk, hk'⟩ := not_subset.1 (mt mem_powerset.2 hT')
    have hlt : grade ℕ (⊤ : P) < k :=
      not_le.1 fun h => hk' (mem_filter.2 ⟨mem_powerset.1 hT hk, h⟩)
    rw [flagF_eq_zero_of_grade_top_lt hk hlt, Nat.cast_zero, mul_zero]
  · have hcard : #(S \ T) = #{k ∈ S | grade ℕ (⊤ : P) < k} +
        #({k ∈ S | k ≤ grade ℕ (⊤ : P)} \ T) := by
      rw [← card_union_of_disjoint (by grind [disjoint_left])]
      congr 1
      grind
    rw [hcard, pow_add, mul_assoc]

/-- The flag h-vector at the empty set of grades is `1`. -/
@[simp]
theorem flagH_empty : flagH P ∅ = 1 := by
  simp [flagH_def]

variable {P} in
/-- **Adding the grade of a cone point does not change the flag f-vector.** If `x` is comparable to
every element of `P`, then `flagF P (S ∪ {grade x}) = flagF P S`: when `grade x ∉ S`, adding `x`
turns the chains with grade set `S` into the chains with grade set `S ∪ {grade x}`. -/
theorem flagF_insert_grade {x : P} (hx : ∀ y : P, y ≤ x ∨ x ≤ y) (S : Finset ℕ) :
    flagF P (insert (grade ℕ x) S) = flagF P S := by
  classical
  by_cases hS : grade ℕ x ∈ S
  · rw [insert_eq_self.2 hS]
  -- `x` is the only element of its grade.
  have hu : ∀ y : P, grade ℕ y = grade ℕ x → y = x := fun y hy =>
    (hx y).elim (fun h => h.eq_of_not_lt fun h' => (grade_strictMono h').ne hy)
      fun h => (h.eq_of_not_lt fun h' => (grade_strictMono h').ne hy.symm).symm
  have hmem : ∀ {C : Finset P}, grade ℕ x ∈ C.image (grade ℕ) → x ∈ C := fun h => by
    obtain ⟨y, hy, hyx⟩ := mem_image.1 h
    exact hu y hyx ▸ hy
  rw [flagF_eq_natCard, flagF_eq_natCard]
  refine Nat.card_congr
    { toFun := fun ⟨C, hC, hCS⟩ => ⟨C.erase x, hC.mono (by simp), ?_⟩
      invFun := fun ⟨C, hC, hCS⟩ => ⟨insert x C, ?_, by rw [image_insert, hCS]⟩
      left_inv := fun ⟨C, _, hCS⟩ =>
        Subtype.ext (insert_erase (hmem (hCS.symm ▸ mem_insert_self (grade ℕ x) S)))
      right_inv := fun ⟨C, _, hCS⟩ =>
        Subtype.ext (erase_insert fun h => hS (hCS ▸ mem_image_of_mem (grade ℕ) h)) }
  · ext i
    have hi : i ∈ C.image (grade ℕ) ↔ i = grade ℕ x ∨ i ∈ S := by rw [hCS, mem_insert]
    simp only [mem_image, mem_erase] at hi ⊢
    constructor
    · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
      exact (hi.1 ⟨y, hy, rfl⟩).resolve_left fun h => hyx (hu y h)
    · intro hiS
      obtain ⟨y, hy, rfl⟩ := hi.2 (Or.inr hiS)
      exact ⟨y, ⟨fun h => hS (h ▸ hiS), hy⟩, rfl⟩
  · rw [coe_insert]
    exact hC.insert fun y _ _ => (hx y).symm

/-- **The flag h-vector inverts the flag f-vector over subsets.** If `γ` is a function of finite
sets of grades with `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`, then `flagH P S = γ S`. -/
theorem flagH_eq_of_forall_flagF_eq_sum {S : Finset ℕ} (γ : Finset ℕ → ℤ)
    (h : ∀ T ⊆ S, (flagF P T : ℤ) = ∑ U ∈ T.powerset, γ U) : flagH P S = γ S := by
  rw [flagH_def, (sum_subset_eq_iff γ fun T => ∑ U ∈ T.powerset, γ U).1 (fun _ => rfl) S]
  exact sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT), smul_eq_mul]

/-- The flag f-vector is recovered from the flag h-vector by summing over subsets. -/
@[simp]
theorem sum_powerset_flagH (S : Finset ℕ) : ∑ T ∈ S.powerset, flagH P T = flagF P S :=
  ((sum_subset_eq_iff (flagH P) fun T => (flagF P T : ℤ)).2
    (fun T => by simp only [flagH_def, smul_eq_mul]) S).symm

/-- The flag f-vector at a single grade `k` is the number of elements of grade `k`. -/
theorem flagF_singleton (k : ℕ) : flagF P {k} = Nat.card {x : P // grade ℕ x = k} := by
  rw [flagF_eq_natCard_monotone P (card_singleton k)]
  exact Nat.card_congr ((Equiv.funUnique (Fin 1) P).subtypeEquiv fun x => by
    simp [Subsingleton.monotone x, Fin.forall_fin_one])

/-- The boolean algebra of subsets of `α` has `(#α).choose k` elements of grade `k`. -/
theorem _root_.Nat.flagF_finset_singleton {α : Type*} [Fintype α] (k : ℕ) :
    flagF (Finset α) {k} = (Fintype.card α).choose k := by
  simp [flagF_singleton, Nat.card_eq_fintype_card]

/-- The flag f-vector at two grades `k < l` is the number of pairs `x < y` with `x` of grade `k`
and `y` of grade `l`. -/
theorem flagF_pair {k l : ℕ} (hkl : k < l) :
    flagF P {k, l} =
      Nat.card {p : P × P // p.1 < p.2 ∧ grade ℕ p.1 = k ∧ grade ℕ p.2 = l} := by
  have h : ⇑(({k, l} : Finset ℕ).orderEmbOfFin (card_pair hkl.ne)) = ![k, l] := by
    simpa only [Fin.castOrderIso_refl, OrderIso.coe_refl, Function.comp_id] using
      orderEmbOfFin_pair_comp_castOrderIso hkl (card_pair hkl.ne)
  rw [flagF_eq_natCard_monotone P (card_pair hkl.ne)]
  refine Nat.card_congr ((finTwoArrowEquiv P).subtypeEquiv fun x => ?_)
  simp only [h, Fin.monotone_iff_le_succ, Fin.forall_fin_one, Fin.forall_fin_two,
    finTwoArrowEquiv_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact and_congr_left fun ⟨hk, hl⟩ =>
    ⟨fun hle => hle.lt_of_ne fun e => hkl.ne (by rw [← hk, ← hl, e]), le_of_lt⟩

/-- The flag h-vector at a single grade, in terms of the flag f-vector. -/
theorem flagH_singleton (k : ℕ) : flagH P {k} = flagF P {k} - 1 := by
  rw [flagH_def, ← insert_empty_eq, sum_powerset_insert (notMem_empty k)]
  simp
  ring

/-- The flag h-vector at two grades, in terms of the flag f-vector. -/
theorem flagH_pair {k l : ℕ} (hkl : k ≠ l) :
    flagH P {k, l} = flagF P {k, l} - flagF P {k} - flagF P {l} + 1 := by
  have h₁ : ({l} : Finset ℕ) \ {k} = {l} := by grind
  have h₂ : ({l} : Finset ℕ) \ {k, l} = ∅ := by grind
  have h₃ : ({k, l} : Finset ℕ) \ {l} = {k} := by grind
  rw [flagH_def, sum_powerset_insert (by simpa using hkl), ← insert_empty_eq l,
    sum_powerset_insert (notMem_empty l), sum_powerset_insert (notMem_empty l)]
  simp [h₁, h₂, h₃, hkl]
  ring

end FlagVectors

/-- In a finite poset with a greatest element, graded with minimal elements of grade `0`, the flag
f-vector vanishes at `S` if and only if `S` has an element larger than the grade of `⊤`. -/
@[simp]
theorem flagF_eq_zero_iff {P : Type*} [PartialOrder P] [Finite P] [OrderTop P] [GradeMinOrder ℕ P]
    {S : Finset ℕ} : flagF P S = 0 ↔ ∃ k ∈ S, grade ℕ (⊤ : P) < k := by
  refine ⟨fun h => ?_, fun ⟨k, hk, hlt⟩ => flagF_eq_zero_of_grade_top_lt hk hlt⟩
  by_contra! hS
  obtain ⟨C, hC, -, hCS⟩ := exists_isChain_image_grade_eq hS
  rw [flagF_eq_natCard] at h
  exact (Nat.card_pos_iff.2 ⟨⟨⟨C, hC, hCS⟩⟩, inferInstance⟩).ne' h

end TauCeti

namespace OrderIso

open Finset TauCeti

variable {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P] [PartialOrder Q] [GradeOrder ℕ Q]

/-- An order isomorphism that preserves the grade preserves the flag f-vector. -/
theorem flagF_eq (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (S : Finset ℕ) :
    flagF P S = flagF Q S := by
  classical
  rw [flagF_eq_natCard, flagF_eq_natCard]
  refine Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun C => ?_)
  have hchain : IsChain (· ≤ ·) (e '' (C : Set P)) ↔ IsChain (· ≤ ·) (C : Set P) :=
    IsChain.image_relEmbedding_iff (φ := e.toRelEmbedding)
  have himage : (C.map e.toEquiv.toEmbedding).image (grade ℕ) = C.image (grade ℕ) := by
    simp [Finset.map_eq_image, Finset.image_image, Function.comp_def, he]
  simp only [Equiv.finsetCongr_apply, himage, Finset.coe_map]
  exact and_congr_left' hchain.symm

/-- An order isomorphism that preserves the grade preserves the flag h-vector. -/
theorem flagH_eq (e : P ≃o Q) (he : ∀ x, grade ℕ (e x) = grade ℕ x) (S : Finset ℕ) :
    flagH P S = flagH Q S := by
  simp only [flagH_def, e.flagF_eq he]

end OrderIso
