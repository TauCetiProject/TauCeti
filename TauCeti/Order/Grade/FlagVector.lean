/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.Order.Chain

/-!
# Flag f-vectors and flag h-vectors of graded posets

Let `P` be a poset graded by `ℕ`. For a finite set `S : Finset ℕ` of grades, the **flag f-vector**
`flagF P S` counts the chains of `P` whose set of grades is `S`, and the **flag h-vector** is
`flagH P S = ∑_{T ⊆ S} (-1)^#(S \ T) * flagF P T`.

## Main definitions

* `TauCeti.flagF P S`: the flag f-vector of `P` at `S`.
* `TauCeti.flagH P S`: the flag h-vector of `P` at `S`.

## Main results

* `TauCeti.flagF_eq_natCard_subtype`: the flag f-vector at `S` is the number of chains with grade
  set `S` in any subposet that contains every element with grade in `S`.
* `TauCeti.flagF_singleton`, `TauCeti.flagF_pair`: at one grade the flag f-vector counts elements,
  and at two grades it counts pairs `x < y`.
* `TauCeti.flagH_singleton`, `TauCeti.flagH_pair`: the flag h-vector at one and at two grades, in
  terms of the flag f-vector.
* `TauCeti.flagH_eq_of_forall_flagF_eq_sum`: if `flagF P T = ∑_{U ⊆ T} γ U` for every `T ⊆ S`,
  then `flagH P S = γ S`. A count `flagF P T` of objects whose descent set lies in `T` thus
  makes `flagH P S` the count of those whose descent set is exactly `S`.
* `TauCeti.flagF_insert_grade`: adding the grade of an element comparable to all others, for example
  `⊥` or `⊤`, does not change the flag f-vector.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13.
* C. Defant, [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  `EnumerativeCombinatorics/Poset/Eulerian/PolygonFaces.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). `flagF_singleton`, `flagF_pair`,
  `flagH_singleton` and `flagH_pair` are adapted from there.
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

/-- The flag f-vector at a single grade `k` is the number of elements of grade `k`. -/
theorem flagF_singleton (k : ℕ) : flagF P {k} = Nat.card {x : P // grade ℕ x = k} := by
  rw [flagF_eq_natCard]
  refine (Nat.card_eq_of_bijective (fun x => ⟨{x.val}, by simp, by simp [x.property]⟩)
    ⟨fun x y h => ?_, fun ⟨C, hC, hk⟩ => ?_⟩).symm
  · simpa [Subtype.ext_iff] using h
  · have hinj := hC.injOn_of_strictMonoOn (grade_strictMono (𝕆 := ℕ).strictMonoOn _)
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by rw [← card_image_of_injOn hinj, hk, card_singleton])
    exact ⟨⟨x, by simpa using hk⟩, rfl⟩

/-- The flag f-vector at two grades `k < l` is the number of pairs `x < y` with `x` of grade `k`
and `y` of grade `l`. -/
theorem flagF_pair {k l : ℕ} (hkl : k < l) :
    flagF P {k, l} =
      Nat.card {p : P × P // p.1 < p.2 ∧ grade ℕ p.1 = k ∧ grade ℕ p.2 = l} := by
  classical
  rw [flagF_eq_natCard]
  refine (Nat.card_eq_of_bijective
    (fun p : {p : P × P // p.1 < p.2 ∧ grade ℕ p.1 = k ∧ grade ℕ p.2 = l} => ⟨{p.val.1, p.val.2},
      by simpa using IsChain.pair p.property.1.le, by simp [p.property.2]⟩)
    ⟨?_, fun ⟨C, hC, hk⟩ => ?_⟩).symm
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩ ⟨⟨c, d⟩, hcd, hc, hd⟩ h
    have h' : ({a, b} : Finset P) = {c, d} := congrArg Subtype.val h
    rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff] at h'
    grind
  · obtain ⟨x, hx, hxk⟩ := mem_image.1 (hk ▸ mem_insert_self k {l})
    obtain ⟨y, hy, hyl⟩ := mem_image.1 (hk ▸ mem_insert_of_mem (mem_singleton_self l))
    have hmono := (grade_strictMono (𝕆 := ℕ) (α := P)).strictMonoOn C
    have hxy : x < y := ((hC.le_iff_le_of_strictMonoOn hmono hx hy).2 (by omega)).lt_of_ne
      fun e => by subst e; omega
    refine ⟨⟨(x, y), hxy, hxk, hyl⟩, Subtype.ext ?_⟩
    refine eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.2 hy)) ?_
    rw [← card_image_of_injOn (hC.injOn_of_strictMonoOn hmono), hk, card_pair hxy.ne,
      card_pair hkl.ne]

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

end TauCeti
