/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Records
public import TauCeti.GroupTheory.Perm.OrbitCount.CycleMin
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.List

/-!
# The fundamental bijection of the symmetric group

Write each cycle of a permutation `σ` of `Fin n`, fixed points included, as `(m, σ m, σ² m, …)`
starting from its largest element `m`, and list the cycles in increasing order of their largest
elements: this is the *standard form* of `σ`. Erasing the parentheses leaves a word with distinct
letters, the one-line notation of a permutation `σ.fundamentalWord`.

The parentheses can be put back: the largest element of the cycle of a letter of the word is the
running maximum of the word at that letter, so a cycle starts at each left-to-right maximum. Hence
`σ ↦ σ.fundamentalWord` is a bijection of the symmetric group, the *fundamental bijection*, and the
number of cycles of `σ` is the number of left-to-right maxima of `σ.fundamentalWord`.

## Main definitions

* `Equiv.Perm.standardForm`: the list of the cycles of a permutation, each written from its largest
  element, in increasing order of the largest elements.
* `Equiv.Perm.fundamentalWord`: the permutation of `Fin n` whose word is the concatenation of the
  standard form.
* `Equiv.Perm.fundamentalBijection`: the bijection `σ ↦ σ.fundamentalWord`.

## Main results

* `Equiv.Perm.length_standardForm`: the standard form has as many members as `σ` has cycles.
* `Equiv.Perm.partialSups_fundamentalWord`: the running maximum of the fundamental word is the
  largest element of the cycle of the current letter.
* `Equiv.Perm.mem_ltrMaxima_fundamentalWord_iff`: the left-to-right maxima of the fundamental word
  are the positions of the largest elements of the cycles.
* `Equiv.Perm.apply_fundamentalWord_of_notMem_ltrMaxima`,
  `Equiv.Perm.apply_fundamentalWord_of_forall_mem_ltrMaxima`: the value of `σ` at a letter of its
  fundamental word is the next letter, or the running maximum at the end of a cycle.
* `Equiv.Perm.fundamentalBijection_symm_apply_of_notMem_ltrMaxima`,
  `Equiv.Perm.fundamentalBijection_symm_apply_of_forall_mem_ltrMaxima`: the inverse of the
  fundamental bijection cuts a word before each left-to-right maximum and reads the pieces as
  cycles.
* `Equiv.Perm.card_ltrMaxima_fundamentalWord`: the number of left-to-right maxima of the
  fundamental word is the number of cycles.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 1.3.1.
* D. Foata and M.-P. Schützenberger, *Théorie géométrique des polynômes eulériens*, Lecture Notes
  in Mathematics 138, Springer, 1970, Ch. I §3; their transform of `σ` is the fundamental word of
  `σ⁻¹`.
* The definitions and the plan of the proofs are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant, Apache-2.0: the definitions
  `EnumerativeCombinatorics.standardForm` and `EnumerativeCombinatorics.fundamentalWord` in
  `EnumerativeCombinatorics/Definitions.lean`, the structure of the standard form in
  `EnumerativeCombinatorics/Permutation/FundamentalWord.lean`, and
  `EnumerativeCombinatorics.mem_ltrMaxima_fundamentalWord_iff`,
  `EnumerativeCombinatorics.exists_equiv_coe_eq_fundamentalWord` and
  `EnumerativeCombinatorics.numCycles_eq_card_ltrMaxima_fundamentalWord` in
  `EnumerativeCombinatorics/Permutation/CycleIndicator.lean`.
-/

public section

open Finset Function TauCeti

namespace Equiv.Perm

section StandardForm

variable {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α)

/-- The **standard form** of a permutation of a finite linear order: its cycles, fixed points
included, each written `[m, σ m, σ² m, …]` from its largest element `m`, listed in increasing order
of their largest elements. -/
noncomputable def standardForm : List (List α) :=
  ({m | σ.IsCycleMax m} : Finset α).sort.map fun m =>
    (List.range (minimalPeriod σ m)).map fun k => σ^[k] m

/-- The standard form lists, for each cycle maximum `m` in increasing order, the cycle
`[m, σ m, σ² m, …]`. -/
theorem standardForm_def :
    σ.standardForm = ({m | σ.IsCycleMax m} : Finset α).sort.map fun m =>
      (List.range (minimalPeriod σ m)).map fun k => σ^[k] m :=
  (rfl)

/-- The members of the standard form are the cycles written from their largest elements. -/
theorem mem_standardForm_iff {l : List α} :
    l ∈ σ.standardForm ↔ ∃ m, σ.IsCycleMax m ∧
      (List.range (minimalPeriod σ m)).map (fun k => σ^[k] m) = l := by
  simp [standardForm_def]

/-- The standard form has one member for each cycle, fixed points included. -/
@[simp]
theorem length_standardForm : σ.standardForm.length = orbitCount σ := by
  rw [standardForm_def, List.length_map, Finset.length_sort, card_filter_isCycleMax]

/-- Every element occurs in the standard form. -/
theorem mem_flatten_standardForm (x : α) : x ∈ σ.standardForm.flatten :=
  List.mem_flatten.2 ⟨_, σ.mem_standardForm_iff.2 ⟨_, σ.isCycleMax_cycleMax x, rfl⟩,
    (mem_map_iterate_range_minimalPeriod_iff (σ.injective.mem_periodicPts _)).2
      (σ.sameCycle_cycleMax x).symm⟩

/-- If a letter `x` comes before a letter `y` in the standard form, then `x ≠ y`, and `y` is not the
largest element of the cycle of `x`, which is at most the largest element of the cycle of `y`. -/
private theorem pairwise_flatten_standardForm :
    σ.standardForm.flatten.Pairwise fun x y =>
      x ≠ y ∧ y ≠ σ.cycleMax x ∧ σ.cycleMax x ≤ σ.cycleMax y := by
  -- the letters of the cycle written from `m` have cycle maximum `m`
  have hmax {m x : α} (hm : σ.IsCycleMax m)
      (hx : x ∈ (List.range (minimalPeriod σ m)).map fun k => σ^[k] m) : σ.cycleMax x = m :=
    cycleMax_eq_of_sameCycle_of_isCycleMax
      ((mem_map_iterate_range_minimalPeriod_iff (σ.injective.mem_periodicPts m)).1 hx).symm hm
  refine List.pairwise_flatten.2 ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := σ.mem_standardForm_iff.1 hl
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_)
    rw [hmax hm (List.mem_map_of_mem hi), hmax hm (List.mem_map_of_mem hj), iterate_eq_pow σ j]
    rw [List.mem_range] at hi hj
    refine ⟨fun h => hij.ne (iterate_injOn_Iio_minimalPeriod hi hj ?_),
      pow_apply_ne_self_of_pos_of_lt_minimalPeriod (by omega) hj, le_rfl⟩
    simpa only [iterate_eq_pow] using h
  · rw [standardForm_def, List.pairwise_map]
    refine (Finset.sortedLT_sort _).pairwise.imp_of_mem fun {m m'} hm hm' hlt x hx y hy => ?_
    simp only [mem_sort, mem_filter_univ] at hm hm'
    rw [← hmax hm hx, ← hmax hm' hy] at hlt
    refine ⟨fun h => hlt.ne (congrArg σ.cycleMax h), fun h => hlt.ne ?_, hlt.le⟩
    rw [h, cycleMax_cycleMax]

/-- The standard form has no repeated letters. -/
theorem nodup_flatten_standardForm : σ.standardForm.flatten.Nodup :=
  σ.pairwise_flatten_standardForm.imp And.left

/-- The standard form has as many letters as there are elements. -/
theorem length_flatten_standardForm : σ.standardForm.flatten.length = Fintype.card α := by
  rw [← Fintype.card_fin σ.standardForm.flatten.length]
  exact Fintype.card_congr
    (σ.nodup_flatten_standardForm.getEquivOfForallMemList _ σ.mem_flatten_standardForm)

/-- A letter of the standard form is followed by its image under `σ`, or by a letter that is the
largest element of its cycle. -/
private theorem isChain_flatten_standardForm :
    σ.standardForm.flatten.IsChain fun x y => σ.IsCycleMax y ∨ σ x = y := by
  have hne : [] ∉ σ.standardForm := fun h => by
    obtain ⟨m, -, hm⟩ := σ.mem_standardForm_iff.1 h
    obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ m
    simp [hp] at hm
  refine (List.isChain_flatten hne).2 ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨m, -, rfl⟩ := σ.mem_standardForm_iff.1 hl
    rw [List.isChain_map, List.isChain_range]
    exact fun k _ => Or.inr (iterate_succ_apply' σ k m).symm
  · refine (List.pairwise_of_forall_mem_list fun _ _ l hl _ _ y hy => Or.inl ?_).isChain
    obtain ⟨m, hm, rfl⟩ := σ.mem_standardForm_iff.1 hl
    obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ m
    simp only [hp, List.range_succ_eq_map, List.map_cons, iterate_zero_apply, List.head?_cons,
      Option.mem_some_iff] at hy
    exact hy ▸ hm

end StandardForm

section FundamentalWord

variable {n : ℕ} (σ : Perm (Fin n))

/-- The **fundamental word** of a permutation `σ` of `Fin n`: the permutation whose word is the
standard form of `σ` with the parentheses erased. -/
noncomputable def fundamentalWord : Perm (Fin n) :=
  (permutationWordEquiv n).symm ⟨σ.standardForm.flatten,
    (List.perm_ext_iff_of_nodup σ.nodup_flatten_standardForm (List.nodup_finRange n)).2 fun x =>
      iff_of_true (σ.mem_flatten_standardForm x) (List.mem_finRange x)⟩

/-- The word of `σ.fundamentalWord` is the concatenation of the standard form of `σ`. -/
@[simp]
theorem ofFn_fundamentalWord : List.ofFn σ.fundamentalWord = σ.standardForm.flatten := by
  rw [← permutationWordEquiv_apply_coe, fundamentalWord, Equiv.apply_symm_apply]

/-- The `i`-th letter of the fundamental word is the `i`-th letter of the concatenation of the
standard form. -/
theorem fundamentalWord_apply (i : Fin n) :
    σ.fundamentalWord i = σ.standardForm.flatten[i]'(by
      rw [length_flatten_standardForm, Fintype.card_fin]
      exact i.isLt) := by
  simp only [fundamentalWord, permutationWordEquiv_symm_apply, Fin.getElem_fin]

/-- **The running maximum of the fundamental word** at a letter is the largest element of the cycle
of that letter. -/
theorem partialSups_fundamentalWord (i : Fin n) :
    partialSups σ.fundamentalWord i = σ.cycleMax (σ.fundamentalWord i) := by
  have hR := List.pairwise_ofFn.1 (σ.ofFn_fundamentalWord ▸ σ.pairwise_flatten_standardForm)
  refine le_antisymm (partialSups_le _ _ _ fun j hj => ?_) ?_
  · refine (le_cycleMax_of_sameCycle (.refl σ _)).trans ?_
    obtain rfl | hj := hj.eq_or_lt
    · exact le_rfl
    · exact (hR hj).2.2
  · obtain ⟨k, hk⟩ := σ.fundamentalWord.surjective (σ.cycleMax (σ.fundamentalWord i))
    rw [← hk]
    exact le_partialSups_of_le _ (not_lt.1 fun hik => (hR hik).2.1 hk)

/-- **The left-to-right maxima of the fundamental word** are the positions of the largest elements
of the cycles. -/
theorem mem_ltrMaxima_fundamentalWord_iff {i : Fin n} :
    i ∈ ltrMaxima σ.fundamentalWord ↔ σ.IsCycleMax (σ.fundamentalWord i) := by
  rw [σ.fundamentalWord.injective.mem_ltrMaxima_iff_partialSups_eq, partialSups_fundamentalWord,
    cycleMax_eq_self_iff]

/-- A letter of the fundamental word that is not a left-to-right maximum is the image under `σ` of
the preceding letter. -/
theorem apply_fundamentalWord_of_notMem_ltrMaxima {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (hj : j ∉ ltrMaxima σ.fundamentalWord) :
    σ (σ.fundamentalWord i) = σ.fundamentalWord j := by
  have h := List.isChain_iff_getElem.1 σ.isChain_flatten_standardForm i
    (by rw [length_flatten_standardForm, Fintype.card_fin, ← hij]; exact j.isLt)
  simp only [← hij] at h
  rw [mem_ltrMaxima_fundamentalWord_iff] at hj
  simpa only [fundamentalWord_apply, Fin.getElem_fin] using
    h.resolve_left (by simpa only [fundamentalWord_apply, Fin.getElem_fin] using hj)

/-- If a letter of the fundamental word is the last one or is followed by a left-to-right maximum,
then `σ` sends it to the running maximum, the first letter of its cycle. -/
theorem apply_fundamentalWord_of_forall_mem_ltrMaxima {i : Fin n}
    (hi : ∀ j : Fin n, (j : ℕ) = i + 1 → j ∈ ltrMaxima σ.fundamentalWord) :
    σ (σ.fundamentalWord i) = partialSups σ.fundamentalWord i := by
  obtain ⟨k, hk⟩ := σ.fundamentalWord.surjective (σ (σ.fundamentalWord i))
  have hkmax : k ∈ ltrMaxima σ.fundamentalWord := by
    by_contra hkm
    -- `k` is not the first position, so its letter is the image of the preceding one
    obtain ⟨l, hl⟩ : ∃ l : Fin n, (k : ℕ) = l + 1 := by
      have hk0 : (k : ℕ) ≠ 0 := fun h0 => hkm (mem_ltrMaxima.2 fun j hj => by omega)
      exact ⟨⟨k - 1, by omega⟩, (Nat.succ_pred_eq_of_ne_zero hk0).symm⟩
    have hli : l = i := σ.fundamentalWord.injective <| σ.injective <|
      (σ.apply_fundamentalWord_of_notMem_ltrMaxima hl hkm).trans hk
    exact hkm (hi k (hli ▸ hl))
  rw [mem_ltrMaxima_fundamentalWord_iff, hk] at hkmax
  rw [partialSups_fundamentalWord]
  exact (cycleMax_eq_of_sameCycle_of_isCycleMax (sameCycle_apply_right.2 (.refl σ _)) hkmax).symm

/-- A permutation is determined by its fundamental word. -/
theorem fundamentalWord_injective : Injective (fundamentalWord : Perm (Fin n) → Perm (Fin n)) := by
  intro σ τ h
  refine Equiv.ext fun x => ?_
  obtain ⟨i, rfl⟩ := σ.fundamentalWord.surjective x
  by_cases hi : ∀ j : Fin n, (j : ℕ) = i + 1 → j ∈ ltrMaxima σ.fundamentalWord
  · rw [σ.apply_fundamentalWord_of_forall_mem_ltrMaxima hi, h,
      τ.apply_fundamentalWord_of_forall_mem_ltrMaxima (h ▸ hi)]
  · push Not at hi
    obtain ⟨j, hij, hj⟩ := hi
    rw [σ.apply_fundamentalWord_of_notMem_ltrMaxima hij hj, h,
      τ.apply_fundamentalWord_of_notMem_ltrMaxima hij (h ▸ hj)]

/-- The **fundamental bijection** of the symmetric group: it sends a permutation of `Fin n` to the
permutation whose word is its standard form with the parentheses erased. -/
noncomputable def fundamentalBijection (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (fundamentalWord_injective (n := n)))

/-- The fundamental bijection sends a permutation to its fundamental word. -/
@[simp]
theorem fundamentalBijection_apply : fundamentalBijection n σ = σ.fundamentalWord :=
  (rfl)

/-- The fundamental word of the preimage of `τ` under the fundamental bijection is `τ`. -/
@[simp]
theorem fundamentalWord_fundamentalBijection_symm (τ : Perm (Fin n)) :
    ((fundamentalBijection n).symm τ).fundamentalWord = τ :=
  (fundamentalBijection n).apply_symm_apply τ

/-- **The inverse of the fundamental bijection cuts a word before each left-to-right maximum**: it
sends each letter to the next one, if the next one is not a left-to-right maximum. For the last
letters of the pieces see `Equiv.Perm.fundamentalBijection_symm_apply_of_forall_mem_ltrMaxima`. -/
theorem fundamentalBijection_symm_apply_of_notMem_ltrMaxima {τ : Perm (Fin n)} {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hj : j ∉ ltrMaxima τ) :
    (fundamentalBijection n).symm τ (τ i) = τ j := by
  simpa using ((fundamentalBijection n).symm τ).apply_fundamentalWord_of_notMem_ltrMaxima hij
    (by rwa [fundamentalWord_fundamentalBijection_symm])

/-- **The inverse of the fundamental bijection cuts a word before each left-to-right maximum**: it
sends the last letter of each piece to the running maximum, which is the first letter of the
piece. -/
theorem fundamentalBijection_symm_apply_of_forall_mem_ltrMaxima {τ : Perm (Fin n)} {i : Fin n}
    (hi : ∀ j : Fin n, (j : ℕ) = i + 1 → j ∈ ltrMaxima τ) :
    (fundamentalBijection n).symm τ (τ i) = partialSups τ i := by
  simpa using ((fundamentalBijection n).symm τ).apply_fundamentalWord_of_forall_mem_ltrMaxima
    (by rwa [fundamentalWord_fundamentalBijection_symm])

/-- **The number of left-to-right maxima of the fundamental word is the number of cycles**, fixed
points included. -/
@[simp]
theorem card_ltrMaxima_fundamentalWord : #(ltrMaxima σ.fundamentalWord) = orbitCount σ := by
  rw [← card_filter_isCycleMax]
  exact card_equiv σ.fundamentalWord fun i => by
    rw [mem_ltrMaxima_fundamentalWord_iff, mem_filter_univ]

end FundamentalWord

end Equiv.Perm
