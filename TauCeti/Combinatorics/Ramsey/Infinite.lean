/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-!
# The infinite Ramsey theorem

For every `m : ℕ`, every colouring of the `m`-element subsets of an infinite set with finitely
many colours has an infinite monochromatic subset: an infinite set all of whose `m`-element
subsets have the same colour. This is Ramsey's theorem `ω → (ω)ᵐ_k`. The finite Ramsey theorem
for hypergraphs is `TauCeti.hypergraphRamseyProp_iff`.

Colourings are functions `χ : Finset α → K`, of which only the values on `m`-element sets matter,
as in `Finset.exists_monochromatic_subset_of_hypergraphRamseyNumber_le`. Finiteness of `K` cannot
be dropped for `m ≥ 1`: an injective colouring of the finite subsets of `ℕ` by `ℕ` has no
monochromatic set with two distinct `m`-element subsets, so no infinite monochromatic set.

## Main results

* `Set.Infinite.exists_infinite_monochromatic_subset`: the infinite Ramsey theorem. Every
  infinite set `S` has an infinite subset `H` whose `m`-element subsets all have one colour.
* `Set.Infinite.exists_infinite_monochromatic_subset_list`: the same statement for colourings
  of strictly increasing lists of length `m` in a linear order, the form in which `m`-element
  subsets of `ℕ` are coded as increasing `m`-tuples in computability theory and reverse
  mathematics.
* `exists_strictMono_monochromatic`: the subsequence form over `ℕ`. Some strictly increasing
  `φ : ℕ → ℕ` maps every `m`-element set to a set of one colour.

## Implementation notes

The theorem is proved first for subsets of `ℕ`, by induction on `m`. For an infinite `B ⊆ ℕ`
with least element `a`, the induction hypothesis, applied to `A ↦ χ (insert a A)` on the elements
of `B` above `a`, gives an infinite subset and a colour. Iterating this from `S` produces a
strictly increasing sequence `a₀ < a₁ < ⋯` of least elements, each `aⱼ` with `j > i` lying in the
set chosen at step `i`. By the pigeonhole principle infinitely many steps share a colour, and the
corresponding `aᵢ` form the monochromatic set. An arbitrary infinite set contains a copy of `ℕ`
(`Set.Infinite.natEmbedding`), which transfers the theorem.

## References

* F. P. Ramsey, *On a problem of formal logic*, Proceedings of the London Mathematical Society
  (2) 30 (1930), 264–286, Theorem A.
* R. Diestel, *Graph Theory*, sixth edition, Theorem 9.1.2.
-/

public section

open Finset Function

namespace TauCeti

variable {K : Type*} [Finite K]

/-- The induction step of the infinite Ramsey theorem on `ℕ`, from uniformity `m` to `m + 1`. -/
private theorem exists_infinite_monochromatic_subset_nat_succ {m : ℕ}
    (ih : ∀ S : Set ℕ, S.Infinite → ∀ χ : Finset ℕ → K,
      ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m → χ A = k)
    {S : Set ℕ} (hS : S.Infinite) (χ : Finset ℕ → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m + 1 → χ A = k := by
  -- One refinement step: from an infinite `B` with least element `sInf B`, an infinite subset of
  -- the elements above `sInf B` on which `A ↦ χ (insert (sInf B) A)` has a single colour.
  have step (B : {B : Set ℕ // B.Infinite}) : ∃ (k : K) (C : {C : Set ℕ // C.Infinite}),
      C.val ⊆ B.val \ Set.Iic (sInf B.val) ∧
        ∀ A : Finset ℕ, ↑A ⊆ C.val → #A = m → χ (insert (sInf B.val) A) = k := by
    obtain ⟨k, C, hCB, hC, hχ⟩ :=
      ih _ (B.property.sdiff (Set.finite_Iic_nat _)) fun A ↦ χ (insert (sInf B.val) A)
    exact ⟨k, ⟨C, hC⟩, hCB, hχ⟩
  choose col next hnext hcol using step
  -- Iterating the step from `S`, with `a i` the least element of the `i`-th set.
  let seq : ℕ → {B : Set ℕ // B.Infinite} := fun i ↦ next^[i] ⟨S, hS⟩
  have seq_succ (i : ℕ) : seq (i + 1) = next (seq i) := iterate_succ_apply' _ _ _
  have anti : Antitone fun i ↦ (seq i).val := antitone_nat_of_succ_le fun i ↦ by
    rw [seq_succ]
    exact (hnext _).trans Set.sdiff_subset
  let a : ℕ → ℕ := fun i ↦ sInf (seq i).val
  have a_mem (i : ℕ) : a i ∈ (seq i).val := Nat.sInf_mem (seq i).property.nonempty
  have a_mem_next {i j : ℕ} (hij : i < j) : a j ∈ (next (seq i)).val := by
    rw [← seq_succ]
    exact anti hij (a_mem j)
  have a_strictMono : StrictMono a := fun i j hij ↦
    not_le.1 (hnext _ (a_mem_next hij)).2
  -- Infinitely many steps share a colour `k`.
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber fun i ↦ col (seq i)
  have hI : {i | col (seq i) = k}.Infinite := Set.infinite_coe_iff.1 hk
  refine ⟨k, a '' {i | col (seq i) = k}, ?_, hI.image a_strictMono.injective.injOn, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact anti (Nat.zero_le i) (a_mem i)
  · intro A hA hcard
    have hne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, hi, hai⟩ := hA (A.min'_mem hne)
    -- The elements of `A` other than its least element `a i` lie in the set chosen at step `i`.
    have hsub : ↑(A.erase (a i)) ⊆ (next (seq i)).val := by
      intro y hy
      rw [mem_coe, mem_erase] at hy
      obtain ⟨j, -, rfl⟩ := hA hy.2
      refine a_mem_next (a_strictMono.lt_iff_lt.1 (lt_of_le_of_ne ?_ (Ne.symm hy.1)))
      rw [hai]
      exact A.min'_le _ hy.2
    have hmem : a i ∈ A := hai ▸ A.min'_mem hne
    have := hcol (seq i) (A.erase (a i)) hsub (by rw [card_erase_of_mem hmem]; omega)
    rwa [insert_erase hmem, hi] at this

/-- The infinite Ramsey theorem on `ℕ`. -/
private theorem exists_infinite_monochromatic_subset_nat (m : ℕ) {S : Set ℕ} (hS : S.Infinite)
    (χ : Finset ℕ → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset ℕ, ↑A ⊆ H → #A = m → χ A = k := by
  induction m generalizing S χ with
  | zero => exact ⟨χ ∅, S, subset_rfl, hS, fun A _ hA ↦ by rw [card_eq_zero.1 hA]⟩
  | succ m ih => exact exists_infinite_monochromatic_subset_nat_succ (fun _ h χ ↦ ih h χ) hS χ

end TauCeti

/-- **The infinite Ramsey theorem.** For a colouring `χ` of the finite subsets of a type with
finitely many colours, every infinite set `S` has an infinite subset `H` all of whose
`m`-element subsets have the same colour. -/
theorem Set.Infinite.exists_infinite_monochromatic_subset {α K : Type*} [Finite K] {S : Set α}
    (hS : S.Infinite) (m : ℕ) (χ : Finset α → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧ ∀ A : Finset α, ↑A ⊆ H → #A = m → χ A = k := by
  classical
  -- Transfer along an embedding of `ℕ` into `S`.
  let f : ℕ → α := fun n ↦ Set.Infinite.natEmbedding S hS n
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding S hS).injective
  obtain ⟨k, H, -, hH, hχ⟩ := TauCeti.exists_infinite_monochromatic_subset_nat m
    Set.infinite_univ fun A ↦ χ (A.image f)
  refine ⟨k, f '' H, ?_, hH.image hf.injOn, ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    exact (Set.Infinite.natEmbedding S hS n).property
  · intro A hA hcard
    obtain ⟨B, hBH, rfl⟩ := Finset.subset_set_image_iff.1 hA
    exact hχ B hBH (by rwa [Finset.card_image_of_injective _ hf] at hcard)

/-- **The infinite Ramsey theorem for increasing tuples.** For a colouring `χ` of the lists in a
linear order with finitely many colours, every infinite set `S` has an infinite subset `H` such
that all strictly increasing lists of length `m` with entries in `H` have the same colour. -/
theorem Set.Infinite.exists_infinite_monochromatic_subset_list {α K : Type*} [LinearOrder α]
    [Finite K] {S : Set α} (hS : S.Infinite) (m : ℕ) (χ : List α → K) :
    ∃ k, ∃ H ⊆ S, H.Infinite ∧
      ∀ l : List α, l.SortedLT → l.length = m → (∀ x ∈ l, x ∈ H) → χ l = k := by
  classical
  obtain ⟨k, H, hHS, hH, hχ⟩ :=
    hS.exists_infinite_monochromatic_subset m fun A ↦ χ (A.sort (· ≤ ·))
  refine ⟨k, H, hHS, hH, fun l hl hlen hlH ↦ ?_⟩
  have := hχ l.toFinset (fun x hx ↦ hlH x (List.mem_toFinset.1 hx))
    (by rw [List.toFinset_card_of_nodup hl.nodup, hlen])
  rwa [hl.sort_toFinset] at this

namespace TauCeti

variable {K : Type*} [Finite K]

/-- **The infinite Ramsey theorem, subsequence form.** For a colouring `χ` of the finite sets of
natural numbers with finitely many colours, some strictly increasing `φ : ℕ → ℕ` sends all
`m`-element sets to sets of the same colour. -/
theorem exists_strictMono_monochromatic (χ : Finset ℕ → K) (m : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ A : Finset ℕ, #A = m → χ (A.image φ) = k := by
  obtain ⟨k, H, -, hH, hχ⟩ :=
    Set.infinite_univ.exists_infinite_monochromatic_subset m χ
  refine ⟨Nat.nth (· ∈ H), Nat.nth_strictMono hH, k, fun A hA ↦ hχ _ ?_ ?_⟩
  · intro x hx
    obtain ⟨n, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact Nat.nth_mem_of_infinite hH n
  · exact (card_image_of_injective _ (Nat.nth_strictMono hH).injective).trans hA

end TauCeti
