/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Cutting a word at its strict ascents

A word `f : Fin n → τ` over a linear order is cut before each strict ascent by the composition
`TauCeti.ascentComposition f`. For a weakly increasing word its blocks are the maximal constant
runs: the word is constant on each block (`TauCeti.apply_blockStart_index`, which needs only that
its ascents lie at boundaries of the composition), its values at the first positions
`Composition.blockStart` of the blocks strictly increase (`TauCeti.strictMono_apply_blockStart`),
and `φ ∘ β.index` has ascent composition `β` for every strictly increasing `φ`
(`TauCeti.ascentComposition_comp_index`) and one coarser than `β` for every `φ`
(`TauCeti.boundaries_ascentComposition_comp_index_subset`).

These words are how the monomial and fundamental quasisymmetric polynomials are written as sums
of monomials `x_(f 0) ⋯ x_(f (n-1))`.
-/

public section

namespace TauCeti

open Finset

variable {n : ℕ} {τ : Type*} [LinearOrder τ]

open Classical in
/-- The composition of `n` that cuts a word `f : Fin n → τ` before each strict ascent: its
boundaries are `0`, `n` and the positions `k = i + 1` with `f i < f k`. For a weakly increasing
word, its blocks are the maximal constant runs of `f`. -/
noncomputable def ascentComposition (f : Fin n → τ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := univ.filter fun j => j = 0 ∨ j = Fin.last n ∨
        ∃ i k : Fin n, (k : ℕ) = i + 1 ∧ k.castSucc = j ∧ f i < f k
      zero_mem := by simp
      getLast_mem := by simp }

/-- An interior point `k = i + 1` is a boundary of the ascent composition of `f` exactly when `f`
strictly ascends from `i` to `k`. -/
theorem castSucc_mem_boundaries_ascentComposition {f : Fin n → τ} {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : k.castSucc ∈ (ascentComposition f).boundaries ↔ f i < f k := by
  simp only [ascentComposition, CompositionAsSet.toComposition_boundaries, mem_filter, mem_univ,
    true_and]
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨i, k, hik, rfl, h⟩)⟩
  -- `k` is neither endpoint: it follows `i`, and it is a position of the word.
  have h0 : k.castSucc ≠ 0 := fun h => by simp [Fin.ext_iff] at h; omega
  rintro (h | h | ⟨i', k', hik', hk, h⟩)
  · exact absurd h h0
  · exact absurd h (Fin.castSucc_lt_last k).ne
  · obtain rfl := Fin.castSucc_injective _ hk
    obtain rfl : i' = i := Fin.ext (by omega)
    exact h

/-- A word strictly increases at every interior boundary of `α` exactly when its ascent
composition refines `α`. -/
theorem boundaries_subset_boundaries_ascentComposition_iff {α : Composition n} {f : Fin n → τ} :
    α.boundaries ⊆ (ascentComposition f).boundaries ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → k.castSucc ∈ α.boundaries → f i < f k := by
  rw [Composition.boundaries_subset_boundaries_iff]
  exact ⟨fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mp (h i k hik hk),
    fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mpr (h i k hik hk)⟩

/-- Composing any map `φ` with the block index of `β` gives a word that is constant on each block
of `β`, so its ascent composition is coarser than `β`. -/
theorem boundaries_ascentComposition_comp_index_subset (β : Composition n)
    (φ : Fin β.length → τ) : (ascentComposition (φ ∘ β.index)).boundaries ⊆ β.boundaries := by
  refine Composition.boundaries_subset_boundaries_iff.mpr fun i k hik hk => ?_
  have hlt := (castSucc_mem_boundaries_ascentComposition hik).mp hk
  rw [← β.index_lt_index_iff_castSucc_mem_boundaries hik]
  exact (β.index_mono (Fin.le_def.mpr (by omega))).lt_of_ne fun h => hlt.ne (by simp [h])

/-- Composing a strictly increasing map `φ` with the block index of `β` gives a word whose
ascent composition is `β`. -/
theorem ascentComposition_comp_index (β : Composition n) {φ : Fin β.length → τ}
    (hφ : StrictMono φ) : ascentComposition (φ ∘ β.index) = β := by
  refine Composition.boundaries_injective (subset_antisymm
    (boundaries_ascentComposition_comp_index_subset β φ) ?_)
  refine Composition.boundaries_subset_boundaries_iff.mpr fun i k hik hk => ?_
  exact (castSucc_mem_boundaries_ascentComposition hik).mpr
    (hφ ((β.index_lt_index_iff_castSucc_mem_boundaries hik).mpr hk))

/-- A weakly increasing word whose ascent composition is coarser than `β`, that is, whose strict
ascents all lie at boundaries of `β`, is constant on each block of `β`: its letter at a position
`i` is its letter at the first position of the block of `i`. -/
theorem apply_blockStart_index {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : (ascentComposition f).boundaries ⊆ β.boundaries) (i : Fin n) :
    f (β.blockStart (β.index i)) = f i := by
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
  rcases (β.sizeUpTo_index_le i).eq_or_lt with h | h
  · have hstart : β.blockStart (β.index i) = i := Fin.ext (by rw [β.val_blockStart, h])
    rw [hstart]
  -- Otherwise the previous position `i'` lies in the same block and carries the same letter.
  let i' : Fin n := ⟨i - 1, by omega⟩
  have hii' : (i : ℕ) = i' + 1 := by simp only [i']; omega
  have hle : i' ≤ i := Fin.le_def.mpr (by simp only [i']; omega)
  have hidx : β.index i' = β.index i := by
    refine le_antisymm (β.index_mono hle) (not_lt.mp fun hlt => ?_)
    have := (β.index_lt_iff i' _).mp (Fin.lt_def.mp hlt)
    simp only [i'] at this
    omega
  have hnot : ¬ f i' < f i := fun hlt => by
    have hmem := hβ ((castSucc_mem_boundaries_ascentComposition hii').mpr hlt)
    rw [← β.index_lt_index_iff_castSucc_mem_boundaries hii', hidx] at hmem
    exact lt_irrefl _ hmem
  rw [← hidx, ih i' (by simp only [i']; omega) i' rfl]
  exact le_antisymm (hf hle) (not_lt.mp hnot)

/-- The letters of a weakly increasing word with ascent composition `β` at the first positions of
the blocks of `β` strictly increase. -/
theorem strictMono_apply_blockStart {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : ascentComposition f = β) : StrictMono fun k => f (β.blockStart k) := by
  intro k k' hkk'
  -- The position `q` just before the start `p` of the block `k'` lies at or after the start of the
  -- block `k`, and `f` strictly ascends from `q` to `p`.
  have hlt : β.sizeUpTo k < β.sizeUpTo k' :=
    (β.sizeUpTo_strict_mono k.isLt).trans_le (β.monotone_sizeUpTo (Fin.lt_def.mp hkk'))
  have hp := β.val_blockStart k'
  let q : Fin n := ⟨β.sizeUpTo k' - 1, by omega⟩
  have hpq : (β.blockStart k' : ℕ) = q + 1 := by simp only [q]; omega
  have hmem : (β.blockStart k').castSucc ∈ (ascentComposition f).boundaries := by
    rw [hβ, β.mem_boundaries_iff]
    exact ⟨k', by rw [Fin.val_castSucc, hp]⟩
  calc f (β.blockStart k) ≤ f q :=
        hf (Fin.le_def.mpr (by simp only [q, Composition.val_blockStart]; omega))
    _ < f (β.blockStart k') := (castSucc_mem_boundaries_ascentComposition hpq).mp hmem

end TauCeti
