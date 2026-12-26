/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Pattern containment for permutations

A permutation `σ` of `Fin n` *contains* a permutation `π` of `Fin k`, the pattern, when some `k`
positions `f 0 < ⋯ < f (k - 1)` carry values of `σ` in the relative order of `π`. Permutations
are read in one-line notation `σ(0) σ(1) ⋯`; the pattern `231` is `finRotate 3`, which maps
`0 ↦ 1 ↦ 2 ↦ 0`, and `σ` contains it exactly when there are positions `i < j < k` with
`σ k < σ i < σ j`. Reversal `σ ↦ σ ∘ rev`, complement `σ ↦ rev ∘ σ` and inversion `σ ↦ σ⁻¹`
act compatibly on permutations and patterns.

## Main definitions

* `Equiv.Perm.ContainsPattern σ π`: the permutation `σ` contains the pattern `π`.

## Main results

* `Equiv.Perm.containsPattern_finRotate_three_iff`: `σ` contains `231` if and only if there are
  positions `i < j < k` with `σ k < σ i < σ j`.
* `Equiv.Perm.containsPattern_swap_one_two_iff`: `σ` contains `132`, the transposition
  `Equiv.swap 1 2` of `Fin 3`, if and only if there are positions `i < j < k` with
  `σ i < σ k < σ j`.
* `Equiv.Perm.containsPattern_self`, `Equiv.Perm.ContainsPattern.trans`,
  `Equiv.Perm.not_containsPattern_of_lt`: containment is reflexive and transitive, and no
  permutation of `Fin n` contains a pattern of length `k > n`.
* `Equiv.Perm.containsPattern_mul_revPerm_iff`, `Equiv.Perm.containsPattern_revPerm_mul_iff`,
  `Equiv.Perm.containsPattern_inv_iff`: containment is invariant under reversal, complement and
  inversion applied to both the permutation and the pattern.
* `Equiv.Perm.containsPattern_revPerm_iff`: `σ` contains the reversal of `Fin k` if and only if it
  has a decreasing subsequence of length `k`. For `k = 3`,
  `Equiv.Perm.containsPattern_revPerm_three_iff` says that `σ` contains `321` if and only if there
  are positions `i < j < k` with `σ k < σ j < σ i`.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Chapter 2, item 116,
  p. 37.
* The criterion `Equiv.Perm.containsPattern_swap_one_two_iff` follows `avoids_132_iff_forall` in the
  file `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the Lean library
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa).
-/

public section

namespace Equiv.Perm

/-- A permutation `σ` of `Fin n` contains the pattern `π`, a permutation of `Fin k`, when some
`k` positions `f 0 < ⋯ < f (k - 1)` carry values of `σ` in the relative order of `π`. -/
def ContainsPattern {n k : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ (f i) < σ (f j) ↔ π i < π j

/-- Unfolding lemma for `ContainsPattern`. -/
theorem containsPattern_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) :
    σ.ContainsPattern π ↔ ∃ f : Fin k ↪o Fin n, ∀ i j, σ (f i) < σ (f j) ↔ π i < π j :=
  Iff.rfl

/-- A permutation `σ` of `Fin n` contains `231`, the rotation `finRotate 3`, if and only if there
are positions `i < j < k` with `σ k < σ i < σ j`. -/
theorem containsPattern_finRotate_three_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern (finRotate 3) ↔ ∃ i j k, i < j ∧ j < k ∧ σ k < σ i ∧ σ i < σ j := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide),
      (hf 2 0).2 (by decide), (hf 0 1).2 (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hki, hij'⟩
    refine ⟨OrderEmbedding.ofStrictMono ![i, j, k] ?_, fun a b => ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro a
      fin_cases a <;> simpa
    · have hkj := hki.trans hij'
      fin_cases a <;> fin_cases b <;>
        simp [finRotate_apply, hki, hij', hkj, hki.le, hij'.le, hkj.le]

/-- A permutation `σ` contains the reversal `Fin.revPerm` of `Fin k` if and only if it has a
decreasing subsequence of length `k`. -/
theorem containsPattern_revPerm_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin k)) ↔
      ∃ f : Fin k ↪o Fin n, StrictAnti fun i => σ (f i) :=
  exists_congr fun f => ⟨fun h i j hij => (h j i).2 (by simpa using hij), fun h i j => by
    simpa using h.lt_iff_gt (a := i) (b := j)⟩

/-- A permutation `σ` of `Fin n` contains `321`, the reversal `Fin.revPerm` of `Fin 3`, if and only
if there are positions `i < j < k` with `σ k < σ j < σ i`. -/
theorem containsPattern_revPerm_three_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern (Fin.revPerm : Equiv.Perm (Fin 3)) ↔
      ∃ i j k, i < j ∧ j < k ∧ σ k < σ j ∧ σ j < σ i := by
  rw [containsPattern_revPerm_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), hf (by decide),
      hf (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
    exact ⟨OrderEmbedding.ofStrictMono ![i, j, k] (by simp [hij, hjk]),
      Fin.strictAnti_iff_succ_lt.2 (Fin.forall_fin_two.2 ⟨by simpa, by simpa⟩)⟩

/-- Every permutation contains itself as a pattern. -/
@[simp]
theorem containsPattern_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.ContainsPattern σ :=
  ⟨(OrderIso.refl _).toOrderEmbedding, fun _ _ => Iff.rfl⟩

/-- Pattern containment is transitive: if `σ` contains `τ` and `τ` contains `π`, then `σ`
contains `π`. -/
theorem ContainsPattern.trans {n k m : ℕ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin k)}
    {π : Equiv.Perm (Fin m)} (h₁ : σ.ContainsPattern τ) (h₂ : τ.ContainsPattern π) :
    σ.ContainsPattern π := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.trans f, fun i j => (hf (g i) (g j)).trans (hg i j)⟩

/-- A permutation of `Fin n` contains no pattern of length `k > n`. -/
theorem not_containsPattern_of_lt {n k : ℕ} (h : n < k) (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin k)) : ¬σ.ContainsPattern π := fun ⟨f, _⟩ =>
  h.not_ge (by simpa using Fintype.card_le_of_embedding f.toEmbedding)

/-- Reversal: if `σ` contains `π`, then the reversed permutation `σ ∘ rev` contains `π ∘ rev`. -/
theorem ContainsPattern.mul_revPerm {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : (σ * Fin.revPerm).ContainsPattern (π * Fin.revPerm) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofStrictMono (fun i => Fin.rev (f (Fin.rev i)))
    fun a b hab => Fin.rev_lt_rev.2 (f.strictMono (Fin.rev_lt_rev.2 hab)), fun i j => ?_⟩
  -- `OrderEmbedding.coe_ofStrictMono` does not fire through the embedding coercion here.
  have e (a : Fin k) : OrderEmbedding.ofStrictMono (fun i => Fin.rev (f (Fin.rev i)))
      (fun a b hab => Fin.rev_lt_rev.2 (f.strictMono (Fin.rev_lt_rev.2 hab))) a =
        Fin.rev (f (Fin.rev a)) := rfl
  simpa [e] using hf (Fin.rev i) (Fin.rev j)

/-- Complement: if `σ` contains `π`, then the complemented permutation `rev ∘ σ` contains
`rev ∘ π`. -/
theorem ContainsPattern.revPerm_mul {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : (Fin.revPerm * σ).ContainsPattern (Fin.revPerm * π) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun i j => by simpa [Fin.rev_lt_rev] using hf j i⟩

/-- Inversion: if `σ` contains `π`, then `σ⁻¹` contains `π⁻¹`. -/
theorem ContainsPattern.inv {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : σ.ContainsPattern π) : σ⁻¹.ContainsPattern π⁻¹ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofStrictMono (fun j => σ (f (π⁻¹ j))) fun a b hab => ?_, fun i j => ?_⟩
  · exact (hf _ _).2 (by simpa using hab)
  · simp

/-- `σ ∘ rev` contains `π ∘ rev` if and only if `σ` contains `π`. -/
@[simp]
theorem containsPattern_mul_revPerm_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin k)} :
    (σ * Fin.revPerm).ContainsPattern (π * Fin.revPerm) ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa [mul_assoc] using h.mul_revPerm, ContainsPattern.mul_revPerm⟩

/-- The pattern `132`, the transposition `Equiv.swap 1 2` of `Fin 3`, is the reversal of the pattern
`231`. -/
theorem finRotate_three_mul_revPerm : finRotate 3 * Fin.revPerm = Equiv.swap (1 : Fin 3) 2 := by
  decide

/-- A permutation `σ` of `Fin n` contains `132`, the transposition `Equiv.swap 1 2` of `Fin 3`, if
and only if there are positions `i < j < k` with `σ i < σ k < σ j`. -/
theorem containsPattern_swap_one_two_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2) ↔
      ∃ i j k, i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j := by
  have h : σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2) ↔
      (σ * Fin.revPerm).ContainsPattern (finRotate 3) := by
    rw [← containsPattern_mul_revPerm_iff, ← finRotate_three_mul_revPerm]
    simp [mul_assoc]
  rw [h, containsPattern_finRotate_three_iff]
  -- Reading the word backwards exchanges the first and the last of the three positions.
  constructor
  · rintro ⟨i, j, k, hij, hjk, hki, hij'⟩
    exact ⟨k.rev, j.rev, i.rev, Fin.rev_lt_rev.2 hjk, Fin.rev_lt_rev.2 hij, by simpa using hki,
      by simpa using hij'⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hkj⟩
    exact ⟨k.rev, j.rev, i.rev, Fin.rev_lt_rev.2 hjk, Fin.rev_lt_rev.2 hij, by simpa, by simpa⟩

/-- `rev ∘ σ` contains `rev ∘ π` if and only if `σ` contains `π`. -/
@[simp]
theorem containsPattern_revPerm_mul_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin k)} :
    (Fin.revPerm * σ).ContainsPattern (Fin.revPerm * π) ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa [← mul_assoc] using h.revPerm_mul, ContainsPattern.revPerm_mul⟩

/-- `σ⁻¹` contains `π⁻¹` if and only if `σ` contains `π`. -/
@[simp]
theorem containsPattern_inv_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)} :
    σ⁻¹.ContainsPattern π⁻¹ ↔ σ.ContainsPattern π :=
  ⟨fun h => by simpa using h.inv, ContainsPattern.inv⟩

end Equiv.Perm
