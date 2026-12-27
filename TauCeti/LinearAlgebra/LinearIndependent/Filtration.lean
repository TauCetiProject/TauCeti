/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independent generating subfamilies adapted to a filtration

A family of vectors admits an independent generating subfamily that simultaneously generates
every member of a finite increasing filtration of the indices. In particular, the subfamily
can be chosen to contain as many low-weight vectors as their span permits.

For a finite descending chain of submodules ending at `⊥`, each spanned by the vectors of a set `S`
it contains, this selects a linearly independent subset of `S` that is adapted to the chain
(`TauCeti.exists_linearIndepOn_span_inter_eq_of_antitone`).
-/

public section

namespace TauCeti

open Submodule Set

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- An independent generating subfamily can be chosen so that its intersection with every
member of a finite increasing family of index sets generates the corresponding vector span. -/
theorem exists_linearIndepOn_inter_span_eq (v : ι → V) {n : ℕ} (s : Fin n → Set ι)
    (hs : Monotone s) (t : Set ι) (hst : ∀ i, s i ⊆ t) :
    ∃ b ⊆ t, LinearIndepOn K v b ∧ span K (v '' b) = span K (v '' t) ∧
      ∀ i, span K (v '' (b ∩ s i)) = span K (v '' s i) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨b, hbt, -, hbsp, hbi⟩ :=
      exists_linearIndepOn_extension (v := v) (linearIndepOn_empty K v) (empty_subset t)
    refine ⟨b, hbt, hbi, le_antisymm (span_mono (image_mono hbt))
      (span_le.mpr hbsp), fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨a, has, hai, hasp, ha⟩ := ih (fun i ↦ s i.castSucc)
      (hs.comp (fun _ _ h ↦ h)) (s (Fin.last n))
      (fun i ↦ hs (Fin.le_last i.castSucc))
    obtain ⟨b, hbt, hab, hbsp, hbi⟩ :=
      exists_linearIndepOn_extension hai (has.trans (hst _))
    refine ⟨b, hbt, hbi, le_antisymm (span_mono (image_mono hbt))
      (span_le.mpr hbsp), ?_⟩
    intro i
    refine le_antisymm (span_mono (image_mono inter_subset_right)) ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← hasp]
      exact span_mono (image_mono (subset_inter hab has))
    · rw [← ha j]
      exact span_mono (image_mono (inter_subset_inter_left _ hab))

/-- **Adapted independent sets drawn from a spanning set.** Let `F` be a descending chain of
submodules with `F N = ⊥`, and let `S` be a set such that every `F k` is spanned by the vectors of
`S` it contains. Then `S` contains a linearly independent set `B` such that every `F k` is spanned
by the vectors of `B` it contains. No finiteness of `V` is needed. -/
theorem exists_linearIndepOn_span_inter_eq_of_antitone (F : ℕ → Submodule K V) (hF : Antitone F)
    (N : ℕ) (hN : F N = ⊥) (S : Set V) (hS : ∀ k, span K (S ∩ F k) = F k) :
    ∃ B ⊆ S, LinearIndepOn K id B ∧ ∀ k, span K (B ∩ F k) = F k := by
  -- Select along the increasing chain of index sets `S ∩ F N ⊆ ⋯ ⊆ S ∩ F 0`.
  obtain ⟨B, hBt, hB, -, hBF⟩ := exists_linearIndepOn_inter_span_eq (K := K) id
    (fun i : Fin (N + 1) ↦ S ∩ F (N - i))
    (fun _ _ h ↦ inter_subset_inter_right S (hF (Nat.sub_le_sub_left h N)))
    (S ∩ F 0) (fun _ ↦ inter_subset_inter_right S (hF (Nat.zero_le _)))
  refine ⟨B, fun x hx ↦ (hBt hx).1, hB, fun k ↦
    le_antisymm (span_le.mpr inter_subset_right) ?_⟩
  rcases le_or_gt k N with hk | hk
  · have hBk := hBF ⟨N - k, by omega⟩
    simp only [image_id, Nat.sub_sub_self hk, hS] at hBk
    exact hBk.ge.trans (span_mono (inter_subset_inter_right B inter_subset_right))
  · simp [le_bot_iff.mp (hN ▸ hF hk.le)]

end TauCeti
