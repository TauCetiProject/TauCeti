/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Restriction
import Mathlib.Tactic.Group

/-!
# Commutation of longest elements of standard parabolic subgroups

For disjoint sets of nodes `I` and `J` of a Coxeter system, suppose that the standard
parabolic subgroups `W_I` and `W_J` have longest elements. These two elements commute if
and only if every simple reflection of `I` commutes with every simple reflection of `J`.
Thus folding a Coxeter diagram by replacing each block by its longest element retains
exactly the edges between distinct blocks, ignoring edge labels.

The key step works for arbitrary commuting `u ∈ W_I` and `v ∈ W_J`: every left descent of
`u` commutes with `v`. We use Deodhar's lemma in the form
`CoxeterSystem.IsMinimalCosetRep.simple_mul_or_exists_eq_mul_simple`.

The file also shows that a simple reflection commutes with the product of a word without repeated
letters exactly when it commutes with every letter
(`CoxeterSystem.commute_wordProd_simple_iff_of_nodup`).
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {I J : Set B} {u v : W}

local prefix:100 "ℓ " => cs.length
local prefix:100 "s " => cs.simple

/-- Conjugation by an element of `W_J` cannot carry a simple reflection to a different one whose
index lies outside `J`. -/
theorem eq_of_simple_mul_eq_mul_simple (hv : v ∈ cs.parabolic J) {i k : B} (hi : i ∉ J)
    (h : s i * v = v * s k) : i = k := by
  have hv' := cs.parabolic_mono (Set.subset_insert k J) hv
  have hi' : s i ∈ cs.parabolic (insert k J) := by
    rw [← mul_inv_cancel_right (s i) v, h]
    exact mul_mem (mul_mem hv' (cs.simple_mem_parabolic (Set.mem_insert k J))) (inv_mem hv')
  exact (Set.mem_insert_iff.mp (cs.simple_mem_parabolic_iff.mp hi')).resolve_right hi

/-- Let `v ∈ W_J` be minimal in its coset modulo `W_I` and let `i ∉ J`. If `s i * v` is not minimal
in its coset modulo `W_I`, then `i ∈ I` and `s i` commutes with `v`. -/
theorem IsMinimalCosetRep.mem_and_commute_of_not_simple_mul (hmin : cs.IsMinimalCosetRep I v)
    (hv : v ∈ cs.parabolic J) {i : B} (hi : i ∉ J) (h : ¬ cs.IsMinimalCosetRep I (s i * v)) :
    i ∈ I ∧ Commute (s i) v := by
  obtain ⟨k, hk, hik⟩ := (hmin.simple_mul_or_exists_eq_mul_simple cs i).resolve_left h
  obtain rfl := cs.eq_of_simple_mul_eq_mul_simple hv hi hik
  exact ⟨hk, hik⟩

/-- If two elements of standard parabolic subgroups on disjoint sets of nodes commute,
every left descent of the first commutes with the second. -/
theorem commute_simple_of_isLeftDescent_of_commute (hIJ : Disjoint I J)
    (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) (huv : Commute u v)
    {i : B} (hi : cs.IsLeftDescent u i) : Commute (s i) v := by
  have hiI := cs.mem_of_isLeftDescent_of_mem_parabolic hu hi
  have hiJ := Set.disjoint_left.mp hIJ hiI
  have hmin := cs.isMinimalCosetRep_of_mem_parabolic_of_disjoint hv hIJ.symm
  rcases hmin.simple_mul_or_exists_eq_mul_simple cs i with h | ⟨k, _, hk⟩
  · -- The left descent shortens `u * v = v * u`, so `s i * v` cannot be minimal.
    have hlen := cs.length_mul_le (s i * u) v
    rw [mul_assoc, huv.eq, ← mul_assoc, cs.length_mul_of_isMinimalCosetRep h hu] at hlen
    have hshort := cs.isLeftDescent_iff.mp hi
    have hlong := (cs.not_isLeftDescent_iff (w := v) (i := i)).mp fun hd ↦
      hiJ (cs.mem_of_isLeftDescent_of_mem_parabolic hv hd)
    omega
  · exact cs.eq_of_simple_mul_eq_mul_simple hv hiJ hk ▸ hk

/-- Let `u ∈ W_I` and `v ∈ W_J` with `I` and `J` disjoint. If `s j` commutes with `u * s j * v`,
then it commutes with `v`. -/
theorem commute_simple_of_commute_mul_simple_mul (hIJ : Disjoint I J) {j : B}
    (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J)
    (h : Commute (u * (s j * v)) (s j)) : Commute v (s j) := by
  have hr : v * s j * v⁻¹ = s j * u⁻¹ * s j * u * s j := calc
    _ = s j * s j * (v * s j * v⁻¹) := by simp
    _ = s j * u⁻¹ * (u * (s j * v) * s j) * v⁻¹ := by group
    _ = _ := by rw [h.eq]; group
  -- So `v * s j * v⁻¹` lies in the parabolic subgroups of `insert j I` and of `insert j J`.
  have hrI : v * s j * v⁻¹ ∈ cs.parabolic (insert j I) := by
    have hu' := cs.parabolic_mono (Set.subset_insert j I) hu
    have hs := cs.simple_mem_parabolic (Set.mem_insert j I)
    rw [hr]
    exact mul_mem (mul_mem (mul_mem (mul_mem hs (inv_mem hu')) hs) hu') hs
  have hrJ : v * s j * v⁻¹ ∈ cs.parabolic (insert j J) := by
    have hv' := cs.parabolic_mono (Set.subset_insert j J) hv
    exact mul_mem (mul_mem hv' (cs.simple_mem_parabolic (Set.mem_insert j J))) (inv_mem hv')
  have hmem := (cs.parabolic_inf _ _).le ⟨hrI, hrJ⟩
  rw [← Set.insert_inter_distrib, hIJ.inter_eq, insert_empty_eq,
    cs.mem_parabolic_singleton_iff, conj_eq_one_iff] at hmem
  exact mul_inv_eq_iff_eq_mul.mp (hmem.resolve_left (cs.simple_ne_one j))

/-- One direction of `commute_wordProd_simple_iff_of_nodup`, for a simple reflection that is not a
letter of the word. -/
private theorem commute_simple_of_commute_wordProd_of_notMem {l : List B} (hl : l.Nodup) {j : B}
    (hj : j ∉ l) (h : Commute (cs.wordProd l) (s j)) :
    ∀ i ∈ l, Commute (s i) (s j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    -- The first letter is a left descent of the product, so it commutes with `s j`.
    have hij : Commute (s i) (s j) :=
      cs.commute_simple_of_isLeftDescent_of_commute (I := {k | k ∈ i :: l}) (J := {j})
        (by simpa using hj) (cs.wordProd_mem_parabolic fun _ hk ↦ hk)
        (cs.simple_mem_parabolic rfl) h (by
          rw [isLeftDescent_iff, wordProd_cons, cs.simple_mul_simple_cancel_left]
          exact (cs.not_isLeftDescent_iff.mp (cs.not_isLeftDescent_wordProd_of_notMem hi)).symm)
    have hl' : Commute (cs.wordProd l) (s j) := by
      simpa [wordProd_cons] using hij.mul_left h
    exact List.forall_mem_cons.mpr ⟨hij, ih hl (List.not_mem_of_not_mem_cons hj) hl'⟩

/-- **Commuting with a product of distinct simple reflections.** A simple reflection commutes with
the product of a word without repeated letters exactly when it commutes with every letter. -/
theorem commute_wordProd_simple_iff_of_nodup {l : List B} (hl : l.Nodup) {j : B} :
    Commute (cs.wordProd l) (s j) ↔ ∀ i ∈ l, Commute (s i) (s j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Commute.list_prod_left _ _ (by simpa using h)⟩
  by_cases hj : j ∉ l
  · exact cs.commute_simple_of_commute_wordProd_of_notMem hl hj h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (not_not.mp hj)
  obtain ⟨h₁, h₂, hdisj⟩ := List.nodup_append'.mp hl
  obtain ⟨hj₂, h₂⟩ := List.nodup_cons.mp h₂
  -- The simple reflection `s j` commutes with the products of both parts of the word.
  rw [wordProd_append, wordProd_cons] at h
  have hv := cs.commute_simple_of_commute_mul_simple_mul (I := {i | i ∈ l₁}) (J := {i | i ∈ l₂})
    (Set.disjoint_left.mpr fun _ hi₁ hi₂ ↦ hdisj hi₁ (List.mem_cons_of_mem _ hi₂))
    (cs.wordProd_mem_parabolic fun _ hi ↦ hi) (cs.wordProd_mem_parabolic fun _ hi ↦ hi) h
  have hu : Commute (cs.wordProd l₁) (s j) := by
    simpa only [mul_inv_cancel_right] using
      h.mul_left ((Commute.refl (s j)).mul_left hv).inv_left
  have hmem₁ := cs.commute_simple_of_commute_wordProd_of_notMem h₁
    (fun hj₁ ↦ hdisj hj₁ List.mem_cons_self) hu
  have hmem₂ := cs.commute_simple_of_commute_wordProd_of_notMem h₂ hj₂ hv
  exact List.forall_mem_append.mpr ⟨hmem₁, List.forall_mem_cons.mpr ⟨.refl _, hmem₂⟩⟩

/-- **Commutation criterion for parabolic longest elements.** For disjoint node sets,
the longest elements commute exactly when all simple reflections across the two sets do. -/
theorem commute_iff_of_forall_length_le (hIJ : Disjoint I J) (hu : u ∈ cs.parabolic I)
    (hmaxu : ∀ x ∈ cs.parabolic I, ℓ x ≤ ℓ u) (hv : v ∈ cs.parabolic J)
    (hmaxv : ∀ x ∈ cs.parabolic J, ℓ x ≤ ℓ v) :
    Commute u v ↔ ∀ i ∈ I, ∀ j ∈ J, Commute (s i) (s j) := by
  constructor
  · intro huv i hi j hj
    have hsi := cs.simple_mem_parabolic hi
    have hiu := cs.length_mul_add_length_of_forall_length_le hu hmaxu hsi
    have hjv := cs.length_mul_add_length_of_forall_length_le hv hmaxv (cs.simple_mem_parabolic hj)
    rw [cs.length_simple] at hiu hjv
    have hiv := cs.commute_simple_of_isLeftDescent_of_commute hIJ hu hv huv
      (cs.isLeftDescent_iff.mpr hiu)
    exact (cs.commute_simple_of_isLeftDescent_of_commute hIJ.symm hv hsi hiv.symm
      (cs.isLeftDescent_iff.mpr hjv)).symm
  · exact fun h ↦ cs.commute_of_mem_parabolic_of_forall_commute h hu hv

end CoxeterSystem
