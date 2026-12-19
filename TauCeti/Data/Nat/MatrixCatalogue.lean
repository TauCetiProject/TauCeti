/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Finite catalogues of natural matrix solutions

A natural matrix with positive diagonal bounds every coordinate of a solution by
its target coordinate. Enumerate that finite box explicitly by the public mixed-radix
Fin equivalence, filter the exact matrix equations, and map a second natural matrix.
The resulting computable Finset contains exactly the codes of all natural solutions,
including dependent columns and repeated codes. No chosen finite carrier is needed.

Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/

public section

namespace NatMatrix

variable {m k : ℕ}

/-- The natural finite matrix action. -/
def action (A : Fin k → Fin m → ℕ) (a : Fin m → ℕ) : Fin k → ℕ :=
  fun i ↦ ∑ j, A i j * a j

/-- The zero weight vector has zero code for every natural matrix. -/
theorem action_zero (A : Fin k → Fin m → ℕ) : action A (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext i
  simp [action]

/-- Exact product height of the target box. -/
def boxHeight (t : Fin m → ℕ) : ℕ := ∏ i, (t i + 1)

/-- Explicit computable mixed-radix enumeration of the complete target box. -/
def boxEnumeration (t : Fin m → ℕ) :
    Fin (boxHeight t) ≃ ((i : Fin m) → Fin (t i + 1)) := (@finPiFinEquiv m (fun i ↦ t i + 1)).symm

/-- Natural weights decoded from a finite box index. -/
def decode (t : Fin m → ℕ) (q : Fin (boxHeight t)) : Fin m → ℕ :=
  fun i ↦ (boxEnumeration t q i).val

/-- Every decoded coordinate lies within its target bound. -/
theorem decode_le (t : Fin m → ℕ) (q : Fin (boxHeight t)) (i : Fin m) :
    decode t q i ≤ t i := Nat.le_of_lt_succ (boxEnumeration t q i).isLt

/-- Every bounded natural vector is decoded from an explicit finite index. -/
theorem exists_decode_of_le (t : Fin m → ℕ) (a : Fin m → ℕ)
    (ha : ∀ i, a i ≤ t i) : ∃ q, decode t q = a := by
  let w : (i : Fin m) → Fin (t i + 1) := fun i ↦ ⟨a i, Nat.lt_succ_of_le (ha i)⟩
  refine ⟨(boxEnumeration t).symm w, ?_⟩
  change (fun i ↦ (boxEnumeration t ((boxEnumeration t).symm w) i).val) = a
  rw [(boxEnumeration t).apply_symm_apply]

/-- The finite box has positive height, including empty and zero targets. -/
theorem boxHeight_pos (t : Fin m → ℕ) : 0 < boxHeight t := by
  apply Finset.prod_pos
  intro i _
  exact Nat.succ_pos _

/-- An empty component family has a singleton box. -/
theorem boxHeight_empty (t : Fin 0 → ℕ) : boxHeight t = 1 := by
  simp [boxHeight]

/-- Zero targets give a singleton box. -/
theorem boxHeight_zero : boxHeight (fun _ : Fin m ↦ 0) = 1 := by
  simp [boxHeight]

/-- Positive diagonal and natural entries bound EVERY representing solution. -/
theorem solution_le (M : Fin m → Fin m → ℕ) (t a : Fin m → ℕ)
    (hdiag : ∀ i, 1 ≤ M i i) (ha : action M a = t) (i : Fin m) : a i ≤ t i := by
  calc
    a i ≤ M i i * a i := Nat.le_mul_of_pos_left _ (hdiag i)
    _ ≤ ∑ j, M i j * a j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (M i j * a j))
      (Finset.mem_univ i)
    _ = t i := congrFun ha i

/-- Direct finite-index filter using only decidable natural matrix equations. -/
def candidateIndices (M : Fin m → Fin m → ℕ) (t : Fin m → ℕ) :
    Finset (Fin (boxHeight t)) := Finset.univ.filter (fun q ↦ action M (decode t q) = t)

/-- Computable distinct code catalogue produced from exact natural matrix data alone. -/
def catalogue (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ) (t : Fin m → ℕ) :
    Finset (Fin k → ℕ) := (candidateIndices M t).image (fun q ↦ action N (decode t q))

/-- A retained index is precisely a decoded solution of the natural matrix equations. -/
theorem mem_candidateIndices (M : Fin m → Fin m → ℕ) (t : Fin m → ℕ)
    (q : Fin (boxHeight t)) : q ∈ candidateIndices M t ↔ action M (decode t q) = t := by
  simp [candidateIndices]

/-- Without a diagonal hypothesis, membership is exactly existence of a bounded solution. -/
theorem mem_catalogue_iff_bounded (M : Fin m → Fin m → ℕ)
    (N : Fin k → Fin m → ℕ) (t : Fin m → ℕ) (c : Fin k → ℕ) :
    c ∈ catalogue M N t ↔
      ∃ a : Fin m → ℕ, (∀ i, a i ≤ t i) ∧ action M a = t ∧ action N a = c := by
  simp only [catalogue, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hc⟩
    exact ⟨decode t q, decode_le t q, (mem_candidateIndices M t q).mp hq, hc⟩
  · rintro ⟨a, ha, hM, hN⟩
    obtain ⟨q, hq⟩ := exists_decode_of_le t a ha
    refine ⟨q, (mem_candidateIndices M t q).mpr ?_, ?_⟩ <;> rw [hq]
    · exact hM
    · exact hN

/-- Positive diagonal makes the finite output complete for ALL natural solutions. -/
theorem mem_catalogue_iff (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ)
    (t : Fin m → ℕ) (hdiag : ∀ i, 1 ≤ M i i) (c : Fin k → ℕ) :
    c ∈ catalogue M N t ↔ ∃ a : Fin m → ℕ, action M a = t ∧ action N a = c := by
  rw [mem_catalogue_iff_bounded]
  constructor
  · rintro ⟨a, _, hM, hN⟩
    exact ⟨a, hM, hN⟩
  · rintro ⟨a, hM, hN⟩
    exact ⟨a, solution_le M t a hdiag hM, hM, hN⟩

/-- Distinct output codes are bounded by the complete finite target product. -/
theorem card_catalogue_le (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ)
    (t : Fin m → ℕ) : (catalogue M N t).card ≤ ∏ i, (t i + 1) := by
  calc
    (catalogue M N t).card ≤ (candidateIndices M t).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin (boxHeight t))).card := Finset.card_filter_le _ _
    _ = ∏ i, (t i + 1) := by rw [Finset.card_univ, Fintype.card_fin]; rfl

/-- Duplicate weight codes are removed in the actual finite output. -/
theorem catalogue_nodup (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ)
    (t : Fin m → ℕ) : (catalogue M N t).val.Nodup := (catalogue M N t).nodup

/-- Zero targets produce exactly the zero code, even with repeated or dependent columns. -/
theorem catalogue_zero (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ) :
    catalogue M N (fun _ ↦ 0) = {fun _ ↦ 0} := by
  apply Finset.ext
  intro c
  rw [mem_catalogue_iff_bounded, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, _, hc⟩
    have hzero : a = fun _ ↦ 0 := funext (fun i ↦ Nat.eq_zero_of_le_zero (ha i))
    rw [hzero, action_zero] at hc
    exact hc.symm
  · intro hc
    refine ⟨fun _ ↦ 0, fun _ ↦ le_refl _, ?_, ?_⟩
    · exact action_zero M
    · exact (action_zero N).trans hc.symm

/-- Empty component families retain their unique empty weight and zero code. -/
theorem catalogue_empty (M : Fin 0 → Fin 0 → ℕ) (N : Fin k → Fin 0 → ℕ)
    (t : Fin 0 → ℕ) : catalogue M N t = {fun _ ↦ 0} := by
  have ht : t = fun _ ↦ 0 := funext (fun i ↦ Fin.elim0 i)
  rw [ht]
  exact catalogue_zero M N

/-- Inconsistent targets produce no codes iff there is no natural solution at all. -/
theorem catalogue_eq_empty_iff (M : Fin m → Fin m → ℕ) (N : Fin k → Fin m → ℕ)
    (t : Fin m → ℕ) (hdiag : ∀ i, 1 ≤ M i i) :
    catalogue M N t = ∅ ↔ ¬ ∃ a : Fin m → ℕ, action M a = t := by
  constructor
  · intro he ⟨a, ha⟩
    have hmem := (mem_catalogue_iff M N t hdiag (action N a)).mpr ⟨a, ha, rfl⟩
    simp [he] at hmem
  · intro hn
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨a, ha, _⟩ := (mem_catalogue_iff M N t hdiag c).mp hc
    exact hn ⟨a, ha⟩

end NatMatrix
