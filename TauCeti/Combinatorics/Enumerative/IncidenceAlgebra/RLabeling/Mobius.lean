/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Refine
import TauCeti.Order.Chain

/-!
# Möbius function of a finite graded poset with an R-labeling

For a finite graded bounded poset `P` of rank `n = grade ℕ (⊤ : P)`, Philip Hall's chain formula
(`TauCeti.altChains_eq_mu`) expresses `(-1)^n μ(⊥, ⊤)` as the flag h-vector entry
`flagH P (Ioo 0 n)` (`TauCeti.neg_one_pow_mul_mu_eq_flagH_Ioo`). Combining this with the
R-labeling theorem (`TauCeti.flagH_eq_numChainsWithDescents`) shows that for any R-labeling of `P`,
`(-1)^n μ(⊥, ⊤)` counts the maximal chains with strictly decreasing labels
(`TauCeti.neg_one_pow_mul_mu_eq_numChainsWithDescents`).

## Main results

* `TauCeti.neg_one_pow_mul_mu_eq_flagH_Ioo`: `(-1)^n μ(⊥, ⊤) = flagH P (Ioo 0 n)`.
* `TauCeti.neg_one_pow_mul_mu_eq_numChainsWithDescents`: for an R-labeling, `(-1)^n μ(⊥, ⊤)`
  counts the maximal chains with descent set `{1, …, n - 1}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.8.5,
  §3.13 (3.54), and §3.14, Theorem 3.14.2.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section DescentChains

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

private theorem grade_pos_of_ne_bot [GradeMinOrder ℕ P] {x : P} (hx : x ≠ ⊥) : 0 < grade ℕ x := by
  simpa using grade_strictMono (𝕆 := ℕ) (bot_le.lt_of_ne (Ne.symm hx))

private theorem grade_lt_grade_top_of_ne_top [GradeMinOrder ℕ P] {x : P} (hx : x ≠ ⊤) :
    grade ℕ x < grade ℕ (⊤ : P) :=
  grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 hx)

private theorem bot_eq_top_iff_grade_top_eq_zero [GradeMinOrder ℕ P] :
    (⊥ : P) = ⊤ ↔ grade ℕ (⊤ : P) = 0 := by
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    by_contra hne
    have := grade_pos_of_ne_bot (Ne.symm hne)
    omega

variable [Fintype P] [DecidableEq P]

open scoped Classical in
/-- The chains of `P` contained in the open interval `(⊥, ⊤)`. -/
private noncomputable def openChains (P : Type*) [PartialOrder P] [Fintype P] [BoundedOrder P] :
    Finset (Finset P) :=
  univ.powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤

omit [DecidableEq P] in
private theorem mem_openChains {C : Finset P} :
    C ∈ openChains P ↔ IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≠ ⊥ ∧ y ≠ ⊤ := by
  classical
  simp [openChains]

omit [DecidableEq P] in
private theorem top_notMem_of_mem_openChains {D : Finset P} (hD : D ∈ openChains P) :
    (⊤ : P) ∉ D :=
  fun h => ((mem_openChains.1 hD).2 _ h).2 rfl

private theorem bot_notMem_insert_top_of_mem_openChains (hbt : (⊥ : P) ≠ ⊤) {D : Finset P}
    (hD : D ∈ openChains P) : (⊥ : P) ∉ insert ⊤ D := by
  simp only [mem_insert, not_or]
  exact ⟨hbt, fun h => ((mem_openChains.1 hD).2 _ h).1 rfl⟩

private theorem erase_erase_mem_openChains [LocallyFiniteOrder P] {C : Finset P}
    (hC : C ∈ chainsBetween (⊥ : P) ⊤) : (C.erase ⊥).erase ⊤ ∈ openChains P := by
  obtain ⟨-, hch, -, -⟩ := mem_chainsBetween.1 hC
  refine mem_openChains.2 ⟨hch.mono (coe_subset.2 fun y hy => ?_), fun y hy => ?_⟩
  · exact mem_of_mem_erase (mem_of_mem_erase hy)
  · obtain ⟨hyt, hy'⟩ := mem_erase.1 hy
    exact ⟨(mem_erase.1 hy').1, hyt⟩

private theorem insert_insert_mem_chainsBetween [LocallyFiniteOrder P] {D : Finset P}
    (hD : D ∈ openChains P) : insert ⊥ (insert ⊤ D) ∈ chainsBetween (⊥ : P) ⊤ := by
  obtain ⟨hch, -⟩ := mem_openChains.1 hD
  refine mem_chainsBetween.2 ⟨fun y _ => mem_Icc.2 ⟨bot_le, le_top⟩, ?_,
    mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  · exact absurd rfl hab
  · exact Or.inl bot_le
  · exact Or.inl bot_le
  · exact Or.inr bot_le
  · exact absurd rfl hab
  · exact Or.inr le_top
  · exact Or.inr bot_le
  · exact Or.inl le_top
  · exact hch ha hb hab

omit [Fintype P] in
private theorem insert_insert_erase_erase_of_mem_chainsBetween [LocallyFiniteOrder P]
    (hbt : (⊥ : P) ≠ ⊤) {C : Finset P} (hC : C ∈ chainsBetween (⊥ : P) ⊤) :
    insert ⊥ (insert ⊤ ((C.erase ⊥).erase ⊤)) = C := by
  obtain ⟨-, -, hb, ht⟩ := mem_chainsBetween.1 hC
  have h1 : (⊤ : P) ∈ C.erase ⊥ := mem_erase.2 ⟨Ne.symm hbt, ht⟩
  rw [insert_erase h1, insert_erase hb]

private theorem erase_erase_insert_insert_of_mem_openChains (hbt : (⊥ : P) ≠ ⊤) {D : Finset P}
    (hD : D ∈ openChains P) : ((insert ⊥ (insert ⊤ D)).erase ⊥).erase ⊤ = D := by
  rw [erase_insert (bot_notMem_insert_top_of_mem_openChains hbt hD),
    erase_insert (top_notMem_of_mem_openChains hD)]

private theorem card_insert_bot_insert_top_of_mem_openChains (hbt : (⊥ : P) ≠ ⊤) {D : Finset P}
    (hD : D ∈ openChains P) : (insert ⊥ (insert ⊤ D)).card = D.card + 2 := by
  rw [card_insert_of_notMem (bot_notMem_insert_top_of_mem_openChains hbt hD),
    card_insert_of_notMem (top_notMem_of_mem_openChains hD)]

variable [GradeMinOrder ℕ P]

omit [DecidableEq P] in
private theorem image_grade_subset_of_mem_openChains {D : Finset P} (hD : D ∈ openChains P) :
    D.image (grade ℕ) ⊆ Ioo 0 (grade ℕ (⊤ : P)) := by
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
  obtain ⟨-, hop⟩ := mem_openChains.1 hD
  exact mem_Ioo.2 ⟨grade_pos_of_ne_bot (hop y hy).1, grade_lt_grade_top_of_ne_top (hop y hy).2⟩

omit [DecidableEq P] in
private theorem mem_openChains_of_image_grade {D : Finset P} (hch : IsChain (· ≤ ·) (D : Set P))
    {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) (hDT : D.image (grade ℕ) = T) :
    D ∈ openChains P := by
  refine mem_openChains.2 ⟨hch, fun y hy => ?_⟩
  have : grade ℕ y ∈ T := hDT ▸ mem_image_of_mem _ hy
  obtain ⟨h1, h2⟩ := mem_Ioo.1 (hT this)
  exact ⟨fun h => by simp [h] at h1, fun h => by subst h; exact lt_irrefl _ h2⟩

variable [LocallyFiniteOrder P]

/-- For `⊥ ≠ ⊤`, `altChains ⊥ ⊤` equals `-∑_{T ⊆ (0, n)} (-1)^#T * flagF P T`. -/
omit [Fintype P] in
private theorem altChains_bot_top_eq_neg_sum_flagF [Finite P] (hbt : (⊥ : P) ≠ ⊤) :
    altChains (⊥ : P) ⊤ =
      -∑ T ∈ (Ioo 0 (grade ℕ (⊤ : P))).powerset, (-1 : ℤ) ^ T.card * (flagF P T : ℤ) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [altChains_def]
  have h1 : ∑ C ∈ chainsBetween (⊥ : P) ⊤, (-1 : ℤ) ^ (C.card - 1) =
      ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) := by
    refine sum_nbij' (fun C => (C.erase ⊥).erase ⊤) (fun D => insert ⊥ (insert ⊤ D))
      (fun _ hC => erase_erase_mem_openChains hC)
      (fun _ hD => insert_insert_mem_chainsBetween hD)
      (fun _ hC => insert_insert_erase_erase_of_mem_chainsBetween hbt hC)
      (fun _ hD => erase_erase_insert_insert_of_mem_openChains hbt hD) fun C hC => ?_
    have hc := card_insert_bot_insert_top_of_mem_openChains hbt (erase_erase_mem_openChains hC)
    rw [insert_insert_erase_erase_of_mem_chainsBetween hbt hC] at hc
    rw [hc]
    simp
  rw [h1]
  have h2 : ∑ D ∈ openChains P, (-1 : ℤ) ^ (D.card + 1) =
      -∑ D ∈ openChains P, (-1 : ℤ) ^ (D.image (grade ℕ)).card := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun D hD => ?_
    have hinj := (mem_openChains.1 hD).1.injOn_of_strictMonoOn
      ((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).strictMonoOn _)
    rw [card_image_of_injOn hinj, pow_succ]
    ring
  rw [h2]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun D => D.image (grade ℕ))
    (t := (Ioo 0 (grade ℕ (⊤ : P))).powerset)
    (fun _ hD => mem_powerset.2 (image_grade_subset_of_mem_openChains hD))]
  refine sum_congr rfl fun T hT => ?_
  have hcard : ∀ D ∈ (openChains P).filter (fun D => D.image (grade ℕ) = T),
      (-1 : ℤ) ^ (D.image (grade ℕ)).card = (-1 : ℤ) ^ T.card := fun _ hD => by
    rw [(mem_filter.1 hD).2]
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  rw [flagF_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext D
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hDo, hDT⟩ => ⟨(mem_openChains.1 hDo).1, hDT⟩,
    fun ⟨hch, hDT⟩ => ⟨mem_openChains_of_image_grade hch (mem_powerset.1 hT) hDT, hDT⟩⟩

private theorem neg_one_pow_sub_one_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (-1 : ℤ) ^ (n - 1 - k) = (-1) ^ n * (-(-1) ^ k) := by
  have h1 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 : (n - 1 - k) + k + 1 = n := by omega
  calc (-1 : ℤ) ^ (n - 1 - k) = (-1) ^ (n - 1 - k) * ((-1) ^ k * (-1) ^ k) := by rw [h1, mul_one]
    _ = (-1) ^ (n - 1 - k + k) * (-1) ^ k := by rw [← mul_assoc, ← pow_add]
    _ = (-1) ^ (n - 1 - k + k + 1) * (-(-1) ^ k) := by rw [pow_succ]; ring
    _ = (-1) ^ n * (-(-1) ^ k) := by rw [h2]

omit [Fintype P] in
/-- In a finite graded bounded poset of rank `n`, `(-1)^n μ(⊥, ⊤)` equals the flag h-vector
`flagH P (Ioo 0 n)`. -/
theorem neg_one_pow_mul_mu_eq_flagH_Ioo [Finite P] :
    (-1 : ℤ) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ = flagH P (Ioo 0 (grade ℕ (⊤ : P))) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [← altChains_eq_mu]
  by_cases hbt : (⊥ : P) = ⊤
  · have hn : grade ℕ (⊤ : P) = 0 := bot_eq_top_iff_grade_top_eq_zero.1 hbt
    have hI : Ioo 0 (grade ℕ (⊤ : P)) = ∅ := by rw [hn]; simp
    rw [hn] at hI
    rw [hn, ← hbt, altChains_self, hI, flagH_def]
    simp only [powerset_empty, sum_singleton, empty_sdiff, card_empty, pow_zero, one_mul,
      flagF_eq_natCard]
    rw [eq_comm, ← Nat.cast_one, Nat.cast_inj, Nat.card_eq_one_iff_unique]
    have hEqEmpty : ∀ A : {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ C.image (grade ℕ) = ∅},
        A.val = ∅ := fun A => by
      have hinj := A.property.1.injOn_of_strictMonoOn
        ((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).strictMonoOn _)
      rw [← card_eq_zero, ← card_image_of_injOn hinj, A.property.2]
      simp
    exact ⟨⟨fun A B => Subtype.ext ((hEqEmpty A).trans (hEqEmpty B).symm)⟩,
      ⟨⟨∅, by simp, by simp⟩⟩⟩
  · rw [altChains_bot_top_eq_neg_sum_flagF hbt, flagH_def, mul_neg, ← neg_mul, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ Ioo 0 (grade ℕ (⊤ : P)) := mem_powerset.1 hT
    have hn : 1 ≤ grade ℕ (⊤ : P) := by
      have := mt bot_eq_top_iff_grade_top_eq_zero.2 hbt
      omega
    have hcardS : (Ioo 0 (grade ℕ (⊤ : P))).card = grade ℕ (⊤ : P) - 1 := by
      rw [Nat.card_Ioo]; omega
    rw [card_sdiff_of_subset hTS, hcardS,
      neg_one_pow_sub_one_sub hn (hcardS ▸ card_le_card hTS)]
    ring

omit [Fintype P] in
/-- For an R-labeling of a poset of rank `n`, `(-1)^n μ(⊥, ⊤)` is the number of maximal
chains with (shifted) descent set `{1, …, n - 1}`. -/
theorem neg_one_pow_mul_mu_eq_numChainsWithDescents [Finite P] {lab : P → P → ℤ}
    (hlab : IsRLabeling P lab) :
    (-1) ^ grade ℕ (⊤ : P) * mu ℤ (⊥ : P) ⊤ =
      numChainsWithDescents P lab (Ioo 0 (grade ℕ (⊤ : P))) := by
  rw [neg_one_pow_mul_mu_eq_flagH_Ioo, flagH_eq_numChainsWithDescents P hlab (Subset.refl _)]

end DescentChains

end TauCeti
