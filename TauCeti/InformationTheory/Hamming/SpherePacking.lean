/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.InformationTheory.Hamming

/-!
# The sphere-packing bound and perfect codes

A code `C` of words of length `n` over an alphabet of `q` letters is *perfect* of radius `t` when
every word in the ambient space lies within Hamming distance `t` of a unique codeword of `C`.

When distinct codewords of `C` are at Hamming distance more than `2 t`, the closed Hamming balls
of radius `t` centred at the codewords are pairwise disjoint, and each contains `V_q(n, t)` words
(`TauCeti.card_hammingBall`). Summing their cardinalities gives the sphere-packing (Hamming) bound
`|C| · V_q(n, t) ≤ q^n`, with equality if and only if the balls cover the entire word space, that
is, if and only if `C` is perfect of radius `t`. Conversely, a perfect code of radius `t` has
distinct codewords at distance more than `2 t`.

## Main definitions

* `Set.IsPerfect C t`: every word lies within Hamming distance `t` of a unique word of `C`.

## Main results

* `Set.IsPerfect.lt_hammingDist`: distinct words of a perfect code of radius `t` lie at
  Hamming distance more than `2 t`.
* `Set.natCard_mul_hammingBallVolume_le`, `Finset.card_mul_hammingBallVolume_le`: the
  sphere-packing bound `|C| · V_q(n, t) ≤ q^n`.
* `Set.natCard_mul_hammingBallVolume_eq_iff`, `Finset.card_mul_hammingBallVolume_eq_iff`:
  equality in the sphere-packing bound characterizes perfect codes of radius `t`.
* `Set.IsPerfect.of_lt_hammingMinDist_of_natCard_mul_hammingBallVolume_eq`: a code with
  `2 * t < C.hammingMinDist` attaining equality in the sphere-packing bound is perfect of radius
  `t`.
* `Set.isPerfect_univ_zero`: the whole word space is perfect of radius `0`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 1.7.2 and
  Definition 1.7.3.
-/

public section

open Finset

namespace Set

section Perfect

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- A set of words is a perfect code of radius `t` when every word lies within Hamming distance `t`
of a unique word in the set. -/
def IsPerfect (C : Set (∀ i, β i)) (t : ℕ) : Prop :=
  ∀ y : ∀ i, β i, ∃! c, c ∈ C ∧ hammingDist y c ≤ t

/-- The defining uniqueness property of a perfect code of radius `t`. -/
theorem isPerfect_def (C : Set (∀ i, β i)) (t : ℕ) :
    IsPerfect C t ↔ ∀ y : ∀ i, β i, ∃! c, c ∈ C ∧ hammingDist y c ≤ t := Iff.rfl

/-- Every word lies within distance `t` of a unique word of a perfect code. -/
theorem IsPerfect.existsUnique {C : Set (∀ i, β i)} {t : ℕ} (hC : IsPerfect C t)
    (y : ∀ i, β i) : ∃! c, c ∈ C ∧ hammingDist y c ≤ t :=
  hC y

/-- Every word lies within distance `t` of at least one word of a perfect code. -/
theorem IsPerfect.exists_hammingDist_le {C : Set (∀ i, β i)} {t : ℕ} (hC : IsPerfect C t)
    (y : ∀ i, β i) : ∃ c ∈ C, hammingDist y c ≤ t :=
  (hC y).exists

/-- Two codewords of a perfect code of radius `t` within distance `t` of a common word coincide. -/
theorem IsPerfect.eq_of_hammingDist_le {C : Set (∀ i, β i)} {t : ℕ} (hC : IsPerfect C t)
    {y c₁ c₂ : ∀ i, β i} (hc₁ : c₁ ∈ C) (h₁ : hammingDist y c₁ ≤ t)
    (hc₂ : c₂ ∈ C) (h₂ : hammingDist y c₂ ≤ t) : c₁ = c₂ :=
  (hC y).unique ⟨hc₁, h₁⟩ ⟨hc₂, h₂⟩

/-- The whole word space is perfect of radius `0`. -/
@[simp]
theorem isPerfect_univ_zero : IsPerfect (Set.univ : Set (∀ i, β i)) 0 := by
  intro y
  exact ⟨y, ⟨Set.mem_univ y, by simp⟩, fun c ⟨_, hc⟩ ↦
    (hammingDist_eq_zero.mp (Nat.le_zero.mp hc)).symm⟩

/-- The empty code is perfect of radius `t` if and only if the word space is empty. -/
@[simp]
theorem isPerfect_empty_iff (t : ℕ) :
    IsPerfect (∅ : Set (∀ i, β i)) t ↔ IsEmpty (∀ i, β i) := by
  simp [IsPerfect, isEmpty_iff]

/-- Distinct codewords of a perfect code of radius `t` are at Hamming distance more than `2 t`:
otherwise an interpolating word would lie within distance `t` of both. -/
theorem IsPerfect.lt_hammingDist {C : Set (∀ i, β i)} {t : ℕ} (hC : IsPerfect C t)
    {x y : ∀ i, β i} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    2 * t < hammingDist x y := by
  classical
  by_contra! hle
  let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
  have hs : s.card ≤ 2 * t := by simpa only [s, hammingDist] using hle
  obtain ⟨s₁, hs₁s, hs₁card⟩ := Finset.exists_subset_card_eq (min_le_left s.card t)
  let z : ∀ i, β i := fun i ↦ if i ∈ s₁ then x i else y i
  have hzy : hammingDist z y ≤ t := by
    have hsub : Finset.univ.filter (fun i ↦ z i ≠ y i) ⊆ s₁ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
      by_contra h
      exact hi (by simp [h])
    calc hammingDist z y
        ≤ s₁.card := Finset.card_le_card hsub
      _ ≤ t := by rw [hs₁card]; exact min_le_right _ _
  have hzx : hammingDist z x ≤ t := by
    have hsub : Finset.univ.filter (fun i ↦ z i ≠ x i) ⊆ s \ s₁ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
      by_cases hi1 : i ∈ s₁
      · simp [hi1] at hi
      · simp only [hi1, ↓reduceIte] at hi
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩, hi1⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card hs₁s
    calc hammingDist z x
        ≤ (s \ s₁).card := Finset.card_le_card hsub
      _ ≤ t := by omega
  exact hxy (hC.eq_of_hammingDist_le hx hzx hy hzy)

end Perfect

end Set

section SpherePacking

private lemma eq_of_hammingDist_le {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (β i)] {C : Set (∀ i, β i)} {t : ℕ}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y)
    {y c₁ c₂ : ∀ i, β i} (hc₁ : c₁ ∈ C) (h₁ : hammingDist y c₁ ≤ t)
    (hc₂ : c₂ ∈ C) (h₂ : hammingDist y c₂ ≤ t) : c₁ = c₂ := by
  by_contra hne
  have hlt := hC c₁ hc₁ c₂ hc₂ hne
  have htri := hammingDist_triangle c₁ y c₂
  rw [hammingDist_comm c₁ y] at htri
  omega

namespace Set

/-- If distinct words of `C` lie at Hamming distance more than `2 t`, then the closed Hamming
balls of radius `t` centred at words of `C` are pairwise disjoint. -/
theorem pairwiseDisjoint_hammingBall {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (C : Set (∀ i, β i)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    C.PairwiseDisjoint fun x ↦ Finset.univ.filter fun y : ∀ i, β i ↦ hammingDist x y ≤ t := by
  intro x hx y hy hxy
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hzx hzy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
  rw [hammingDist_comm] at hzx hzy
  exact hxy (eq_of_hammingDist_le hC hx hzx hy hzy)

end Set

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

namespace Finset

/-- If distinct words of `C` lie at Hamming distance more than `2 t`, then the union of the
closed Hamming balls of radius `t` centred at words of `C` has cardinality `#C · V_q(n, t)`. -/
theorem card_biUnion_hammingBall [DecidableEq ι] [Fintype α]
    (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #(C.biUnion fun x ↦ Finset.univ.filter fun y : ι → α ↦ hammingDist x y ≤ t) =
      #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t := by
  rw [Finset.card_biUnion (Set.pairwiseDisjoint_hammingBall (C : Set (ι → α)) t hC)]
  simp_rw [TauCeti.card_hammingBall]
  rw [Finset.sum_const, smul_eq_mul]

/-- **The sphere-packing (Hamming) bound** for a finite code: if distinct words of `C` lie at
Hamming distance more than `2 t`, then `#C · V_q(n, t) ≤ q^n`. -/
theorem card_mul_hammingBallVolume_le [Fintype α] (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  rw [← card_biUnion_hammingBall C t hC, ← Fintype.card_fun, ← Finset.card_univ]
  exact Finset.card_le_univ _

/-- Equality holds in the sphere-packing bound for a finite code if and only if the code is
perfect of radius `t`. -/
theorem card_mul_hammingBallVolume_eq_iff [Fintype α] (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t =
        Fintype.card α ^ Fintype.card ι ↔ Set.IsPerfect (C : Set (ι → α)) t := by
  classical
  let B : Finset (ι → α) :=
    C.biUnion fun x ↦ Finset.univ.filter fun y : ι → α ↦ hammingDist x y ≤ t
  have hB : B.card = C.card * (Fintype.card α).hammingBallVolume (Fintype.card ι) t :=
    card_biUnion_hammingBall C t hC
  rw [← hB, ← Fintype.card_fun, Finset.card_eq_iff_eq_univ B, Finset.eq_univ_iff_forall]
  constructor
  · intro h y
    obtain ⟨c, hcC, hcy⟩ := Finset.mem_biUnion.mp (h y)
    have hcy' : hammingDist y c ≤ t := by
      rw [hammingDist_comm]
      exact (Finset.mem_filter.mp hcy).2
    exact ⟨c, ⟨hcC, hcy'⟩, fun c' ⟨hc'C, hc'y⟩ ↦
      eq_of_hammingDist_le hC hc'C hc'y hcC hcy'⟩
  · intro hp y
    obtain ⟨c, hcC, hcy⟩ := hp.exists_hammingDist_le y
    refine Finset.mem_biUnion.mpr ⟨c, hcC, ?_⟩
    rw [Finset.mem_filter, hammingDist_comm]
    exact ⟨Finset.mem_univ y, hcy⟩

end Finset

namespace Set

/-- A finite perfect code of radius `t` attains equality in the sphere-packing bound. -/
theorem IsPerfect.card_mul_hammingBallVolume_eq [Fintype α] {C : Finset (ι → α)} {t : ℕ}
    (hC : IsPerfect (C : Set (ι → α)) t) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t =
      Fintype.card α ^ Fintype.card ι :=
  (Finset.card_mul_hammingBallVolume_eq_iff C t fun _ hx _ hy hxy ↦
    hC.lt_hammingDist hx hy hxy).mpr hC

/-- **The sphere-packing (Hamming) bound** for a set of words: if distinct words of `C` lie at
Hamming distance more than `2 t`, then `|C| · V_q(n, t) ≤ q^n`. -/
theorem natCard_mul_hammingBallVolume_le [Finite α] (C : Set (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t ≤
      Nat.card α ^ Fintype.card ι := by
  cases nonempty_fintype α
  simpa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card C C.toFinite, Nat.card_eq_fintype_card]
    using Finset.card_mul_hammingBallVolume_le C.toFinite.toFinset t (by simpa using hC)

/-- **The sphere-packing (Hamming) bound** for a set of words with minimum distance greater than
`2 t`. -/
theorem natCard_mul_hammingBallVolume_le_of_lt_hammingMinDist [Finite α]
    (C : Set (ι → α)) (t : ℕ) (hC : 2 * t < C.hammingMinDist) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t ≤
      Nat.card α ^ Fintype.card ι :=
  natCard_mul_hammingBallVolume_le C t fun _ hx _ hy hxy ↦
    lt_hammingDist_of_lt_hammingMinDist hC hx hy hxy

/-- Equality holds in the sphere-packing bound for a set of words if and only if the code is
perfect of radius `t`. -/
theorem natCard_mul_hammingBallVolume_eq_iff [Finite α] (C : Set (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t =
        Nat.card α ^ Fintype.card ι ↔ IsPerfect C t := by
  cases nonempty_fintype α
  simpa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card C C.toFinite, Nat.card_eq_fintype_card]
    using Finset.card_mul_hammingBallVolume_eq_iff C.toFinite.toFinset t (by simpa using hC)

/-- When the minimum distance exceeds `2 t`, equality in the sphere-packing bound characterizes
perfect codes of radius `t`. -/
theorem natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist [Finite α]
    (C : Set (ι → α)) (t : ℕ) (hC : 2 * t < C.hammingMinDist) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t =
        Nat.card α ^ Fintype.card ι ↔ IsPerfect C t :=
  natCard_mul_hammingBallVolume_eq_iff C t fun _ hx _ hy hxy ↦
    lt_hammingDist_of_lt_hammingMinDist hC hx hy hxy

/-- A code with minimum distance greater than `2 t` that attains equality in the sphere-packing
bound is perfect of radius `t`. -/
theorem IsPerfect.of_lt_hammingMinDist_of_natCard_mul_hammingBallVolume_eq [Finite α]
    {C : Set (ι → α)} {t : ℕ} (hdist : 2 * t < C.hammingMinDist)
    (heq : Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t =
      Nat.card α ^ Fintype.card ι) :
    IsPerfect C t :=
  (natCard_mul_hammingBallVolume_eq_iff_of_lt_hammingMinDist C t hdist).mp heq

/-- A perfect code of radius `t` attains equality in the sphere-packing bound. -/
theorem IsPerfect.natCard_mul_hammingBallVolume_eq [Finite α] {C : Set (ι → α)} {t : ℕ}
    (hC : IsPerfect C t) :
    Nat.card C * (Nat.card α).hammingBallVolume (Fintype.card ι) t =
      Nat.card α ^ Fintype.card ι :=
  (natCard_mul_hammingBallVolume_eq_iff C t fun _ hx _ hy hxy ↦
    hC.lt_hammingDist hx hy hxy).mpr hC

end Set

end SpherePacking

/-! ### Checks -/

namespace TauCeti

section Checks

private def binaryRepetition (n : ℕ) : Finset (Fin n → Bool) :=
  {fun _ ↦ false, fun _ ↦ true}

private theorem card_binaryRepetition {n : ℕ} (hn : 0 < n) : (binaryRepetition n).card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have := congrFun h ⟨0, hn⟩
  simp at this

private theorem pairwise_binaryRepetition (n : ℕ) :
    ∀ x ∈ binaryRepetition n, ∀ y ∈ binaryRepetition n, x ≠ y → n ≤ hammingDist x y := by
  intro x hx y hy hxy
  simp only [binaryRepetition, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · change n ≤ hammingDist (Function.const (Fin n) false) (Function.const (Fin n) true)
    simp [TauCeti.hammingDist_const]
  · change n ≤ hammingDist (Function.const (Fin n) true) (Function.const (Fin n) false)
    simp [TauCeti.hammingDist_const]
  · exact absurd rfl hxy

/-- The binary repetition code of length `3` is perfect of radius `1`: `2 · 4 = 8`. -/
example : Set.IsPerfect (binaryRepetition 3 : Set (Fin 3 → Bool)) 1 := by
  rw [← (binaryRepetition 3).card_mul_hammingBallVolume_eq_iff 1 (fun x hx y hy hxy ↦ by
    have h := pairwise_binaryRepetition 3 x hx y hy hxy; omega),
    card_binaryRepetition (by decide)]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.hammingBallVolume_def]
  decide

/-- The binary repetition code of length `5` is perfect of radius `2`: `2 · 16 = 32`. -/
example : Set.IsPerfect (binaryRepetition 5 : Set (Fin 5 → Bool)) 2 := by
  rw [← (binaryRepetition 5).card_mul_hammingBallVolume_eq_iff 2 (fun x hx y hy hxy ↦ by
    have h := pairwise_binaryRepetition 5 x hx y hy hxy; omega),
    card_binaryRepetition (by decide)]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.hammingBallVolume_def]
  decide

/-- The binary repetition code of length `4` is not perfect of radius `1`: `2 · 5 = 10 < 16`. -/
example : ¬ Set.IsPerfect (binaryRepetition 4 : Set (Fin 4 → Bool)) 1 := by
  rw [← (binaryRepetition 4).card_mul_hammingBallVolume_eq_iff 1 (fun x hx y hy hxy ↦ by
    have h := pairwise_binaryRepetition 4 x hx y hy hxy; omega),
    card_binaryRepetition (by decide)]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.hammingBallVolume_def]
  decide

/-- The separation hypothesis is needed in the sphere-packing bound: all `4` binary words of
length `2` give `4 · 3 = 12 > 4` at radius `1`. -/
example :
    #(Finset.univ : Finset (Fin 2 → Bool)) *
        (Fintype.card Bool).hammingBallVolume (Fintype.card (Fin 2)) 1 >
      Fintype.card Bool ^ Fintype.card (Fin 2) := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.hammingBallVolume_def]
  decide

/-- The binary repetition code of length `4` does not satisfy the separation `2 * 2 < d`. -/
example :
    ¬ ∀ x ∈ binaryRepetition 4, ∀ y ∈ binaryRepetition 4, x ≠ y → 2 * 2 < hammingDist x y := by
  intro h
  have hlt := h (fun _ ↦ false) (by simp [binaryRepetition]) (fun _ ↦ true)
    (by simp [binaryRepetition]) (by
      intro heq
      have := congrFun heq 0
      simp at this)
  change 2 * 2 < hammingDist (Function.const (Fin 4) false) (Function.const (Fin 4) true) at hlt
  simp [TauCeti.hammingDist_const] at hlt

/-- Over an empty alphabet with positive length, the empty code is perfect of any radius. -/
example : Set.IsPerfect (∅ : Set (Fin 1 → Empty)) 1 := by
  rw [Set.isPerfect_empty_iff]
  exact ⟨fun f ↦ (f 0).elim⟩

end Checks

end TauCeti
