/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade.FlagVector
public import TauCeti.Order.PosetJoin.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Flag vectors of the join of two graded posets

Let `P` be a graded poset with a greatest element, of rank `p`, and `Q` a graded poset with a
least element. A chain of the join `P * Q` is a chain of `P \ {⊤}` followed by a chain of
`Q \ {⊥}`, and every such pair forms a chain. A set of grades of the join is uniquely a union
`S₁ ∪ (S₂ + (p - 1))` with `S₁ ⊆ [0, p - 1]` and `S₂ ⊆ [1, ∞)`. Hence the flag f-vector and the
flag h-vector of the join are products of those of `P` and `Q`. This is the statement on
coefficients behind the multiplicativity of the ab-index, `Ψ_{P * Q} = Ψ_P Ψ_Q`.

## Main results

* `TauCeti.PosetJoin.flagF_union_image_add`: `α_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = α_P(S₁) α_Q(S₂)`.
* `TauCeti.PosetJoin.flagH_union_image_add`: `β_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = β_P(S₁) β_Q(S₂)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, (3.86) and (3.87).
* Ported from the formalization `AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin
  Defant), file `EnumerativeCombinatorics/Poset/Join.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace TauCeti

namespace PosetJoin

open Finset

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [OrderTop P] [OrderBot Q]

/-- Finite subsets of the join as pairs of finite subsets of its two parts. -/
private def finsetEquiv :
    Finset (PosetJoin P Q) ≃ Finset {x : P // x ≠ ⊤} × Finset {y : Q // y ≠ ⊥} :=
  equivSum.finsetCongr.trans sumEquiv.toEquiv

private theorem mem_finsetEquiv_fst {C : Finset (PosetJoin P Q)} {a : {x : P // x ≠ ⊤}} :
    a ∈ (finsetEquiv C).1 ↔ inl a ∈ C := by
  simp [finsetEquiv, mem_map_equiv]

private theorem mem_finsetEquiv_snd {C : Finset (PosetJoin P Q)} {b : {y : Q // y ≠ ⊥}} :
    b ∈ (finsetEquiv C).2 ↔ inr b ∈ C := by
  simp [finsetEquiv, mem_map_equiv]

variable [GradeOrder ℕ P] [GradeMinOrder ℕ Q] {S₁ S₂ : Finset ℕ}

private theorem mem_image_grade_iff {C : Finset (PosetJoin P Q)} {i : ℕ} :
    i ∈ C.image (grade ℕ) ↔ (∃ a, inl a ∈ C ∧ grade ℕ (a : P) = i) ∨
      ∃ b, inr b ∈ C ∧ grade ℕ (⊤ : P) - 1 + grade ℕ (b : Q) = i := by
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    cases z with
    | inl a => exact Or.inl ⟨a, hz, (grade_inl a).symm⟩
    | inr b => exact Or.inr ⟨b, hz, (grade_inr b).symm⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨_, ha, grade_inl a⟩
    · exact ⟨_, hb, grade_inr b⟩

private theorem grade_inl_mem_iff (h₂ : 0 ∉ S₂) (a : {x : P // x ≠ ⊤}) :
    grade ℕ (a : P) ∈ S₁ ∪ S₂.image (· + (grade ℕ (⊤ : P) - 1)) ↔ grade ℕ (a : P) ∈ S₁ := by
  have ha := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 a.property)
  simp only [mem_union, mem_image, or_iff_left_iff_imp, forall_exists_index, and_imp]
  intro i hi hia
  have : i ≠ 0 := fun h => h₂ (h ▸ hi)
  omega

private theorem grade_inr_mem_iff (h₁ : ∀ i ∈ S₁, i < grade ℕ (⊤ : P)) (b : {y : Q // y ≠ ⊥}) :
    grade ℕ (⊤ : P) - 1 + grade ℕ (b : Q) ∈ S₁ ∪ S₂.image (· + (grade ℕ (⊤ : P) - 1)) ↔
      grade ℕ (b : Q) ∈ S₂ := by
  have hb := grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.2 b.property)
  rw [mem_union, add_comm, (add_left_injective (grade ℕ (⊤ : P) - 1)).mem_finset_image]
  refine or_iff_right fun h => ?_
  have := h₁ _ h
  omega

/-- A finite subset `C` of the join has grade set `S₁ ∪ (S₂ + (p - 1))` exactly when its two parts
have grade sets `S₁` in `P` and `S₂` in `Q`. -/
private theorem image_grade_eq_iff (h₁ : ∀ i ∈ S₁, i < grade ℕ (⊤ : P)) (h₂ : 0 ∉ S₂)
    (C : Finset (PosetJoin P Q)) :
    C.image (grade ℕ) = S₁ ∪ S₂.image (· + (grade ℕ (⊤ : P) - 1)) ↔
      (finsetEquiv C).1.image (fun a : {x : P // x ≠ ⊤} => grade ℕ (a : P)) = S₁ ∧
        (finsetEquiv C).2.image (fun b : {y : Q // y ≠ ⊥} => grade ℕ (b : Q)) = S₂ := by
  have hpos (b : {y : Q // y ≠ ⊥}) : 0 < grade ℕ (b : Q) :=
    bot_le.trans_lt (grade_strictMono (bot_lt_iff_ne_bot.2 b.property))
  constructor
  · intro h
    constructor <;> ext i
    · simp only [mem_image, mem_finsetEquiv_fst]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (grade_inl_mem_iff h₂ a).1 (h ▸ mem_image_grade_iff.2 (Or.inl ⟨a, ha, rfl⟩))
      · intro hi
        obtain h' | ⟨b, -, hb⟩ := mem_image_grade_iff.1 (h ▸ mem_union_left _ hi)
        · exact h'
        · have := h₁ i hi
          have := hpos b
          omega
    · simp only [mem_image, mem_finsetEquiv_snd]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact (grade_inr_mem_iff h₁ b).1 (h ▸ mem_image_grade_iff.2 (Or.inr ⟨b, hb, rfl⟩))
      · intro hi
        obtain ⟨a, -, ha⟩ | ⟨b, hb, hbi⟩ :=
          mem_image_grade_iff.1 (h ▸ mem_union_right _ (mem_image_of_mem _ hi))
        · have := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 a.property)
          have : i ≠ 0 := fun h => h₂ (h ▸ hi)
          omega
        · exact ⟨b, hb, by omega⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    rw [mem_image_grade_iff]
    simp only [mem_union, mem_image, mem_finsetEquiv_fst, mem_finsetEquiv_snd,
      exists_exists_and_eq_and, add_comm (grade ℕ (⊤ : P) - 1)]

/-- **The flag f-vector of a join.** If `P` has rank `p`, then for `S₁ ⊆ [0, p - 1]` and
`S₂ ⊆ [1, ∞)`, `α_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = α_P(S₁) α_Q(S₂)`. -/
theorem flagF_union_image_add (h₁ : ∀ i ∈ S₁, i < grade ℕ (⊤ : P)) (h₂ : 0 ∉ S₂) :
    flagF (PosetJoin P Q) (S₁ ∪ S₂.image (· + (grade ℕ (⊤ : P) - 1))) =
      flagF P S₁ * flagF Q S₂ := by
  rw [flagF_eq_natCard, flagF_eq_natCard_subtype P (p := (· ≠ ⊤)) (S := S₁),
    flagF_eq_natCard_subtype Q (p := (· ≠ ⊥)) (S := S₂), ← Nat.card_prod]
  · refine Nat.card_congr ((finsetEquiv.subtypeEquiv fun C => ?_).trans Equiv.subtypeProdEquivProd)
    have hl : ((finsetEquiv C).1 : Set {x : P // x ≠ ⊤}) = inl ⁻¹' (C : Set (PosetJoin P Q)) :=
      Set.ext fun _ => mem_finsetEquiv_fst
    have hr : ((finsetEquiv C).2 : Set {y : Q // y ≠ ⊥}) = inr ⁻¹' (C : Set (PosetJoin P Q)) :=
      Set.ext fun _ => mem_finsetEquiv_snd
    rw [isChain_iff, image_grade_eq_iff h₁ h₂, hl, hr, and_and_and_comm]
  · rintro y hy rfl
    exact h₂ (by simpa using hy)
  · rintro x hx rfl
    exact (h₁ _ hx).false

/-- **The flag h-vector of a join.** If `P` has rank `p`, then for `S₁ ⊆ [0, p - 1]` and
`S₂ ⊆ [1, ∞)`, `β_{P * Q}(S₁ ∪ (S₂ + (p - 1))) = β_P(S₁) β_Q(S₂)`. -/
theorem flagH_union_image_add (h₁ : ∀ i ∈ S₁, i < grade ℕ (⊤ : P)) (h₂ : 0 ∉ S₂) :
    flagH (PosetJoin P Q) (S₁ ∪ S₂.image (· + (grade ℕ (⊤ : P) - 1))) =
      flagH P S₁ * flagH Q S₂ := by
  set k := grade ℕ (⊤ : P) - 1
  have hdisj : Disjoint S₁ (S₂.image (· + k)) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
    have := h₁ _ hi
    have : j ≠ 0 := fun h => h₂ (h ▸ hj)
    omega
  have hinj : Function.Injective (· + k) := add_left_injective k
  rw [flagH_def, flagH_def, flagH_def, sum_powerset_union hdisj, powerset_image, sum_mul_sum]
  refine sum_congr rfl fun T₁ hT₁ => ?_
  rw [sum_image (image_injective hinj).injOn]
  refine sum_congr rfl fun T₂ hT₂ => ?_
  rw [mem_powerset] at hT₁ hT₂
  have hcard : #((S₁ ∪ S₂.image (· + k)) \ (T₁ ∪ T₂.image (· + k))) = #(S₁ \ T₁) + #(S₂ \ T₂) := by
    rw [card_sdiff_of_subset (union_subset_union hT₁ (image_subset_image hT₂)),
      card_union_of_disjoint hdisj,
      card_union_of_disjoint (hdisj.mono hT₁ (image_subset_image hT₂)),
      card_image_of_injective _ hinj, card_image_of_injective _ hinj,
      card_sdiff_of_subset hT₁, card_sdiff_of_subset hT₂]
    have := card_le_card hT₁
    have := card_le_card hT₂
    omega
  rw [hcard, flagF_union_image_add (fun i hi => h₁ i (hT₁ hi)) (fun h => h₂ (hT₂ h)), pow_add]
  push_cast
  ring

end PosetJoin

end TauCeti
