/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sidon sets

A finite set `A` in a type with an addition is a *Sidon set* (`Finset.IsSidon`) when its pairwise
sums are all different: `a + b = c + d` with `a, b, c, d ∈ A` forces `(a, b) = (c, d)` or
`(a, b) = (d, c)`. This is the strong form of the definition: in a group with an element of order
two it also forbids `a + a = b + b` with `a ≠ b`. In groups without elements of order two it agrees
with the definition by counting representations used in O'Bryant's survey, which asks that every
element have at most two ordered representations `a + b`; `{0, 1} ⊆ ℤ/2` satisfies that condition
but is not a Sidon set here.

In an abelian group a Sidon set is equivalently a set whose differences of distinct elements
determine the pair (`Finset.isSidon_iff_sub`). In a commutative monoid, Sidon sets are exactly the
sets whose additive energy is as small as commutativity permits (`Finset.isSidon_iff_addEnergy`):
the quadruples with `(a₂, b₂) = (a₁, b₁)` or `(a₂, b₂) = (b₁, a₁)` always satisfy
`a₁ + b₁ = a₂ + b₂`, and there are `2|A|² - |A|` of them. Counting differences gives the bound
`|A| (|A| - 1) ≤ |G| - 1` in a finite abelian group `G`
(`Finset.IsSidon.card_mul_card_sub_one_le`).

## Main definitions

* `Finset.IsSidon A`: `A` is a Sidon set. It is decidable, so small examples are checked by
  `decide`.

## Main results

* `Finset.isSidon_iff_sub`: in an abelian group, `A` is a Sidon set if and only if for
  `a, b, c, d ∈ A` with `a ≠ b`, `a - b = c - d` forces `a = c` and `b = d`.
* `Finset.isSidon_iff_addEnergy`: `A` is a Sidon set if and only if `E[A] + |A| = 2|A|²`.
* `Finset.IsSidon.card_mul_card_sub_one_le`: a Sidon set `A` in a finite abelian group `G`
  satisfies `|A| (|A| - 1) ≤ |G| - 1`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), §2, Definition 1 and the paragraph after it.
-/

public section

open scoped Combinatorics.Additive

namespace Finset

variable {G : Type*}

section Add

variable [Add G] {A B : Finset G}

/-- A finite set `A` is a *Sidon set* when `a + b = c + d` with `a, b, c, d ∈ A` forces
`(a, b) = (c, d)` or `(a, b) = (d, c)`. -/
def IsSidon (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∧ b = d ∨ a = d ∧ b = c

/-- Unfolding lemma for `Finset.IsSidon`. -/
theorem isSidon_iff : IsSidon A ↔
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∧ b = d ∨ a = d ∧ b = c :=
  Iff.rfl

/-- In a Sidon set, `a + b = c + d` forces `(a, b) = (c, d)` or `(a, b) = (d, c)`. -/
theorem IsSidon.eq_and_eq_or_eq_and_eq (hA : IsSidon A) {a b c d : G} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (h : a + b = c + d) : a = c ∧ b = d ∨ a = d ∧ b = c :=
  hA a ha b hb c hc d hd h

/-- Being a Sidon set is decidable when equality is, since the condition only quantifies over the
elements of the set. -/
instance [DecidableEq G] : DecidablePred (IsSidon : Finset G → Prop) :=
  fun _ => decidable_of_iff' _ isSidon_iff

/-- A subset of a Sidon set is a Sidon set. -/
theorem IsSidon.mono (hBA : B ⊆ A) (hA : IsSidon A) : IsSidon B :=
  fun _ ha _ hb _ hc _ hd => hA _ (hBA ha) _ (hBA hb) _ (hBA hc) _ (hBA hd)

/-- The empty set is a Sidon set. -/
@[simp]
theorem isSidon_empty : IsSidon (∅ : Finset G) := by
  simp [isSidon_iff]

/-- A one-point set is a Sidon set. -/
@[simp]
theorem isSidon_singleton (a : G) : IsSidon {a} := by
  simp [isSidon_iff]

end Add

/-- In an abelian group, `A` is a Sidon set if and only if every difference `a - b` of two
distinct elements of `A` determines `a` and `b`. -/
theorem isSidon_iff_sub [AddCommGroup G] {A : Finset G} : IsSidon A ↔
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → a - b = c - d → a = c ∧ b = d := by
  refine ⟨fun hA a ha b hb c hc d hd hab h => ?_, fun hA a ha b hb c hc d hd h => ?_⟩
  · rcases hA a ha d hd c hc b hb (by rw [← sub_eq_sub_iff_add_eq_add, h]) with h' | h'
    · exact ⟨h'.1, h'.2.symm⟩
    · exact absurd h'.1 hab
  · by_cases hac : a = c
    · subst hac
      exact .inl ⟨rfl, add_left_cancel h⟩
    · have := hA a ha c hc d hd b hb hac (sub_eq_sub_iff_add_eq_add.2 (by rw [h, add_comm]))
      exact .inr ⟨this.1, this.2.symm⟩

/-- In a Sidon set of an abelian group, `a - b = c - d` with `a ≠ b` forces `a = c` and
`b = d`. -/
theorem IsSidon.eq_and_eq_of_sub_eq_sub [AddCommGroup G] {A : Finset G} (hA : IsSidon A)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hab : a ≠ b)
    (h : a - b = c - d) : a = c ∧ b = d :=
  isSidon_iff_sub.1 hA a ha b hb c hc d hd hab h

section AddCommMonoid

variable [AddCommMonoid G] [DecidableEq G] {A : Finset G}

/-- `A` is a Sidon set if and only if each quadruple counted by its additive energy is
`((a, a), (b, b))` or `((a, b), (b, a))` with `a ≠ b`. -/
private theorem isSidon_iff_filter_subset : IsSidon A ↔
    {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2} ⊆
      (A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))) ∪
        A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1))) := by
  constructor
  · rintro hA ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩ := hx
    simp only [mem_union, mem_image, mem_product, mem_offDiag, Prod.exists, Prod.mk.injEq]
    have := hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h
    grind
  · intro hA a ha b hb c hc d hd h
    have := hA (mem_filter.2 ⟨by simp [ha, hb, hc, hd], h⟩ :
      ((a, c), (b, d)) ∈ {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2})
    simp only [mem_union, mem_image, mem_product, mem_offDiag, Prod.exists, Prod.mk.injEq] at this
    grind

/-- The quadruples `((a, a), (b, b))` and `((a, b), (b, a))` with `a ≠ b` satisfy
`a₁ + b₁ = a₂ + b₂`, and there are `2|A|² - |A|` of them. -/
private theorem card_union_add_card_eq_and_subset :
    #((A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))) ∪
        A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1)))) + #A = 2 * #A ^ 2 ∧
      (A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))) ∪
          A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1))) ⊆
        {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2} := by
  refine ⟨?_, ?_⟩
  · have hdisj : Disjoint ((A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))))
        (A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1)))) := by
      simp only [disjoint_left, mem_image, mem_product, mem_offDiag, Prod.exists]
      grind
    rw [card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun p q h => by simp_all [Prod.ext_iff]),
      card_image_of_injective _ (fun p q h => by simp_all [Prod.ext_iff]), offDiag_card,
      card_product]
    have := Nat.le_mul_self #A
    rw [sq]
    omega
  · intro x hx
    simp only [mem_union, mem_image, mem_product, mem_offDiag, Prod.exists] at hx
    rcases hx with ⟨a, b, ⟨ha, hb⟩, rfl⟩ | ⟨a, b, ⟨ha, hb, -⟩, rfl⟩
    · simp [ha, hb]
    · simp [ha, hb, add_comm]

/-- The energy identity: `A` is a Sidon set if and only if its additive energy `E[A]` satisfies
`E[A] + |A| = 2|A|²`, that is, if and only if the only quadruples `(a₁, a₂, b₁, b₂) ∈ A⁴` with
`a₁ + b₁ = a₂ + b₂` are the `2|A|² - |A|` ones with `(a₂, b₂) = (a₁, b₁)` or
`(a₂, b₂) = (b₁, a₁)`. -/
theorem isSidon_iff_addEnergy : IsSidon A ↔ E[A] + #A = 2 * #A ^ 2 := by
  obtain ⟨hcard, hsub⟩ := card_union_add_card_eq_and_subset (A := A)
  rw [isSidon_iff_filter_subset, addEnergy, ← hcard, Nat.add_right_cancel_iff]
  exact ⟨fun h => congrArg card (Subset.antisymm h hsub),
    fun h => (eq_of_subset_of_card_le hsub h.le).symm.subset⟩

end AddCommMonoid

/-- The counting bound: a Sidon set `A` in a finite abelian group `G` satisfies
`|A| (|A| - 1) ≤ |G| - 1`, because the differences of distinct elements of `A` are distinct and
nonzero. -/
theorem IsSidon.card_mul_card_sub_one_le [AddCommGroup G] [Finite G] {A : Finset G}
    (hA : IsSidon A) : #A * (#A - 1) ≤ Nat.card G - 1 := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← card_univ, ← card_erase_of_mem (mem_univ 0), Nat.mul_sub_one,
    ← offDiag_card]
  refine card_le_card_of_injOn (fun p => p.1 - p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
  · rw [mem_coe, mem_offDiag] at hp
    simpa [sub_eq_zero] using hp.2.2
  · rw [mem_coe, mem_offDiag] at hp hq
    obtain ⟨h₁, h₂⟩ := hA.eq_and_eq_of_sub_eq_sub hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 h
    exact Prod.ext h₁ h₂

/-! ### Examples -/

example : IsSidon ({1, 2, 5, 7} : Finset ℕ) := by decide

example : ¬ IsSidon ({1, 2, 3} : Finset ℕ) := by decide

example : ¬ IsSidon ({0, 1} : Finset (ZMod 2)) := by decide

example : IsSidon ({0, 1, 3} : Finset (ZMod 7)) := by decide

end Finset
