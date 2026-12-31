/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Finset.Basic

/-!
# Sidon sets

A finite set `A` in a type with an addition is a *Sidon set* (`Finset.IsSidon`) when its pairwise
sums are all different: `a + b = c + d` with `a, b, c, d ∈ A` forces `(a, b) = (c, d)` or
`(a, b) = (d, c)`. This is the strong form of the definition: in a group with an element of order
two it also forbids `a + a = b + b` with `a ≠ b`. In abelian groups without elements of order two
it agrees with the definition by counting representations used in O'Bryant's survey, which asks that
every element have at most two ordered representations `a + b`; `{0, 1} ⊆ ℤ/2` satisfies that
condition but is not a Sidon set here. In a noncommutative group `a + b = c + d` with
`{a, b} ≠ {c, d}` need not give a third representation, and the two definitions can differ even
without elements of order two.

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
* `Finset.IsSidon.injOn_sub_offDiag`: in an abelian group, subtraction is injective on the
  off-diagonal pairs of a Sidon set.
* `Finset.isSidon_iff_addEnergy`: in a commutative monoid, `A` is a Sidon set if and only if
  `E[A] + |A| = 2|A|²`.
* `Finset.IsSidon.card_mul_card_sub_one_le`: a Sidon set `A` in a finite abelian group `G`
  satisfies `|A| (|A| - 1) ≤ |G| - 1`.
* `Finset.IsSidon.existsUnique_sub_of_card_le`: if the differences of distinct elements of a
  Sidon set `A` in an abelian group lie in a finite set `S` with `|S| ≤ |A| (|A| - 1)`, then every
  element of `S` is the difference of a unique ordered pair from `A`.
* `Finset.IsSidon.existsUnique_sub_of_card_mul_card_sub_one_eq`: its corollary for
  `S = G \ {0}` in a finite abelian group `G`: when `|A| (|A| - 1) = |G| - 1`, every nonzero group
  element is the difference of a unique ordered pair from `A`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), §2, Definition 1 and the paragraph after it.
-/

public section

open scoped Combinatorics.Additive Pointwise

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

/-- The image of a Sidon set under a map `f` that reflects equalities of sums on it,
`f a + f b = f c + f d → a + b = c + d`, is a Sidon set. -/
theorem IsSidon.image {H : Type*} [Add H] [DecidableEq H] {f : G → H} (hA : IsSidon A)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, f a + f b = f c + f d → a + b = c + d) :
    IsSidon (A.image f) := by
  simp only [isSidon_iff, forall_mem_image]
  intro a ha b hb c hc d hd h
  rcases hA a ha b hb c hc d hd (hsum a ha b hb c hc d hd h) with h' | h'
  · exact .inl ⟨congrArg f h'.1, congrArg f h'.2⟩
  · exact .inr ⟨congrArg f h'.1, congrArg f h'.2⟩

end Add

section AddCancelCommMonoid

variable [AddCancelCommMonoid G] [DecidableEq G] {A : Finset G}

/-- In a cancellative commutative monoid, a translate of `A` is a Sidon set if and only if `A`
is. -/
@[simp]
theorem isSidon_vadd_finset (x : G) : IsSidon (x +ᵥ A) ↔ IsSidon A := by
  have hcancel {a b c d : G} : x + a + (x + b) = x + c + (x + d) ↔ a + b = c + d := by
    rw [add_add_add_comm, add_add_add_comm x c, add_right_inj]
  refine ⟨fun hA a ha b hb c hc d hd h => ?_, fun hA => ?_⟩
  · rcases hA.eq_and_eq_or_eq_and_eq (vadd_mem_vadd_finset ha) (vadd_mem_vadd_finset hb)
      (vadd_mem_vadd_finset hc) (vadd_mem_vadd_finset hd) (hcancel.2 h) with h' | h'
    · exact .inl ⟨add_left_cancel h'.1, add_left_cancel h'.2⟩
    · exact .inr ⟨add_left_cancel h'.1, add_left_cancel h'.2⟩
  · rw [← image_vadd]
    exact hA.image fun _ _ _ _ _ _ _ _ h => hcancel.1 h

end AddCancelCommMonoid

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

/-- The quadruples `((a, a), (b, b))` and `((a, b), (b, a))` with `a ≠ b` of elements of `A`,
which satisfy `a₁ + b₁ = a₂ + b₂` in every commutative monoid. -/
private def trivialQuadruples (A : Finset G) : Finset ((G × G) × G × G) :=
  (A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))) ∪
    A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1)))

omit [AddCommMonoid G] in
/-- Membership in the trivial quadruples. -/
private theorem mem_trivialQuadruples {a₁ a₂ b₁ b₂ : G} :
    ((a₁, a₂), (b₁, b₂)) ∈ trivialQuadruples A ↔
      a₁ ∈ A ∧ b₁ ∈ A ∧ (a₂ = a₁ ∧ b₂ = b₁ ∨ a₁ ≠ b₁ ∧ a₂ = b₁ ∧ b₂ = a₁) := by
  simp only [trivialQuadruples, mem_union, mem_image, mem_product, mem_offDiag, Prod.exists,
    Prod.mk.injEq]
  grind

/-- `A` is a Sidon set if and only if each quadruple counted by its additive energy is
`((a, a), (b, b))` or `((a, b), (b, a))` with `a ≠ b`. -/
private theorem isSidon_iff_filter_subset : IsSidon A ↔
    {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2} ⊆ trivialQuadruples A := by
  constructor
  · rintro hA ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩ := hx
    rw [mem_trivialQuadruples]
    have := hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h
    grind
  · intro hA a ha b hb c hc d hd h
    have := @hA ((a, c), (b, d)) (mem_filter.2 ⟨by simp [ha, hb, hc, hd], h⟩)
    rw [mem_trivialQuadruples] at this
    grind

omit [AddCommMonoid G] in
/-- There are `2|A|² - |A|` trivial quadruples. -/
private theorem card_trivialQuadruples : #(trivialQuadruples A) + #A = 2 * #A ^ 2 := by
  have hdisj : Disjoint ((A ×ˢ A).image (fun p : G × G => ((p.1, p.1), (p.2, p.2))))
      (A.offDiag.image (fun p : G × G => ((p.1, p.2), (p.2, p.1)))) := by
    simp only [disjoint_left, mem_image, mem_product, mem_offDiag, Prod.exists]
    grind
  rw [trivialQuadruples, card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun p q h => by simp_all [Prod.ext_iff]),
    card_image_of_injective _ (fun p q h => by simp_all [Prod.ext_iff]), offDiag_card,
    card_product]
  have := Nat.le_mul_self #A
  rw [sq]
  omega

/-- The trivial quadruples are counted by the additive energy. -/
private theorem trivialQuadruples_subset :
    trivialQuadruples A ⊆ {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2} := by
  rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
  obtain ⟨ha, hb, ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := mem_trivialQuadruples.1 hx
  · simp [ha, hb]
  · simp [ha, hb, add_comm]

/-- The energy identity: in a commutative monoid, `A` is a Sidon set if and only if its additive
energy `E[A]` satisfies `E[A] + |A| = 2|A|²`, that is, if and only if the only quadruples
`(a₁, a₂, b₁, b₂) ∈ A⁴` with
`a₁ + b₁ = a₂ + b₂` are the `2|A|² - |A|` ones with `(a₂, b₂) = (a₁, b₁)` or
`(a₂, b₂) = (b₁, a₁)`. -/
theorem isSidon_iff_addEnergy : IsSidon A ↔ E[A] + #A = 2 * #A ^ 2 := by
  rw [isSidon_iff_filter_subset, addEnergy, ← card_trivialQuadruples, Nat.add_right_cancel_iff]
  exact ⟨fun h => congrArg card (Subset.antisymm h trivialQuadruples_subset),
    fun h => (eq_of_subset_of_card_le trivialQuadruples_subset h.le).symm.subset⟩

end AddCommMonoid

/-- The nonzero differences of a Sidon set in an abelian group distinguish the ordered pairs that
produce them. -/
theorem IsSidon.injOn_sub_offDiag [AddCommGroup G] {A : Finset G}
    (hA : IsSidon A) : Set.InjOn (fun p : G × G => p.1 - p.2) A.offDiag := by
  intro p hp q hq h
  rw [mem_coe, mem_offDiag] at hp hq
  obtain ⟨h₁, h₂⟩ := hA.eq_and_eq_of_sub_eq_sub hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 h
  exact Prod.ext h₁ h₂

/-- The counting bound: a Sidon set `A` in a finite abelian group `G` satisfies
`|A| (|A| - 1) ≤ |G| - 1`, because the differences of distinct elements of `A` are distinct and
nonzero. -/
theorem IsSidon.card_mul_card_sub_one_le [AddCommGroup G] [Finite G] {A : Finset G}
    (hA : IsSidon A) : #A * (#A - 1) ≤ Nat.card G - 1 := by
  classical
  have := Fintype.ofFinite G
  simpa [Nat.card_eq_fintype_card, offDiag_card, Nat.mul_sub_one] using
    card_le_card_of_injOn _ (mapsTo_sub_offDiag_erase_zero A) hA.injOn_sub_offDiag

/-- Let the differences of distinct elements of a Sidon set `A` in an abelian group lie in a finite
set `S` with at most `|A| (|A| - 1)` elements. Then every element of `S` is the difference of a
unique ordered pair from `A`. -/
theorem IsSidon.existsUnique_sub_of_card_le [AddCommGroup G] {A S : Finset G} (hA : IsSidon A)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a - b ∈ S) (hcard : #S ≤ #A * (#A - 1)) {g : G}
    (hg : g ∈ S) : ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = g := by
  classical
  have hmaps : Set.MapsTo (fun p : G × G => p.1 - p.2) A.offDiag S := by
    intro p hp
    rw [mem_coe, mem_offDiag] at hp
    exact hS _ hp.1 _ hp.2.1 hp.2.2
  have hle : #S ≤ #A.offDiag := by rwa [offDiag_card, ← Nat.mul_sub_one]
  obtain ⟨p, hp, hd⟩ := surjOn_of_injOn_of_card_le _ hmaps hA.injOn_sub_offDiag hle hg
  rw [mem_coe, mem_offDiag] at hp
  have hg0 : g ≠ 0 := hd ▸ sub_ne_zero.2 hp.2.2
  refine ⟨p, ⟨hp.1, hp.2.1, hd⟩, fun q hq => ?_⟩
  apply hA.injOn_sub_offDiag _ _ (hq.2.2.trans hd.symm)
  · rw [mem_coe, mem_offDiag]
    exact ⟨hq.1, hq.2.1, sub_ne_zero.mp (hq.2.2 ▸ hg0)⟩
  · exact mem_coe.2 (mem_offDiag.2 hp)

/-- When a Sidon set in a finite abelian group `G` attains the counting bound `|G| - 1`, every
nonzero element of `G` is the difference of a unique ordered pair from the set. -/
theorem IsSidon.existsUnique_sub_of_card_mul_card_sub_one_eq [AddCommGroup G] [Finite G]
    {A : Finset G} (hA : IsSidon A) (hcard : #A * (#A - 1) = Nat.card G - 1)
    {g : G} (hg : g ≠ 0) : ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = g := by
  classical
  have := Fintype.ofFinite G
  refine hA.existsUnique_sub_of_card_le (S := univ.erase 0)
    (fun a _ b _ hab => mem_erase.2 ⟨sub_ne_zero.2 hab, mem_univ _⟩) ?_ (by simp [hg])
  simp [hcard, Nat.card_eq_fintype_card]

/-! ### Examples -/

example : IsSidon ({1, 2, 5, 7} : Finset ℕ) := by decide

example : ¬ IsSidon ({1, 2, 3} : Finset ℕ) := by decide

example : ¬ IsSidon ({0, 1} : Finset (ZMod 2)) := by decide

example : IsSidon ({0, 1, 3} : Finset (ZMod 7)) := by decide

end Finset
