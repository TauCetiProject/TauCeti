/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

import Mathlib.Data.List.Lex
import TauCeti.Data.List.Sort

/-!
# Ordered skew monoids

For each element `a` of a linear order `B`, consider a rewriting operation on the elements
below `a`. Write `act a` for its extension by the identity. Assume the following laws.
* `act a b < a` whenever `b < a`;
* `act a` is strictly monotone on `{b | b < a}`;
* `act a (act b c) = act (act a b) (act a c)` whenever `c < b < a`.

These axioms define a cancellative monoid `TauCeti.OrderedSkewMonoid α` whose elements are sorted
lists `b₀ ≤ b₁ ≤ ⋯ ≤ bₙ₋₁` of elements of `B`, with multiplication determined by the commutation
relations `a * b = act a b * a` for `b < a`. This is an abstraction of Jategaonkar's monoids with
a basis.

Comparing sorted lists lexicographically from their largest entry gives a linear order on this
monoid for which left multiplication is strictly monotone. Hence the monoid has unique products
(`TwoUniqueProds`), whatever the linear order `B`.

## Main definitions

* `TauCeti.SkewBasisAction`: the rewriting axioms on a linear order `B`.
* `TauCeti.OrderedSkewMonoid`: the cancellative monoid of sorted lists over `B`.
* `TauCeti.OrderedSkewMonoid.of`: the generator embedding `B → OrderedSkewMonoid α`.
* `TauCeti.OrderedSkewMonoid.lift`: extend a family satisfying the relations to a homomorphism.
* `TauCeti.OrderedSkewMonoid.submonoidOfClosed`, `submonoidLt`, `submonoidLe`: closed submonoids
  and initial-segment submonoids.
* `TauCeti.OrderedSkewMonoid.shiftHom`: the injective endomorphism of `submonoidLt α b` induced by
  conjugation by `of α b`.
* `TauCeti.OrderedSkewMonoid.submonoidLeEquivProd`: the decomposition
  `submonoidLe α b ≃ submonoidLt α b × ℕ`.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §3 (Definition and Lemma 3.4, pp. 425–426, 429–430).
-/

public section

namespace TauCeti

open Cardinal

/-- Rewriting data on a linear order `B` presenting a cancellative monoid with generators `B` and
commutation relations `a * b = act a b * a` for `b < a`. -/
@[ext]
structure SkewBasisAction (B : Type*) [LinearOrder B] where
  /-- For b < a, the unique generator c < a with a * b = c * a in the associated monoid. -/
  rewriteLt (a b : B) (h : b < a) : B
  /-- Rewriting stays below the larger generator. -/
  rewriteLt_lt : ∀ {a b : B} (h : b < a), rewriteLt a b h < a
  /-- Rewriting preserves strict order below the larger generator. -/
  rewriteLt_strict : ∀ {a b c : B} (h : b < c) (k : c < a),
    rewriteLt a b (h.trans k) < rewriteLt a c k
  /-- The rewrites of a decreasing triple agree. -/
  braid : ∀ {a b c : B} (h : c < b) (k : b < a),
    rewriteLt a (rewriteLt b c h) ((rewriteLt_lt h).trans k) =
      rewriteLt (rewriteLt a b k) (rewriteLt a c (h.trans k)) (rewriteLt_strict h k)

namespace SkewBasisAction

variable {B : Type*} [LinearOrder B] (α : SkewBasisAction B)

/-- Extend rewriting below a by the identity elsewhere, for mapping over lists. -/
def act (a b : B) : B := if h : b < a then α.rewriteLt a b h else b

theorem act_of_lt {a b : B} (h : b < a) : α.act a b = α.rewriteLt a b h :=
  dite_eq_left h

theorem act_lt {a b : B} (h : b < a) : α.act a b < a := by
  rw [α.act_of_lt h]
  exact α.rewriteLt_lt h

theorem act_lt_act {a b c : B} (h : b < c) (k : c < a) : α.act a b < α.act a c := by
  rw [α.act_of_lt (h.trans k), α.act_of_lt k]
  exact α.rewriteLt_strict h k

theorem act_braid {a b c : B} (h : c < b) (k : b < a) :
    α.act a (α.act b c) = α.act (α.act a b) (α.act a c) := by
  rw [α.act_of_lt ((α.act_lt h).trans k), α.act_of_lt (α.act_lt_act h k)]
  simp only [act, dite_eq_left h, dite_eq_left k, dite_eq_left (h.trans k)]
  exact α.braid h k

/-- Monotonicity of `act a` on `{b | b < a}`. -/
theorem act_mono {a b c : B} (hbc : b ≤ c) (hca : c < a) : α.act a b ≤ α.act a c := by
  obtain rfl | hlt := hbc.eq_or_lt
  · exact le_rfl
  · exact (α.act_lt_act hlt hca).le

/-- Injectivity of `act a` on `{b | b < a}`. -/
theorem eq_of_act_eq_act {a b c : B} (hb : b < a) (hc : c < a) (h : α.act a b = α.act a c) :
    b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact ((α.act_lt_act hlt hc).ne h).elim
  · rfl
  · exact ((α.act_lt_act hgt hb).ne h.symm).elim

/-- Restrict a `SkewBasisAction` to a subset closed under `act a b` for `b < a`. -/
def restrict (S : Set B) (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S) : SkewBasisAction S where
  rewriteLt a b h := ⟨α.act a b, hS a a.property b b.property h⟩
  rewriteLt_lt h := α.act_lt h
  rewriteLt_strict h k := α.act_lt_act h k
  braid h k := Subtype.ext (α.act_braid h k)

@[simp] theorem coe_restrict_act {S : Set B}
    {hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S} {a b : S} (h : b < a) :
    ((α.restrict S hS).act a b : B) = α.act a b := by
  rw [act_of_lt _ h]
  rfl

end SkewBasisAction

/-- Insert a generator `a` from the left into a list of generators, rewriting every entry `< a`
past `a` via `α.act a`. -/
def OrderedSkewMonoid.insertList {B : Type*} [LinearOrder B] (α : SkewBasisAction B) (a : B) :
    List B → List B
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else α.act a b :: insertList α a bs

/-- The cancellative monoid of sorted lists over `B` with multiplication induced by a
`SkewBasisAction`. -/
@[ext]
structure OrderedSkewMonoid {B : Type*} [LinearOrder B] (α : SkewBasisAction B) where
  /-- The underlying sorted list of generators. -/
  val : List B
  /-- The generators appear in weakly increasing order. -/
  sorted : val.Pairwise (· ≤ ·)

namespace OrderedSkewMonoid

variable {B : Type*} [LinearOrder B] {α : SkewBasisAction B}

/-! ### Rewriting helper lemmas on `insertList` -/

@[simp]
theorem insertList_nil (a : B) : insertList α a [] = [a] := (rfl)

theorem insertList_cons_of_le {a b : B} (h : a ≤ b) (bs : List B) :
    insertList α a (b :: bs) = a :: b :: bs := by
  simp [insertList, h]

theorem insertList_cons_of_lt {a b : B} (h : b < a) (bs : List B) :
    insertList α a (b :: bs) = α.act a b :: insertList α a bs := by
  simp [insertList, not_le.mpr h]

theorem insertList_eq_cons_of_forall_le {a : B} {l : List B} (hl : ∀ b ∈ l, a ≤ b) :
    insertList α a l = a :: l := by
  cases l with
  | nil => rfl
  | cons b bs => exact insertList_cons_of_le (hl b List.mem_cons_self) bs

theorem insertList_eq_map_append {a : B} {l : List B} (hl : ∀ b ∈ l, b < a) :
    insertList α a l = l.map (α.act a) ++ [a] := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [insertList_cons_of_lt (hl b List.mem_cons_self),
      ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc), List.map_cons, List.cons_append]

@[simp]
theorem length_insertList (a : B) (l : List B) :
    (insertList α a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : a ≤ b
    · rw [insertList_cons_of_le h, List.length_cons]
    · rw [insertList_cons_of_lt (not_le.mp h)]; simp [ih]

private theorem mem_insertList_imp {a x : B} {l : List B} (hl : l.Pairwise (· ≤ ·)) :
    x ∈ insertList α a l → x = a ∨ ∃ b ∈ l, (a ≤ b ∧ x = b) ∨ (b < a ∧ x = α.act a b) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.pairwise_cons] at hl
    by_cases h : a ≤ b
    · rw [insertList_cons_of_le h]
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr ⟨x, List.mem_cons_self, Or.inl ⟨h, rfl⟩⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, Or.inl ⟨h.trans (hl.1 x hx), rfl⟩⟩
    · have hba : b < a := not_le.mp h
      rw [insertList_cons_of_lt hba]
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨b, List.mem_cons_self, Or.inr ⟨hba, rfl⟩⟩
      · rcases ih hl.2 hx with rfl | ⟨c, hc, hcx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hcx⟩

theorem pairwise_insertList {a : B} {l : List B} (hl : l.Pairwise (· ≤ ·)) :
    (insertList α a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons b bs ih =>
    rw [List.pairwise_cons] at hl
    by_cases h : a ≤ b
    · rw [insertList_cons_of_le h, List.pairwise_cons]
      exact ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (fun hcb ↦ hcb ▸ h)
        fun hcb ↦ h.trans (hl.1 c hcb), List.pairwise_cons.mpr hl⟩
    · have hba : b < a := not_le.mp h
      rw [insertList_cons_of_lt hba, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ih hl.2⟩
      rcases mem_insertList_imp (α := α) hl.2 hx with rfl | ⟨c, hc, ⟨hax, rfl⟩ | ⟨hca, rfl⟩⟩
      · exact (α.act_lt hba).le
      · exact (α.act_lt hba).le.trans hax
      · exact α.act_mono (hl.1 c hc) hca

private theorem insertList_braid {a b : B} (hba : b < a) (l : List B) :
    insertList α a (insertList α b l) = insertList α (α.act a b) (insertList α a l) := by
  induction l with
  | nil =>
    rw [insertList_nil, insertList_nil, insertList_cons_of_lt hba, insertList_nil,
      insertList_cons_of_le (α.act_lt hba).le]
  | cons c cs ih =>
    by_cases hbc : b ≤ c
    · rw [insertList_cons_of_le hbc]
      by_cases hac : a ≤ c
      · rw [insertList_cons_of_lt hba, insertList_cons_of_le hac,
          insertList_cons_of_le (α.act_lt hba).le]
      · have hca : c < a := not_le.mp hac
        rw [insertList_cons_of_lt hba, insertList_cons_of_lt hca,
          insertList_cons_of_le (α.act_mono hbc hca)]
    · have hcb : c < b := not_le.mp hbc
      have hca : c < a := hcb.trans hba
      rw [insertList_cons_of_lt hcb, insertList_cons_of_lt hca,
        insertList_cons_of_lt ((α.act_lt hcb).trans hba),
        insertList_cons_of_lt (α.act_lt_act hcb hba), ih, α.act_braid hcb hba]

private theorem insertList_foldr (a : B) (l₁ l₂ : List B) :
    insertList α a (l₁.foldr (insertList α) l₂) =
      (insertList α a l₁).foldr (insertList α) l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldr_cons]
    by_cases h : a ≤ b
    · rw [insertList_cons_of_le h, List.foldr_cons, List.foldr_cons]
    · have hba : b < a := not_le.mp h
      rw [insertList_cons_of_lt hba, List.foldr_cons, ← ih, insertList_braid hba]

private theorem insertList_injective (a : B) : Function.Injective (insertList α a) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    have := congrArg List.length h
    simp only [length_insertList, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons b₁ bs₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      have := congrArg List.length h
      simp only [length_insertList, List.length_cons, List.length_nil] at this
      omega
    | cons b₂ bs₂ =>
      by_cases h₁ : a ≤ b₁ <;> by_cases h₂ : a ≤ b₂
      · rw [insertList_cons_of_le h₁, insertList_cons_of_le h₂] at h
        simpa using h
      · have hb₂ : b₂ < a := not_le.mp h₂
        rw [insertList_cons_of_le h₁, insertList_cons_of_lt hb₂] at h
        exact ((α.act_lt hb₂).ne (List.cons.inj h).1.symm).elim
      · have hb₁ : b₁ < a := not_le.mp h₁
        rw [insertList_cons_of_lt hb₁, insertList_cons_of_le h₂] at h
        exact ((α.act_lt hb₁).ne (List.cons.inj h).1).elim
      · have hb₁ : b₁ < a := not_le.mp h₁
        have hb₂ : b₂ < a := not_le.mp h₂
        rw [insertList_cons_of_lt hb₁, insertList_cons_of_lt hb₂] at h
        obtain ⟨hh, ht⟩ := List.cons.inj h
        rw [α.eq_of_act_eq_act hb₁ hb₂ hh, ih ht]

private theorem pairwise_foldr_insertList (l₁ l₂ : List B) (h₂ : l₂.Pairwise (· ≤ ·)) :
    (l₁.foldr (insertList α) l₂).Pairwise (· ≤ ·) := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih => exact pairwise_insertList ih

private theorem length_foldr_insertList (l₁ l₂ : List B) :
    (l₁.foldr (insertList α) l₂).length = l₁.length + l₂.length := by
  induction l₁ with
  | nil => simp
  | cons a as ih => simp [List.foldr_cons, length_insertList, ih]; omega

private theorem insertList_append_singleton_of_le {x b : B} {xs : List B}
    (hx : x ≤ b) :
    insertList α x (xs ++ [b]) = insertList α x xs ++ [b] := by
  induction xs with
  | nil => simp [insertList_cons_of_le hx]
  | cons d ds ih =>
    rw [List.cons_append]
    by_cases h : x ≤ d
    · rw [insertList_cons_of_le h, insertList_cons_of_le h, List.cons_append, List.cons_append]
    · rw [insertList_cons_of_lt (not_le.mp h), insertList_cons_of_lt (not_le.mp h), ih,
        List.cons_append]

/-! ### Monoid structure and cancellation -/

instance : One (OrderedSkewMonoid α) where
  one := ⟨[], .nil⟩

instance : Mul (OrderedSkewMonoid α) where
  mul m₁ m₂ := ⟨m₁.val.foldr (insertList α) m₂.val, by
    exact pairwise_foldr_insertList _ _ m₂.sorted⟩

@[simp] theorem val_one : (1 : OrderedSkewMonoid α).val = [] := (rfl)

theorem val_mul (m₁ m₂ : OrderedSkewMonoid α) :
    (m₁ * m₂).val = m₁.val.foldr (insertList α) m₂.val := (rfl)

@[simp] theorem length_val_mul (m₁ m₂ : OrderedSkewMonoid α) :
    (m₁ * m₂).val.length = m₁.val.length + m₂.val.length :=
  length_foldr_insertList m₁.val m₂.val

private theorem foldr_insertList_eq_append {l₁ l₂ : List B}
    (h : (l₁ ++ l₂).Pairwise (· ≤ ·)) :
    l₁.foldr (insertList α) l₂ = l₁ ++ l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, List.pairwise_cons] at h
    rw [List.foldr_cons, ih h.2, insertList_eq_cons_of_forall_le h.1, List.cons_append]

theorem val_mul_of_forall_le {m₁ m₂ : OrderedSkewMonoid α}
    (h : ∀ a ∈ m₁.val, ∀ b ∈ m₂.val, a ≤ b) :
    (m₁ * m₂).val = m₁.val ++ m₂.val :=
  foldr_insertList_eq_append (List.pairwise_append.mpr ⟨m₁.sorted, m₂.sorted, h⟩)

instance : Monoid (OrderedSkewMonoid α) where
  one_mul _ := OrderedSkewMonoid.ext rfl
  mul_one m := OrderedSkewMonoid.ext <| by
    rw [val_mul_of_forall_le (by simp), val_one, List.append_nil]
  mul_assoc := fun ⟨l₁, hl₁⟩ ⟨l₂, _⟩ ⟨l₃, _⟩ ↦ OrderedSkewMonoid.ext <| by
    -- Expand the two products to induct on the first list.
    change (l₁.foldr (insertList α) l₂).foldr (insertList α) l₃ =
      l₁.foldr (insertList α) (l₂.foldr (insertList α) l₃)
    induction l₁ with
    | nil => rfl
    | cons a as ih =>
      rw [List.pairwise_cons] at hl₁
      simp only [List.foldr_cons]
      rw [← insertList_foldr]
      exact congrArg (insertList α a) (ih hl₁.2)

/-- The generator corresponding to `b : B`. -/
def of (α : SkewBasisAction B) (b : B) : OrderedSkewMonoid α :=
  ⟨[b], List.pairwise_singleton _ _⟩

@[simp] theorem val_of (b : B) : (of α b).val = [b] := (rfl)

theorem of_injective : Function.Injective (of α) := fun _ _ h ↦ by
  simpa using congrArg OrderedSkewMonoid.val h

theorem val_of_mul (a : B) (m : OrderedSkewMonoid α) :
    (of α a * m).val = insertList α a m.val := (rfl)

theorem of_mul_of_of_lt {a b : B} (h : b < a) :
    of α a * of α b = of α (α.act a b) * of α a :=
  OrderedSkewMonoid.ext <| by
    simp [val_of_mul, insertList_cons_of_lt h, insertList_cons_of_le (α.act_lt h).le]

theorem val_of_mul_of_of_le {a b : B} (h : a ≤ b) :
    (of α a * of α b).val = [a, b] := by
  rw [val_mul_of_forall_le (by simpa using h), val_of, val_of, List.singleton_append]

theorem val_mul_of_of_forall_le {m : OrderedSkewMonoid α} {a : B} (hm : ∀ b ∈ m.val, b ≤ a) :
    (m * of α a).val = m.val ++ [a] := by
  rw [val_mul_of_forall_le, val_of]
  simpa using hm

@[simp] theorem prod_map_of (m : OrderedSkewMonoid α) : (m.val.map (of α)).prod = m := by
  rcases m with ⟨l, h⟩
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    -- Project the nonempty normal form to its list.
    change ((a :: l).map (of α)).prod = _
    rw [List.map_cons, List.prod_cons, ih hl]
    exact OrderedSkewMonoid.ext (insertList_eq_cons_of_forall_le ha)

theorem closure_range_of (α : SkewBasisAction B) :
    Submonoid.closure (Set.range (of α)) = ⊤ := by
  refine top_unique fun m _ ↦ ?_
  rw [← prod_map_of m]
  refine list_prod_mem fun x hx ↦ Submonoid.subset_closure ?_
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact Set.mem_range_self _

section Lift

variable {N : Type*} [Monoid N]

@[ext] theorem hom_ext {g g' : OrderedSkewMonoid α →* N}
    (h : ∀ b, g (of α b) = g' (of α b)) : g = g' := by
  ext m
  rw [← prod_map_of m, map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact congrArg (fun f ↦ (m.val.map f).prod) (funext h : g ∘ of α = g' ∘ of α)

variable (f : B → N) (hf : ∀ a b, b < a → f a * f b = f (α.act a b) * f a)

include hf in
private theorem prod_map_insertList (a : B) (l : List B) :
    ((insertList α a l).map f).prod = f a * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases le_or_gt a b with h | h
    · rw [insertList_cons_of_le h, List.map_cons, List.prod_cons]
    · rw [insertList_cons_of_lt h, List.map_cons, List.prod_cons, ih, List.map_cons,
        List.prod_cons, ← mul_assoc, ← hf a b h, mul_assoc]

/-- The unique homomorphism extending a family satisfying the rewriting relations. -/
def lift (hf : ∀ a b, b < a → f a * f b = f (α.act a b) * f a) : OrderedSkewMonoid α →* N where
  toFun m := (m.val.map f).prod
  map_one' := rfl
  map_mul' m n := by
    rw [val_mul]
    induction m.val with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, prod_map_insertList f hf, ih, List.map_cons, List.prod_cons, mul_assoc]

@[simp] theorem lift_of (b : B) : lift f hf (of α b) = f b := by
  -- Evaluate the lift on the one-letter list.
  change ([b].map f).prod = _
  simp

theorem lift_unique (g : OrderedSkewMonoid α →* N) (hg : ∀ b, g (of α b) = f b) :
    g = lift f hf :=
  hom_ext fun b ↦ (hg b).trans (lift_of f hf b).symm

end Lift

private theorem mul_of_snoc_of_lt (l : List B) (hl : l.Pairwise (· ≤ ·))
    {b a : B} (hbl : ∀ c ∈ l, c ≤ b) (hab : a < b) :
    (l ++ [b]).foldr (insertList α) [a] = l.foldr (insertList α) [α.act b a] ++ [b] := by
  rw [List.foldr_append, List.foldr_cons, List.foldr_nil, insertList_cons_of_lt hab, insertList_nil]
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.pairwise_cons] at hl
    rw [List.foldr_cons, List.foldr_cons,
      ih hl.2 fun d hd ↦ hbl d (List.mem_cons_of_mem _ hd)]
    exact insertList_append_singleton_of_le (hbl c List.mem_cons_self)

private theorem snoc_le_of_pairwise {l : List B} {b : B}
    (hs : (l ++ [b]).Pairwise (· ≤ ·)) :
    l.Pairwise (· ≤ ·) ∧ (∀ c ∈ l, c ≤ b) ∧ ∀ c ∈ l ++ [b], c ≤ b := by
  have h := List.pairwise_append.mp hs
  have hb : ∀ c ∈ l, c ≤ b := fun c hc ↦ h.2.2 c hc b (List.mem_singleton_self _)
  exact ⟨h.1, hb, fun c hc ↦ (List.mem_append.mp hc).elim (hb c)
    fun hc ↦ (List.mem_singleton.mp hc) ▸ le_rfl⟩

private theorem mul_of_le_ne_mul_of_lt {l₁ l₂ : List B} {b₁ b₂ a : B}
    (hl₁ : l₁.Pairwise (· ≤ ·)) (hb₁ : ∀ c ∈ l₁, c ≤ b₁)
    (hl₂ : l₂.Pairwise (· ≤ ·)) (hb₂ : ∀ c ∈ l₂, c ≤ b₂)
    (hlen : l₁.length = l₂.length) (h1 : b₁ ≤ a) (h2 : a < b₂) :
    (l₁ ++ [b₁]).foldr (insertList α) [a] ≠ (l₂ ++ [b₂]).foldr (insertList α) [a] := by
  intro hval
  have hm₁ : ∀ c ∈ l₁ ++ [b₁], c ≤ a := fun c hc ↦
    (List.mem_append.mp hc).elim (fun h ↦ (hb₁ c h).trans h1)
      fun h ↦ (List.mem_singleton.mp h) ▸ h1
  have hL : (l₁ ++ [b₁]).foldr (insertList α) [a] = (l₁ ++ [b₁]) ++ [a] :=
    foldr_insertList_eq_append (List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨hl₁, List.pairwise_singleton _ _,
        fun c hc d hd ↦ (List.mem_singleton.mp hd) ▸ hb₁ c hc⟩, List.pairwise_singleton _ _,
        fun c hc d hd ↦ (List.mem_singleton.mp hd) ▸ hm₁ c hc⟩)
  rw [hL, mul_of_snoc_of_lt l₂ hl₂ hb₂ h2] at hval
  have hlast := List.append_inj_right hval (by
    simp only [length_foldr_insertList, List.length_append, List.length_singleton]
    omega)
  exact h2.ne (List.singleton_injective hlast)

private theorem mul_right_cancel_of : ∀ (n : ℕ) {m₁ m₂ : OrderedSkewMonoid α} {a : B},
    m₁.val.length = n → m₁ * of α a = m₂ * of α a → m₁ = m₂
  | n, m₁, m₂, a, hn, h => by
    have hval := congrArg OrderedSkewMonoid.val h
    have hlen : m₁.val.length = m₂.val.length := by
      have := congrArg List.length hval
      simp only [length_val_mul, val_of, List.length_singleton] at this; omega
    cases h₁ : m₁.val using List.reverseRecOn with
    | nil =>
      exact OrderedSkewMonoid.ext <| by
        rw [h₁]
        exact (List.eq_nil_of_length_eq_zero (by rw [← hlen, h₁, List.length_nil])).symm
    | append_singleton l₁ b₁ =>
      cases h₂ : m₂.val using List.reverseRecOn with
      | nil => rw [h₁, h₂] at hlen; simp at hlen
      | append_singleton l₂ b₂ =>
        obtain ⟨hl₁, hb₁, hm₁⟩ := snoc_le_of_pairwise (h₁ ▸ m₁.sorted)
        obtain ⟨hl₂, hb₂, hm₂⟩ := snoc_le_of_pairwise (h₂ ▸ m₂.sorted)
        have hllen : l₁.length = l₂.length := by
          have h1l := congrArg List.length h₁; have h2l := congrArg List.length h₂
          simp only [List.length_append, List.length_singleton] at *; omega
        have hlen₁ : l₁.length < n := by
          have := congrArg List.length h₁
          simp only [List.length_append, List.length_singleton] at this; omega
        by_cases h1 : b₁ ≤ a <;> by_cases h2 : b₂ ≤ a
        · rw [val_mul_of_of_forall_le (by rw [h₁]; exact fun c hc ↦ (hm₁ c hc).trans h1),
            val_mul_of_of_forall_le (by rw [h₂]; exact fun c hc ↦ (hm₂ c hc).trans h2)] at hval
          exact OrderedSkewMonoid.ext (List.append_cancel_right hval)
        · rw [val_mul, val_mul, val_of, h₁, h₂] at hval
          exact (mul_of_le_ne_mul_of_lt hl₁ hb₁ hl₂ hb₂ hllen h1 (not_le.mp h2) hval).elim
        · rw [val_mul, val_mul, val_of, h₁, h₂] at hval
          exact (mul_of_le_ne_mul_of_lt hl₂ hb₂ hl₁ hb₁ hllen.symm h2 (not_le.mp h1) hval.symm).elim
        · rw [val_mul, val_mul, val_of, h₁, h₂, mul_of_snoc_of_lt l₁ hl₁ hb₁ (not_le.mp h1),
            mul_of_snoc_of_lt l₂ hl₂ hb₂ (not_le.mp h2)] at hval
          obtain ⟨hpref, hlast⟩ := List.append_inj hval (by
            simp only [length_foldr_insertList, List.length_singleton, hllen])
          have hb : b₁ = b₂ := List.singleton_injective hlast
          subst hb
          have heq := mul_right_cancel_of l₁.length (m₁ := ⟨l₁, hl₁⟩) (m₂ := ⟨l₂, hl₂⟩)
            (a := α.act b₁ a) rfl (OrderedSkewMonoid.ext hpref)
          exact OrderedSkewMonoid.ext (by
            rw [h₁, h₂, show l₁ = l₂ from congrArg OrderedSkewMonoid.val heq])
termination_by n => n

instance : IsCancelMul (OrderedSkewMonoid α) where
  mul_left_cancel := fun ⟨l, _⟩ ⟨l₁, _⟩ ⟨l₂, _⟩ h ↦ OrderedSkewMonoid.ext <| by
    have hcancel : ∀ (xs : List B),
        xs.foldr (insertList α) l₁ = xs.foldr (insertList α) l₂ → l₁ = l₂ := fun xs ↦ by
      induction xs with
      | nil => exact id
      | cons a as ih => exact fun h' ↦ ih (insertList_injective a h')
    exact hcancel l (congrArg OrderedSkewMonoid.val h)
  mul_right_cancel := fun ⟨l, hl⟩ m₁ m₂ h ↦ by
    have haux : ∀ (xs : List B) (hxs : xs.Pairwise (· ≤ ·))
        (a₁ a₂ : OrderedSkewMonoid α), a₁ * ⟨xs, hxs⟩ = a₂ * ⟨xs, hxs⟩ → a₁ = a₂ := by
      intro xs
      induction xs with
      | nil =>
        intro hxs a₁ a₂ heq
        have hnil : (⟨[], hxs⟩ : OrderedSkewMonoid α) = 1 :=
          OrderedSkewMonoid.ext (val_one (α := α)).symm
        simpa only [hnil, mul_one] using heq
      | cons a as ih =>
        intro hxs a₁ a₂ heq
        have hl' := List.pairwise_cons.mp hxs
        have hsplit : (⟨a :: as, hxs⟩ : OrderedSkewMonoid α) = of α a * ⟨as, hl'.2⟩ :=
          OrderedSkewMonoid.ext (insertList_eq_cons_of_forall_le hl'.1).symm
        rw [hsplit, ← mul_assoc, ← mul_assoc] at heq
        exact mul_right_cancel_of a₁.val.length rfl (ih hl'.2 _ _ heq)
    exact haux l hl m₁ m₂ h

/-! ### Unique products

Sorted lists are compared lexicographically from their largest entry, that is, through their
reversals. Left multiplication by a generator acts on reversals by `insertDesc`. -/

private def insertDesc (α : SkewBasisAction B) (a : B) : List B → List B
  | [] => [a]
  | b :: bs => if a ≤ b then b :: insertDesc α a bs else a :: (b :: bs).map (α.act a)

private theorem reverse_insertList (a : B) {l : List B} (hl : l.Pairwise (· ≤ ·)) :
    (insertList α a l).reverse = insertDesc α a l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    obtain ⟨hl, -, hb⟩ := snoc_le_of_pairwise hl
    rw [List.reverse_concat, insertDesc]
    split_ifs with h
    · rw [insertList_append_singleton_of_le h, List.reverse_concat, ih hl]
    · rw [insertList_eq_map_append fun c hc ↦ (hb c hc).trans_lt (not_le.mp h),
        List.reverse_concat, ← List.map_reverse, List.reverse_concat]

private theorem exists_insertDesc_eq_cons (a : B) (l : List B) :
    ∃ c cs, insertDesc α a l = c :: cs ∧ a ≤ c := by
  cases l with
  | nil => exact ⟨a, [], rfl, le_rfl⟩
  | cons b bs =>
    by_cases h : a ≤ b
    · exact ⟨b, _, ite_eq_left h, h⟩
    · exact ⟨a, _, ite_eq_right h, le_rfl⟩

private theorem map_act_lex {a : B} {l l' : List B} (hl : ∀ c ∈ l', c < a)
    (h : List.Lex (· < ·) l l') : List.Lex (· < ·) (l.map (α.act a)) (l'.map (α.act a)) := by
  induction h with
  | nil => exact .nil
  | rel h => exact .rel (α.act_lt_act h (hl _ List.mem_cons_self))
  | cons _ ih => exact .cons (ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))

private theorem insertDesc_lex (a : B) {l l' : List B} (hl' : l'.Pairwise (· ≥ ·))
    (h : List.Lex (· < ·) l l') :
    List.Lex (· < ·) (insertDesc α a l) (insertDesc α a l') := by
  induction h with
  | @nil c cs =>
    by_cases hac : a ≤ c
    · rw [insertDesc, insertDesc, ite_eq_left hac]
      obtain hlt | rfl := hac.lt_or_eq
      · exact .rel hlt
      · obtain ⟨d, ds, hd, -⟩ := exists_insertDesc_eq_cons (α := α) a cs
        exact .cons (hd ▸ .nil)
    · rw [insertDesc, insertDesc, ite_eq_right hac]
      exact .cons .nil
  | @cons b bs cs h ih =>
    by_cases hab : a ≤ b
    · rw [insertDesc, insertDesc, ite_eq_left hab, ite_eq_left hab]
      exact .cons (ih hl'.of_cons)
    · rw [insertDesc, insertDesc, ite_eq_right hab, ite_eq_right hab]
      refine .cons (map_act_lex (fun c hc ↦ ?_) (.cons h))
      exact ((List.mem_cons.mp hc).elim (·.le) (List.rel_of_pairwise_cons hl' ·)).trans_lt
        (not_le.mp hab)
  | @rel b bs c cs hbc =>
    by_cases hab : a ≤ b
    · rw [insertDesc, insertDesc, ite_eq_left hab, ite_eq_left (hab.trans hbc.le)]
      exact .rel hbc
    by_cases hac : a ≤ c
    · rw [insertDesc, insertDesc, ite_eq_right hab, ite_eq_left hac]
      obtain hlt | rfl := hac.lt_or_eq
      · exact .rel hlt
      · obtain ⟨d, ds, hd, had⟩ := exists_insertDesc_eq_cons (α := α) a cs
        exact .cons (hd ▸ .rel ((α.act_lt (not_le.mp hab)).trans_le had))
    · rw [insertDesc, insertDesc, ite_eq_right hab, ite_eq_right hac]
      refine .cons (map_act_lex (fun d hd ↦ ?_) (.rel hbc))
      exact ((List.mem_cons.mp hd).elim (·.le) (List.rel_of_pairwise_cons hl' ·)).trans_lt
        (not_le.mp hac)

/-- `OrderedSkewMonoid α` has unique products, for every linear order `B`. In particular its monoid
algebra over a semiring without zero divisors has no zero divisors. -/
instance : TwoUniqueProds (OrderedSkewMonoid α) :=
  letI : LinearOrder (OrderedSkewMonoid α) :=
    LinearOrder.lift' (fun m ↦ m.val.reverse) fun _ _ h ↦
      OrderedSkewMonoid.ext (List.reverse_injective h)
  haveI : MulLeftStrictMono (OrderedSkewMonoid α) := ⟨fun m m₁ m₂ h ↦ by
    -- Unfold the lifted lexicographic order on reversed lists and both products.
    change List.Lex (· < ·) (m.val.foldr (insertList α) m₁.val).reverse
      (m.val.foldr (insertList α) m₂.val).reverse
    induction m.val with
    | nil => exact h
    | cons a as ih =>
      have h₂ := pairwise_foldr_insertList (α := α) as _ m₂.sorted
      rw [List.foldr_cons, List.foldr_cons, reverse_insertList a h₂,
        reverse_insertList a (pairwise_foldr_insertList as _ m₁.sorted)]
      exact insertDesc_lex a (List.pairwise_reverse.mpr h₂) ih⟩
  inferInstance

/-- The cardinality of `OrderedSkewMonoid α` is at most `max ℵ₀ #B`. -/
theorem cardinalMk_le : #(OrderedSkewMonoid α) ≤ max ℵ₀ #B :=
  (mk_le_of_injective (f := OrderedSkewMonoid.val) fun _ _ h ↦ OrderedSkewMonoid.ext h).trans
    (mk_list_le_max B)

/-! ### Closed submonoids and initial segments -/

/-- The submonoid generated by a subset `S ⊆ B` closed under `act a b` for `b < a`. -/
def submonoidOfClosed (α : SkewBasisAction B) (S : Set B)
    (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S) : Submonoid (OrderedSkewMonoid α) where
  carrier := {m | ∀ b ∈ m.val, b ∈ S}
  one_mem' := by simp
  mul_mem' {m₁ m₂} h₁ h₂ := by
    have hfold : ∀ (l₁ : List B), (∀ x ∈ l₁, x ∈ S) →
        ∀ (l₂ : List B), l₂.Pairwise (· ≤ ·) → (∀ x ∈ l₂, x ∈ S) →
          ∀ x ∈ l₁.foldr (insertList α) l₂, x ∈ S := fun l₁ ↦ by
      induction l₁ with
      | nil => exact fun _ _ _ hl₂ ↦ hl₂
      | cons a as ih =>
        intro hl₁ l₂ hs₂ hl₂ x hx
        rw [List.foldr_cons] at hx
        have htail_pw : (as.foldr (insertList α) l₂).Pairwise (· ≤ ·) :=
          pairwise_foldr_insertList as l₂ hs₂
        have htail := ih (fun d hd ↦ hl₁ d (List.mem_cons_of_mem _ hd)) l₂ hs₂ hl₂
        rcases mem_insertList_imp (α := α) htail_pw hx with rfl | ⟨c, hc, ⟨_, rfl⟩ | ⟨hca, rfl⟩⟩
        · exact hl₁ _ List.mem_cons_self
        · exact htail x hc
        · exact hS _ (hl₁ _ List.mem_cons_self) _ (htail c hc) hca
    exact hfold m₁.val h₁ m₂.val m₂.sorted h₂

theorem submonoidOfClosed_eq_closure (S : Set B)
    (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S) :
    submonoidOfClosed α S hS = Submonoid.closure (of α '' S) := by
  refine le_antisymm (fun m hm ↦ ?_) (Submonoid.closure_le.mpr ?_)
  · rw [← prod_map_of m]
    refine list_prod_mem fun x hx ↦ Submonoid.subset_closure ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ⟨b, hm b hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩ c hc
    exact (List.mem_singleton.mp hc).symm ▸ hb

private theorem insertList_restrict_map (S : Set B)
    (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S) (a : S) (l : List S) :
    (insertList (α.restrict S hS) a l).map Subtype.val =
      insertList α a.val (l.map Subtype.val) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : a.val ≤ b.val
    · rw [List.map_cons, insertList_cons_of_le (show a ≤ b from h),
        insertList_cons_of_le h, List.map_cons, List.map_cons]
    · have hba : b.val < a.val := not_le.mp h
      rw [List.map_cons, insertList_cons_of_lt (show b < a from hba),
        insertList_cons_of_lt hba, List.map_cons, ih]
      rw [α.coe_restrict_act (show b < a from hba)]

/-- The monoid isomorphism identifying `OrderedSkewMonoid (α.restrict S hS)` with
`submonoidOfClosed α S hS`. -/
def mulEquivSubmonoidOfClosed (α : SkewBasisAction B) (S : Set B)
    (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S) :
    OrderedSkewMonoid (α.restrict S hS) ≃* submonoidOfClosed α S hS where
  toFun m := ⟨⟨m.val.map Subtype.val, m.sorted.map Subtype.val fun _ _ h ↦ h⟩,
    fun _ hx ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.property⟩
  invFun m := ⟨m.val.val.attachWith (· ∈ S) m.property,
    m.val.sorted.pmap m.property fun _ _ _ _ h ↦ h⟩
  left_inv _ := OrderedSkewMonoid.ext <|
    List.map_injective_iff.mpr Subtype.val_injective (List.attachWith_map_subtype_val _)
  right_inv _ := Subtype.ext <| OrderedSkewMonoid.ext <| List.attachWith_map_subtype_val _
  map_mul' m₁ m₂ := Subtype.ext <| OrderedSkewMonoid.ext <| by
    have hfold : ∀ (l₁ : List S),
        (l₁.foldr (insertList (α.restrict S hS)) m₂.val).map Subtype.val =
          (l₁.map Subtype.val).foldr (insertList α) (m₂.val.map Subtype.val) := fun l₁ ↦ by
      induction l₁ with
      | nil => rfl
      | cons a as ih =>
        rw [List.foldr_cons, List.map_cons, List.foldr_cons, insertList_restrict_map, ih]
    exact hfold m₁.val

@[simp] theorem mem_submonoidOfClosed {S : Set B}
    {hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S} {m : OrderedSkewMonoid α} :
    m ∈ submonoidOfClosed α S hS ↔ ∀ x ∈ m.val, x ∈ S := Iff.rfl

section Restrict

variable (S : Set B) (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S)

@[simp] theorem val_val_mulEquivSubmonoidOfClosed (m : OrderedSkewMonoid (α.restrict S hS)) :
    (mulEquivSubmonoidOfClosed α S hS m).val.val = m.val.map Subtype.val := (rfl)

@[simp] theorem mulEquivSubmonoidOfClosed_of (b : S) :
    (mulEquivSubmonoidOfClosed α S hS (of _ b)).val = of α b := (rfl)

@[simp] theorem val_mulEquivSubmonoidOfClosed_symm (m : submonoidOfClosed α S hS) :
    ((mulEquivSubmonoidOfClosed α S hS).symm m).val =
      m.val.val.attachWith (· ∈ S) (mem_submonoidOfClosed.mp m.property) := (rfl)

end Restrict

/-- The strict initial segment submonoid generated by `{c | c < b}`. -/
def submonoidLt (α : SkewBasisAction B) (b : B) : Submonoid (OrderedSkewMonoid α) :=
  submonoidOfClosed α {c | c < b} fun _ ha _ _ hba ↦ (α.act_lt hba).trans ha

/-- The weak initial segment submonoid generated by `{c | c ≤ b}`. -/
def submonoidLe (α : SkewBasisAction B) (b : B) : Submonoid (OrderedSkewMonoid α) :=
  submonoidOfClosed α {c | c ≤ b} fun _ ha _ _ hba ↦ (α.act_lt hba).le.trans ha

private def shiftFun (α : SkewBasisAction B) (b : B) (m : submonoidLt α b) : submonoidLt α b :=
  ⟨⟨m.val.val.map (α.act b),
    List.pairwise_map.mpr (m.val.sorted.imp_of_mem fun {c d} _ hd hcd ↦
      α.act_mono hcd (m.property d hd))⟩,
    fun _ hx ↦ by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact α.act_lt (m.property c hc)⟩

private theorem of_mul_eq_shiftFun_mul_of (b : B) (m : submonoidLt α b) :
    of α b * m.val = (shiftFun α b m).val * of α b :=
  OrderedSkewMonoid.ext <| by
    rw [val_of_mul, insertList_eq_map_append m.property,
      val_mul_of_of_forall_le fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (α.act_lt (m.property c hc)).le]
    -- The underlying list of shiftFun is the pointwise rewrite by definition.
    rfl

/-- The injective endomorphism of `submonoidLt α b` induced by conjugation by `of α b`. -/
def shiftHom (α : SkewBasisAction B) (b : B) : submonoidLt α b →* submonoidLt α b where
  toFun := shiftFun α b
  map_one' := Subtype.ext (OrderedSkewMonoid.ext rfl)
  map_mul' m₁ m₂ := by
    apply Subtype.ext
    apply mul_right_cancel (b := of α b)
    calc (shiftFun α b (m₁ * m₂)).val * of α b
        = of α b * (m₁ * m₂).val := (of_mul_eq_shiftFun_mul_of b (m₁ * m₂)).symm
      _ = (of α b * m₁.val) * m₂.val := by rw [Submonoid.coe_mul, mul_assoc]
      _ = (shiftFun α b m₁).val * (of α b * m₂.val) := by
            rw [of_mul_eq_shiftFun_mul_of b m₁, mul_assoc]
      _ = (shiftFun α b m₁ * shiftFun α b m₂).val * of α b := by
            rw [of_mul_eq_shiftFun_mul_of b m₂, ← mul_assoc, Submonoid.coe_mul]

theorem of_mul_eq_shiftHom_mul_of (b : B) (m : submonoidLt α b) :
    of α b * m.val = (shiftHom α b m).val * of α b :=
  of_mul_eq_shiftFun_mul_of b m

theorem shiftHom_injective (b : B) : Function.Injective (shiftHom α b) := fun m₁ m₂ h ↦ by
  apply Subtype.ext
  apply mul_left_cancel (a := of α b)
  rw [of_mul_eq_shiftHom_mul_of, of_mul_eq_shiftHom_mul_of, h]

@[simp] theorem mem_submonoidLt {b : B} {m : OrderedSkewMonoid α} :
    m ∈ submonoidLt α b ↔ ∀ x ∈ m.val, x < b := Iff.rfl

@[simp] theorem val_val_shiftHom (b : B) (m : submonoidLt α b) :
    (shiftHom α b m).val.val = m.val.val.map (α.act b) := (rfl)

@[simp] theorem coe_shiftHom_of {b c : B} (h : c < b) :
    (shiftHom α b ⟨of α c, mem_submonoidLt.mpr (by simpa using h)⟩).val =
      of α (α.act b c) := (rfl)

private theorem val_of_pow (b : B) (n : ℕ) : (of α b ^ n).val = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', val_of_mul, ih, insertList_eq_cons_of_forall_le (by simp), List.replicate_succ]

private theorem val_submonoidLt_mul_of_pow {b : B} (u : submonoidLt α b) (n : ℕ) :
    (u.val * of α b ^ n).val = u.val.val ++ List.replicate n b := by
  rw [val_mul_of_forall_le, val_of_pow]
  intro c hc d hd
  rw [val_of_pow] at hd
  exact (List.mem_replicate.mp hd).2 ▸ (u.property c hc).le

/-- The bijection `submonoidLe α b ≃ submonoidLt α b × ℕ` decomposing each element as
`u * (of α b)^n`. -/
def submonoidLeEquivProd (α : SkewBasisAction B) (b : B) :
    submonoidLe α b ≃ submonoidLt α b × ℕ where
  toFun m :=
    (⟨⟨m.val.val.filter (fun c ↦ decide (c < b)), m.val.sorted.filter _⟩,
      fun _ hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2⟩,
     m.val.val.count b)
  invFun p :=
    ⟨p.1.val * of α b ^ p.2,
      mul_mem (fun c hc ↦ (p.1.property c hc).le)
        (pow_mem (fun _ hx ↦ (List.mem_singleton.mp hx).le) _)⟩
  left_inv m := Subtype.ext <| OrderedSkewMonoid.ext <| by
    -- Expand the split and recombination maps being defined.
    change ((⟨⟨m.val.val.filter (fun c ↦ decide (c < b)), _⟩, _⟩ : submonoidLt α b).val *
      of α b ^ m.val.val.count b).val = m.val.val
    rw [val_submonoidLt_mul_of_pow]
    exact (List.eq_filter_lt_append_replicate_count m.val.sorted m.property).symm
  right_inv p := by
    refine Prod.ext (Subtype.ext (OrderedSkewMonoid.ext ?_)) ?_
    -- Evaluate the two components of the split on the recombined product.
    · change (p.1.val * of α b ^ p.2).val.filter (fun c ↦ decide (c < b)) = p.1.val.val
      rw [val_submonoidLt_mul_of_pow, List.filter_append,
        List.filter_eq_self.mpr fun c hc ↦ decide_eq_true (show c < b from p.1.property c hc),
        List.filter_eq_nil_iff.mpr fun c hc ↦ by
          have := (List.mem_replicate.mp hc).2
          subst this
          simp,
        List.append_nil]
    · change (p.1.val * of α b ^ p.2).val.count b = p.2
      rw [val_submonoidLt_mul_of_pow, List.count_append,
        List.count_eq_zero.mpr fun hb ↦ (p.1.property b hb).false,
        List.count_replicate_self, zero_add]

/-- The inclusion `submonoidLt α b →* submonoidLe α b`. -/
def submonoidLtToLe (α : SkewBasisAction B) (b : B) : submonoidLt α b →* submonoidLe α b :=
  Submonoid.inclusion fun _ hm c hc ↦ (hm c hc).le

/-- The generator `of α b` viewed in `submonoidLe α b`. -/
def ofLe (α : SkewBasisAction B) (b : B) : submonoidLe α b :=
  ⟨of α b, fun _ hx ↦ (List.mem_singleton.mp hx).le⟩

@[simp] theorem mem_submonoidLe {b : B} {m : OrderedSkewMonoid α} :
    m ∈ submonoidLe α b ↔ ∀ x ∈ m.val, x ≤ b := Iff.rfl

theorem submonoidLe_le_submonoidLt {c b : B} (hcb : c < b) :
    submonoidLe α c ≤ submonoidLt α b :=
  fun _ hm x hx ↦ (hm x hx).trans_lt hcb

@[simp] theorem coe_ofLe (b : B) : (ofLe α b : OrderedSkewMonoid α) = of α b := (rfl)

@[simp] theorem coe_submonoidLtToLe (b : B) (m : submonoidLt α b) :
    (submonoidLtToLe α b m : OrderedSkewMonoid α) = m.val := (rfl)

@[simp] theorem submonoidLeEquivProd_symm_apply (b : B) (p : submonoidLt α b × ℕ) :
    (submonoidLeEquivProd α b).symm p = submonoidLtToLe α b p.1 * ofLe α b ^ p.2 := (rfl)

end OrderedSkewMonoid

end TauCeti
