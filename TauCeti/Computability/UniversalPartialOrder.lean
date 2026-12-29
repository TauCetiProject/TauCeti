/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.RelIso.Basic
import TauCeti.Computability.Primrec.FiniteSet

/-!
# A primitive recursive universal countable partial order

There is a primitive recursive partial order on `ℕ` into which every countable partial order
embeds. It reduces statements about all countable partial orders to statements about a single
computable one.

An element of the universal order is a pair `(n, R)` of a number `n` and a transitive antisymmetric
relation `R` on `{0, …, n}`. A partial order on `ℕ` embeds by sending `n` to `(n, R)`, where `R` is
the restriction of the order to `{0, …, n}`. Two pairs `(n, R)` and `(k, S)` are compared through
the numbers `m` on whose initial segments `{0, …, m}` the relations `R` and `S` agree:
`(n, R) ≤ (k, S)` when `R n m` and `S m k` for such an `m`, or when the pairs are equal.
Pairs are coded by numbers, and the numbers that are not codes are comparable only to themselves.

## Main results

* `TauCeti.exists_isPartialOrder_primrecRel_forall_nonempty_relEmbedding`: there is a primitive
  recursive partial order on `ℕ` into which every countable partial order embeds.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorem 5.1.15.
-/

public section

namespace TauCeti

namespace UniversalPartialOrder

variable {x y z : ℕ}

/-- The binary relation on the naturals coded by the second coordinate of `x`. -/
private def Rel (x i j : ℕ) : Prop :=
  Nat.pair i j ∈ Finset.equivBitIndices x.unpair.2

/-- The numbers `x` coding a pair `(n, R)` of a number `n` and a transitive antisymmetric relation
`R` on `{0, …, n}`. -/
private structure IsCode (x : ℕ) : Prop where
  le {i j : ℕ} (h : Rel x i j) : i ≤ x.unpair.1 ∧ j ≤ x.unpair.1
  trans {i j k : ℕ} (hij : Rel x i j) (hjk : Rel x j k) : Rel x i k
  antisymm {i j : ℕ} (hij : Rel x i j) (hji : Rel x j i) : i = j

/-- The universal order: `(n, R)` lies below `(k, S)` when `R n m` and `S m k` for some `m` such
that `R` and `S` agree on `{0, …, m}`. -/
private def LE (x y : ℕ) : Prop :=
  x = y ∨ IsCode x ∧ IsCode y ∧ ∃ m ≤ x.unpair.1, (∀ i ≤ m, ∀ j ≤ m, Rel x i j ↔ Rel y i j) ∧
    Rel x x.unpair.1 m ∧ Rel y m y.unpair.1

private theorem LE.trans (hxy : LE x y) (hyz : LE y z) : LE x z := by
  obtain rfl | ⟨hx, hy, m, hm, hag, hxm, hmy⟩ := hxy
  · exact hyz
  obtain rfl | ⟨-, hz, l, -, hag', hyl, hlz⟩ := hyz
  · exact .inr ⟨hx, hy, m, hm, hag, hxm, hmy⟩
  -- the smaller of the two intermediate numbers witnesses the composite
  have hml := hy.trans hmy hyl
  obtain h | h := le_total m l
  · exact .inr ⟨hx, hz, m, hm,
      fun i hi j hj => (hag i hi j hj).trans (hag' i (hi.trans h) j (hj.trans h)), hxm,
      hz.trans ((hag' m h l le_rfl).1 hml) hlz⟩
  · exact .inr ⟨hx, hz, l, h.trans hm,
      fun i hi j hj => (hag i (hi.trans h) j (hj.trans h)).trans (hag' i hi j hj),
      hx.trans hxm ((hag m le_rfl l h).2 hml), hlz⟩

private theorem LE.antisymm (hxy : LE x y) (hyx : LE y x) : x = y := by
  obtain rfl | ⟨hx, hy, m, hm, hag, hxm, hmy⟩ := hxy
  · rfl
  obtain rfl | ⟨-, -, l, hl, hag', hyl, hlx⟩ := hyx
  · rfl
  -- both intermediate numbers are the first coordinate of `x`, and that of `y`
  have hml := hy.trans hmy hyl
  have hlm := hx.trans hlx hxm
  have h : m = l := by
    obtain h | h := le_total m l
    · exact hx.antisymm ((hag' m h l le_rfl).1 hml) hlm
    · exact hy.antisymm hml ((hag l h m le_rfl).1 hlm)
  subst h
  have hxn := hx.antisymm hxm hlx
  have hyn := hy.antisymm hmy hyl
  -- the relations agree up to that number, and hold nowhere else
  refine Nat.pairEquiv.symm.injective <| Prod.ext (hxn.trans hyn) <|
    Finset.equivBitIndices.injective <| Finset.ext fun p => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := Nat.pairEquiv.surjective p
  exact ⟨fun h => (hag i (hxn ▸ (hx.le h).1) j (hxn ▸ (hx.le h).2)).1 h,
    fun h => (hag i (hyn ▸ (hy.le h).1) j (hyn ▸ (hy.le h).2)).2 h⟩

private theorem isPartialOrder_LE : IsPartialOrder ℕ LE where
  refl _ := .inl rfl
  trans _ _ _ := LE.trans
  antisymm _ _ := LE.antisymm

/-! ### Primitive recursion -/

private theorem primrecPred_rel {α : Type*} [Primcodable α] {f g h : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : PrimrecPred fun a => Rel (f a) (g a) (h a) :=
  Primrec.mem_equivBitIndices.comp (Primrec.snd.comp (Primrec.unpair.comp hf))
    (Primrec₂.natPair.comp hg hh)

/-- `IsCode`, with its quantifiers ranging over the elements of the coded finite set. -/
private theorem isCode_iff : IsCode x ↔
    (∀ p ∈ x.unpair.2.bitIndices, p.unpair.1 ≤ x.unpair.1 ∧ p.unpair.2 ≤ x.unpair.1) ∧
    (∀ p ∈ x.unpair.2.bitIndices, ∀ q ∈ x.unpair.2.bitIndices, p.unpair.2 = q.unpair.1 →
      Rel x p.unpair.1 q.unpair.2) ∧
    ∀ p ∈ x.unpair.2.bitIndices, Rel x p.unpair.2 p.unpair.1 → p.unpair.1 = p.unpair.2 := by
  have hmem (p : ℕ) : p ∈ x.unpair.2.bitIndices ↔ Rel x p.unpair.1 p.unpair.2 := by simp [Rel]
  simp only [hmem]
  refine ⟨fun h => ⟨fun _ => h.le, fun _ hp _ hq hpq => h.trans hp (hpq ▸ hq),
    fun _ => h.antisymm⟩, fun ⟨hle, htr, has⟩ => ⟨fun {i j} h => ?_, fun {i j k} hij hjk => ?_,
    fun {i j} hij hji => ?_⟩⟩
  · simpa using hle (Nat.pair i j) (by simpa using h)
  · simpa using htr (Nat.pair i j) (by simpa using hij) (Nat.pair j k) (by simpa using hjk)
  · simpa using has (Nat.pair i j) (by simpa using hij) (by simpa using hji)

private theorem primrecPred_isCode : PrimrecPred IsCode := by
  have hbits : Primrec fun x : ℕ => x.unpair.2.bitIndices :=
    Primrec.nat_bitIndices.comp (Primrec.snd.comp Primrec.unpair)
  have hfst : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hsnd : Primrec fun x : ℕ => x.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hle : PrimrecRel fun p x : ℕ => p.unpair.1 ≤ x.unpair.1 ∧ p.unpair.2 ≤ x.unpair.1 :=
    (Primrec.nat_le.comp (hfst.comp Primrec.fst) (hfst.comp Primrec.snd)).and
      (Primrec.nat_le.comp (hsnd.comp Primrec.fst) (hfst.comp Primrec.snd))
  have htr : PrimrecRel fun (q : ℕ) (a : ℕ × ℕ) => ¬a.1.unpair.2 = q.unpair.1 ∨
      Rel a.2 a.1.unpair.1 q.unpair.2 :=
    (Primrec.eq.comp (hsnd.comp (Primrec.fst.comp Primrec.snd)) (hfst.comp Primrec.fst)).not.or
      (primrecPred_rel (Primrec.snd.comp Primrec.snd) (hfst.comp (Primrec.fst.comp Primrec.snd))
        (hsnd.comp Primrec.fst))
  have htr' : PrimrecRel fun p x : ℕ => ∀ q ∈ x.unpair.2.bitIndices,
      ¬p.unpair.2 = q.unpair.1 ∨ Rel x p.unpair.1 q.unpair.2 :=
    htr.forall_mem_list.comp (hbits.comp Primrec.snd) Primrec.id
  have has : PrimrecRel fun p x : ℕ => ¬Rel x p.unpair.2 p.unpair.1 ∨ p.unpair.1 = p.unpair.2 :=
    (primrecPred_rel Primrec.snd (hsnd.comp Primrec.fst) (hfst.comp Primrec.fst)).not.or
      (Primrec.eq.comp (hfst.comp Primrec.fst) (hsnd.comp Primrec.fst))
  refine ((hle.forall_mem_list.comp hbits .id).and
    ((htr'.forall_mem_list.comp hbits .id).and (has.forall_mem_list.comp hbits .id))).of_eq
      fun x => ?_
  simp only [isCode_iff, imp_iff_not_or, id]

/-- Agreement of the coded relations on an initial segment is primitive recursive. -/
private theorem primrecRel_agree : PrimrecRel fun (m : ℕ) (a : ℕ × ℕ) =>
    ∀ i ∈ List.range (m + 1), ∀ j ∈ List.range (m + 1), Rel a.1 i j ↔ Rel a.2 i j := by
  have hrel : PrimrecRel fun (j : ℕ) (a : ℕ × ℕ × ℕ × ℕ) =>
      Rel a.2.2.1 a.1 j ↔ Rel a.2.2.2 a.1 j := by
    have hi : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
    have hxy : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have h₁ := primrecPred_rel (Primrec.fst.comp hxy) hi Primrec.fst
    have h₂ := primrecPred_rel (Primrec.snd.comp hxy) hi Primrec.fst
    exact ((h₁.and h₂).or (h₁.not.and h₂.not)).of_eq fun _ => iff_iff_and_or_not_and_not.symm
  have hrow : PrimrecRel fun (i : ℕ) (a : ℕ × ℕ × ℕ) =>
      ∀ j ∈ List.range (a.1 + 1), Rel a.2.1 i j ↔ Rel a.2.2 i j :=
    hrel.forall_mem_list.comp (Primrec.list_range.comp <| Primrec.succ.comp <|
      Primrec.fst.comp Primrec.snd) Primrec.id
  exact hrow.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) Primrec.id

private theorem primrecRel_LE : PrimrecRel LE := by
  have hfst : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hx : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hm : PrimrecRel fun (m : ℕ) (a : ℕ × ℕ) =>
      (∀ i ∈ List.range (m + 1), ∀ j ∈ List.range (m + 1), Rel a.1 i j ↔ Rel a.2 i j) ∧
        Rel a.1 a.1.unpair.1 m ∧ Rel a.2 m a.2.unpair.1 :=
    primrecRel_agree.and ((primrecPred_rel hx (hfst.comp hx) Primrec.fst).and
      (primrecPred_rel hy Primrec.fst (hfst.comp hy)))
  refine (Primrec.eq.or ((primrecPred_isCode.comp Primrec.fst).and
    ((primrecPred_isCode.comp Primrec.snd).and
      (hm.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp (hfst.comp Primrec.fst)))
        Primrec.id)))).of_eq
      fun a => ?_
  simp only [LE, List.mem_range, Nat.lt_succ_iff, Nat.succ_eq_add_one, id]

/-! ### Universality -/

/-- The code of the pair `(n, R)`, for `R` the restriction of the relation `s` to `{0, …, n}`. -/
private noncomputable def code (s : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.pair n <| Finset.equivBitIndices.symm <|
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => s p.1 p.2).map
      Nat.pairEquiv.toEmbedding

variable {s : ℕ → ℕ → Prop} {n i j : ℕ}

private theorem unpair_code_fst : (code s n).unpair.1 = n := by simp [code]

private theorem rel_code : Rel (code s n) i j ↔ (i ≤ n ∧ j ≤ n) ∧ s i j := by
  simp only [Rel, code, Nat.unpair_pair, Equiv.apply_symm_apply, Finset.mem_map_equiv]
  simp

private theorem LE_code_iff [IsTrans ℕ s] [Std.Antisymm s] {n k : ℕ} (hn : s n n) (hk : s k k) :
    LE (code s n) (code s k) ↔ s n k := by
  have hcode (n : ℕ) : IsCode (code s n) :=
    ⟨fun h => by simpa only [unpair_code_fst] using (rel_code.1 h).1,
      fun hij hjk => rel_code.2 ⟨⟨(rel_code.1 hij).1.1, (rel_code.1 hjk).1.2⟩,
        _root_.trans (rel_code.1 hij).2 (rel_code.1 hjk).2⟩,
      fun hij hji => antisymm (rel_code.1 hij).2 (rel_code.1 hji).2⟩
  simp only [LE, unpair_code_fst, rel_code]
  refine ⟨?_, fun h => .inr ⟨hcode n, hcode k, min n k, by omega, by grind, ?_⟩⟩
  · rintro (h | ⟨-, -, m, -, -, h₁, h₂⟩)
    · have : n = k := by simpa only [unpair_code_fst] using congrArg (·.unpair.1) h
      exact this ▸ hn
    · exact _root_.trans h₁.2 h₂.2
  · obtain h' | h' := le_total n k <;> simp [h', h, hn, hk]

end UniversalPartialOrder

open UniversalPartialOrder in
/-- **A computable universal partial order.** There is a primitive recursive partial order on the
naturals into which every countable partial order embeds. -/
theorem exists_isPartialOrder_primrecRel_forall_nonempty_relEmbedding :
    ∃ r : ℕ → ℕ → Prop, IsPartialOrder ℕ r ∧ PrimrecRel r ∧
      ∀ (α : Type*) [Countable α] (s : α → α → Prop) [IsPartialOrder α s], Nonempty (s ↪r r) := by
  refine ⟨LE, isPartialOrder_LE, primrecRel_LE, fun α _ s _ => ?_⟩
  obtain ⟨e, he⟩ := exists_injective_nat α
  -- `s`, carried to the range of `e` in `ℕ`, is transitive and antisymmetric
  have : IsTrans ℕ (Relation.Map s e e) := IsTrans.map fun a b hab => he hab ▸ refl a
  have : Std.Antisymm (Relation.Map s e e) :=
    ⟨by rintro _ _ ⟨a, b, hab, rfl, rfl⟩ ⟨b', a', hba, hb, ha⟩
        exact congrArg e (antisymm hab (he hb ▸ he ha ▸ hba))⟩
  have hmap (a b : α) : LE (code (Relation.Map s e e) (e a)) (code (Relation.Map s e e) (e b)) ↔
      s a b := by
    have hrefl (a : α) : Relation.Map s e e (e a) (e a) := ⟨a, a, refl a, rfl, rfl⟩
    rw [LE_code_iff (hrefl a) (hrefl b), Relation.map_apply_apply he he]
  exact ⟨⟨⟨fun a => code (Relation.Map s e e) (e a), fun a b hab => antisymm (r := s)
    ((hmap a b).1 (.inl hab)) ((hmap b a).1 (.inl hab.symm))⟩, hmap _ _⟩⟩

end TauCeti
