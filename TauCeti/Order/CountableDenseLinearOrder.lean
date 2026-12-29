/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.Bounds.OrderIso
public import Mathlib.Order.CountableDenseLinearOrder
public import TauCeti.Order.Hom.Basic
public import TauCeti.Order.Hom.Set
public import TauCeti.Order.Monotone.Basic

/-!
# Cantor's isomorphism theorem for coloured dense linear orders and for increasing sequences

Let `α` and `β` be countable nonempty linear orders without endpoints, coloured by maps
`c : α → ι` and `d : β → ι` such that every colour class is dense: between any two points of
`α` there is a point of each colour, and likewise in `β`. Then some order isomorphism
`π : α ≃o β` preserves colours, `d ∘ π = c`.

This is the coloured form of Cantor's isomorphism theorem `Order.iso_of_countable_dense`, and the
proof is the same back-and-forth argument through `Order.PartialIso` and the Rasiowa–Sikorski
lemma `Order.idealOfCofinals`: a finite colour-preserving partial isomorphism extends to any new
point, which the density of its colour class supplies in the gap that the order type of the point
prescribes. Taking `α = β` and colours permuted by a bijection of `ι` gives automorphisms realising
every permutation of a dense colouring; such automorphisms of `ℚ` move the vertices of a coded
countable structure when it is unravelled into a coloured linear order.

The second part classifies countable dense linear orders without endpoints carrying a strictly
increasing sequence `c : ℕ → α`. Up to an order isomorphism carrying one sequence to the other,
there are exactly three cases: `c` is unbounded, `c` is bounded with a least upper bound, or `c` is
bounded without one. The sequence cuts the order into the open ray below its first term, the open
intervals between consecutive terms, the terms themselves, the least upper bound if there is one,
and the remaining upper bounds. Corresponding pieces of two such orders are empty, singletons, or
countable dense linear orders without endpoints, so they are isomorphic by Cantor's theorem, and the
isomorphisms of the pieces glue (`OrderIso.ofPreimageEquiv`). This is the order-theoretic content of
Ehrenfeucht's example of a complete theory with exactly three countable models.

## Main results

* `Order.exists_between_finsets_eq`: in a densely coloured nonempty order without endpoints, there
  is a point of any prescribed colour between two finite sets, one entirely below the other.
* `Order.exists_orderIso_comp_eq_of_dense`: the coloured Cantor isomorphism theorem.
* `Order.exists_orderIso_comp_eq_of_strictMono` and
  `Order.exists_orderIso_comp_eq_iff_of_strictMono`: countable dense linear orders without
  endpoints with strictly increasing sequences are isomorphic by an order isomorphism carrying
  one sequence to the other exactly when the sequences are both bounded above or both unbounded,
  and both have a least upper bound or both do not.
* `Set.OrdConnected.nonempty_orderIso`: Cantor's theorem for convex sets without endpoints in
  countable dense linear orders.

## References

* A. Montalbán, *Computable structure theory: within the arithmetic*, the coloured dense orders
  in the proof of Lemma VI.18.
* The construction follows `Order.iso_of_countable_dense` in
  `Mathlib/Order/CountableDenseLinearOrder.lean`, by David Wärn.
* R. L. Vaught, *Denumerable models of complete theories*, in Infinitistic Methods (1961),
  303–321, where Ehrenfeucht's example is given; the classification of increasing sequences is
  its order-theoretic core.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  Chapter 4, which presents Ehrenfeucht's example.
-/

public section

namespace Order

variable {α β ι : Type*} [LinearOrder α] [LinearOrder β]

/-- If every colour class of `c` is dense in a nonempty linear order without endpoints, then between
two finite sets, the first entirely below the second, there is a point of any prescribed colour. -/
theorem exists_between_finsets_eq [NoMinOrder α] [NoMaxOrder α] [Nonempty α] {c : α → ι}
    (hc : ∀ i ⦃a b : α⦄, a < b → ∃ x, a < x ∧ x < b ∧ c x = i) (lo hi : Finset α)
    (lo_lt_hi : ∀ x ∈ lo, ∀ y ∈ hi, x < y) (i : ι) :
    ∃ m, (∀ x ∈ lo, x < m) ∧ (∀ y ∈ hi, m < y) ∧ c m = i := by
  have : DenselyOrdered α :=
    ⟨fun _ _ h ↦ (hc i h).imp fun _ hx ↦ ⟨hx.1, hx.2.1⟩⟩
  obtain ⟨m₁, hlo, hhi⟩ := exists_between_finsets lo hi lo_lt_hi
  obtain ⟨m₂, hm, hhi'⟩ := exists_between_finsets {m₁} hi (by simpa using hhi)
  obtain ⟨m, h₁, h₂, rfl⟩ := hc i (hm m₁ (Finset.mem_singleton_self _))
  exact ⟨m, fun x hx ↦ (hlo x hx).trans h₁, fun y hy ↦ h₂.trans (hhi' y hy), rfl⟩

namespace PartialIso

/-- A colour-preserving finite partial isomorphism from `α` to a densely coloured nonempty order `β`
without endpoints extends to any new point `a` of `α`: some `b` in `β` lies in the gap prescribed by
the domain and carries the colour of `a`.
This is the coloured form of `Order.PartialIso.exists_across`. -/
theorem exists_across_eq [NoMinOrder β] [NoMaxOrder β] [Nonempty β] {c : α → ι}
    {d : β → ι} (hd : ∀ i ⦃a b : β⦄, a < b → ∃ x, a < x ∧ x < b ∧ d x = i)
    (f : PartialIso α β) (hf : ∀ p ∈ f.val, d p.2 = c p.1) (a : α) :
    ∃ b, (∀ p ∈ f.val, cmp p.1 a = cmp p.2 b) ∧ d b = c a := by
  by_cases h : ∃ b, (a, b) ∈ f.val
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, fun p hp ↦ f.prop _ hp _ hb, hf _ hb⟩
  have hlt : ∀ x ∈ {p ∈ f.val | p.1 < a}.image Prod.snd,
      ∀ y ∈ {p ∈ f.val | a < p.1}.image Prod.snd, x < y := by
    simp only [Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩ _ ⟨q, ⟨hq, haq⟩, rfl⟩
    rw [← lt_iff_lt_of_cmp_eq_cmp (f.prop _ hp _ hq)]
    exact hpa.trans haq
  obtain ⟨b, hblo, hbhi, hb⟩ := exists_between_finsets_eq hd _ _ hlt (c a)
  refine ⟨b, fun p hp ↦ ?_, hb⟩
  rcases lt_or_gt_of_ne (fun he : p.1 = a ↦ h ⟨p.2, he ▸ hp⟩) with hpa | hap
  · rw [(cmp_eq_lt_iff _ _).2 hpa, (cmp_eq_lt_iff _ _).2
      (hblo _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hpa⟩)))]
  · rw [(cmp_eq_gt_iff _ _).2 hap, (cmp_eq_gt_iff _ _).2
      (hbhi _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hap⟩)))]

/-- Adding a pair `(a, b)` that is placed compatibly with every pair of a finite partial
isomorphism gives a finite partial isomorphism. -/
def insert (f : PartialIso α β) (a : α) (b : β)
    (hab : ∀ p ∈ f.val, cmp p.1 a = cmp p.2 b) : PartialIso α β :=
  ⟨Insert.insert (a, b) f.val, fun p hp q hq ↦ by
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · simp only [cmp_self_eq_eq]
    · rw [cmp_eq_cmp_symm]
      exact hab _ hq
    · exact hab _ hp
    · exact f.prop _ hp _ hq⟩

@[simp]
theorem val_insert (f : PartialIso α β) (a : α) (b : β)
    (hab : ∀ p ∈ f.val, cmp p.1 a = cmp p.2 b) :
    (f.insert a b hab).val = Insert.insert (a, b) f.val :=
  (rfl)

theorem le_insert (f : PartialIso α β) (a : α) (b : β)
    (hab : ∀ p ∈ f.val, cmp p.1 a = cmp p.2 b) : f ≤ f.insert a b hab :=
  Subtype.coe_le_coe.1 (by rw [val_insert]; exact Finset.subset_insert _ _)

end PartialIso

/-- The finite partial isomorphisms from `α` to `β` sending each point to a point of the same
colour. -/
private abbrev ColouredPartialIso (c : α → ι) (d : β → ι) :=
  {f : PartialIso α β // ∀ p ∈ f.val, d p.2 = c p.1}

/-- The colour-preserving finite partial isomorphisms defined at `a`, a cofinal set when `β` is
nonempty, without endpoints and densely coloured. -/
private def definedAtLeft [NoMinOrder β] [NoMaxOrder β] [Nonempty β] {c : α → ι} {d : β → ι}
    (hd : ∀ i ⦃a b : β⦄, a < b → ∃ x, a < x ∧ x < b ∧ d x = i) (a : α) :
    Cofinal (ColouredPartialIso c d) where
  carrier := {f | ∃ b, (a, b) ∈ f.val.val}
  isCofinal f := by
    obtain ⟨b, hab, hb⟩ := PartialIso.exists_across_eq hd f.val f.property a
    refine ⟨⟨f.val.insert a b hab, ?_⟩, ⟨b, by simp⟩, Subtype.mk_le_mk.2 (f.val.le_insert a b hab)⟩
    intro p hp
    rw [PartialIso.val_insert, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    exacts [hb, f.property p hp]

/-- The colour-preserving finite partial isomorphisms with `b` in their image, a cofinal set when
`α` is nonempty, without endpoints and densely coloured. -/
private def definedAtRight [NoMinOrder α] [NoMaxOrder α] [Nonempty α] {c : α → ι} {d : β → ι}
    (hc : ∀ i ⦃a b : α⦄, a < b → ∃ x, a < x ∧ x < b ∧ c x = i) (b : β) :
    Cofinal (ColouredPartialIso c d) where
  carrier := {f | ∃ a, (a, b) ∈ f.val.val}
  isCofinal f := by
    -- Extend the inverse partial isomorphism at `b`, then insert the reversed pair. The pairs of
    -- `f.comm` are the swapped pairs of `f`, the image under `Equiv.prodComm`.
    have hcomm : ∀ q ∈ f.val.comm.val, c q.2 = d q.1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact (f.property p hp).symm
    obtain ⟨a, hba, ha⟩ := PartialIso.exists_across_eq hc f.val.comm hcomm b
    have hab : ∀ p ∈ f.val.val, cmp p.1 a = cmp p.2 b := fun p hp ↦
      (hba (p.2, p.1) (Finset.mem_image_of_mem _ hp)).symm
    refine ⟨⟨f.val.insert a b hab, ?_⟩, ⟨a, by simp⟩, Subtype.mk_le_mk.2 (f.val.le_insert a b hab)⟩
    intro p hp
    rw [PartialIso.val_insert, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    exacts [ha.symm, f.property p hp]

/-- **Cantor's isomorphism theorem for coloured orders.** Two countable nonempty linear orders
without endpoints, coloured so that every colour class is dense, are isomorphic by an order
isomorphism preserving colours. -/
theorem exists_orderIso_comp_eq_of_dense [Countable α] [NoMinOrder α] [NoMaxOrder α]
    [Nonempty α] [Countable β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β] {c : α → ι}
    {d : β → ι} (hc : ∀ i ⦃a b : α⦄, a < b → ∃ x, a < x ∧ x < b ∧ c x = i)
    (hd : ∀ i ⦃a b : β⦄, a < b → ∃ x, a < x ∧ x < b ∧ d x = i) :
    ∃ π : α ≃o β, d ∘ π = c := by
  cases nonempty_encodable α
  cases nonempty_encodable β
  let D : α ⊕ β → Cofinal (ColouredPartialIso c d) :=
    Sum.elim (definedAtLeft hd) (definedAtRight hc)
  let I : Ideal (ColouredPartialIso c d) := idealOfCofinals ⟨⟨∅, by simp⟩, by simp⟩ D
  have hF (a : α) : ∃ b, ∃ f ∈ I, (a, b) ∈ f.val.val := by
    obtain ⟨f, ⟨b, hb⟩, hf⟩ := cofinal_meets_idealOfCofinals _ D (Sum.inl a)
    exact ⟨b, f, hf, hb⟩
  have hG (b : β) : ∃ a, ∃ f ∈ I, (a, b) ∈ f.val.val := by
    obtain ⟨f, ⟨a, ha⟩, hf⟩ := cofinal_meets_idealOfCofinals _ D (Sum.inr b)
    exact ⟨a, f, hf, ha⟩
  choose F hF using hF
  choose G hG using hG
  refine ⟨OrderIso.ofCmpEqCmp F G fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · obtain ⟨f, hf, ha⟩ := hF a
    obtain ⟨g, hg, hb⟩ := hG b
    obtain ⟨h, -, fh, gh⟩ := I.directed _ hf _ hg
    exact h.val.prop (a, _) (fh ha) (_, b) (gh hb)
  · obtain ⟨f, -, ha⟩ := hF a
    exact f.property _ ha

end Order

/-! ### Order isomorphisms between pieces of linear orders -/

/-- **Cantor's theorem for convex sets.** Two convex sets in countable dense linear orders, with no
least and no greatest element, both empty or both nonempty, are order isomorphic. -/
theorem Set.OrdConnected.nonempty_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Countable α] [DenselyOrdered α] [Countable β] [DenselyOrdered β] {s : Set α} {t : Set β}
    (hs' : s.OrdConnected) (ht' : t.OrdConnected)
    (hs : ∀ a ∈ s, (∃ b ∈ s, b < a) ∧ ∃ b ∈ s, a < b)
    (ht : ∀ a ∈ t, (∃ b ∈ t, b < a) ∧ ∃ b ∈ t, a < b) (h : s.Nonempty ↔ t.Nonempty) :
    Nonempty (s ≃o t) := by
  have := hs'
  have := ht'
  rcases s.eq_empty_or_nonempty with rfl | hne
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 (h.not.1 Set.not_nonempty_empty)
    exact ⟨OrderIso.ofIsEmpty _ _⟩
  · have := hne.to_subtype
    have := (h.1 hne).to_subtype
    have : NoMinOrder s := ⟨fun x => let ⟨b, hb, hbx⟩ := (hs x x.property).1; ⟨⟨b, hb⟩, hbx⟩⟩
    have : NoMaxOrder s := ⟨fun x => let ⟨b, hb, hxb⟩ := (hs x x.property).2; ⟨⟨b, hb⟩, hxb⟩⟩
    have : NoMinOrder t := ⟨fun x => let ⟨b, hb, hbx⟩ := (ht x x.property).1; ⟨⟨b, hb⟩, hbx⟩⟩
    have : NoMaxOrder t := ⟨fun x => let ⟨b, hb, hxb⟩ := (ht x x.property).2; ⟨⟨b, hb⟩, hxb⟩⟩
    exact Order.iso_of_countable_dense _ _

namespace Order

/-! ### Countable dense orders with an increasing sequence

The pieces of the order, the fibres of `seqPos c`, are computed for strictly increasing `c`. -/

section Sequence

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {c : ℕ → α}

open Classical in
/-- The piece of the order cut out by the sequence `c` in which `a` lies, for strictly increasing
`c`. The first component is `2 * n` on the open interval below `c n` and above the earlier terms,
`2 * n + 1` at `c n` itself, and `⊤` on the upper bounds of the sequence; the second component
singles out the upper bounds lying above another upper bound. -/
private noncomputable def seqPos (c : ℕ → α) (a : α) : ℕ∞ × Bool :=
  (if h : ∃ n, a ≤ c n then ((2 * Nat.find h + if a = c (Nat.find h) then 1 else 0 : ℕ) : ℕ∞)
    else ⊤, decide (∃ b ∈ upperBounds (Set.range c), b < a))

private theorem monotone_seqPos : Monotone (seqPos c) := by
  refine Monotone.prodMk (fun a a' h => ?_) fun a a' h => ?_
  · by_cases ha' : ∃ n, a' ≤ c n
    · have ha : ∃ n, a ≤ c n := ha'.imp fun _ hn => h.trans hn
      have hle : Nat.find ha ≤ Nat.find ha' := Nat.find_min' ha (h.trans (Nat.find_spec ha'))
      rw [dite_eq_left ha, dite_eq_left ha', ENat.natCast_le_natCast]
      rcases hle.lt_or_eq with hlt | heq
      · split_ifs <;> omega
      · split_ifs with h₁ h₂ <;> try omega
        -- `a = c n` and `a ≤ a' ≤ c n` force `a' = c n`.
        exact absurd (le_antisymm (Nat.find_spec ha') (heq ▸ h₁ ▸ h)) h₂
    · rw [dite_eq_right ha']
      exact le_top
  · simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun ⟨b, hb, hba⟩ => ⟨b, hb, hba.trans_le h⟩

open Classical in
/-- For strictly increasing `c`, every point is an upper bound of the sequence or lies at or below
some term, the first one at index `n`; `seqPos` records which. -/
private theorem seqPos_cases (hc : StrictMono c) (a : α) :
    (a ∈ upperBounds (Set.range c) ∧
      seqPos c a = (⊤, decide (∃ b ∈ upperBounds (Set.range c), b < a))) ∨
    ∃ n, a ≤ c n ∧ (∀ m < n, c m < a) ∧
      seqPos c a = (((2 * n + if a = c n then 1 else 0 : ℕ) : ℕ∞), false) := by
  by_cases ha : ∃ n, a ≤ c n
  · refine .inr ⟨Nat.find ha, Nat.find_spec ha, fun m hm => not_le.1 (Nat.find_min ha hm), ?_⟩
    simp only [seqPos, dite_eq_left ha, Prod.mk.injEq, decide_eq_false_iff_not, true_and]
    exact fun ⟨b, hb, hba⟩ => (hba.trans_le (Nat.find_spec ha)).not_ge (hb ⟨_, rfl⟩)
  · refine .inl ⟨hc.forall_lt_iff_mem_upperBounds_range.1 fun n => not_le.1 fun h => ha ⟨n, h⟩, ?_⟩
    simp only [seqPos, dite_eq_right ha]

/-- An upper bound of a strictly increasing sequence lies strictly above every term. -/
private theorem not_le_of_mem_upperBounds (hc : StrictMono c) {a : α}
    (ha : a ∈ upperBounds (Set.range c)) (n : ℕ) : ¬a ≤ c n :=
  not_le.2 (hc.forall_lt_iff_mem_upperBounds_range.2 ha n)

/-- The fibre of `seqPos c` at `2 * n + 1` is the term `c n`. -/
private theorem preimage_seqPos_odd (hc : StrictMono c) (n : ℕ) :
    seqPos c ⁻¹' {(((2 * n + 1 : ℕ) : ℕ∞), false)} = {c n} := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rcases seqPos_cases hc a with ⟨ha, h⟩ | ⟨m, h₁, h₂, h⟩ <;> rw [h]
  · simp only [Prod.mk.injEq, ENat.top_ne_natCast, false_and, false_iff]
    exact fun h' => not_le_of_mem_upperBounds hc ha n h'.le
  · simp only [Prod.mk.injEq, ENat.natCast_inj, and_true]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · split_ifs at h' with hm
      · obtain rfl : m = n := by omega
        exact hm
      · omega
    · subst h'
      -- The first term above `c n` is `c n` itself.
      obtain rfl : m = n := le_antisymm (not_lt.1 fun hnm => (h₂ n hnm).false)
        (hc.le_iff_le.1 h₁)
      simp

/-- The fibre of `seqPos c` at `2 * n` is the open interval below `c n` and above the earlier
terms. -/
private theorem preimage_seqPos_even (hc : StrictMono c) (n : ℕ) :
    seqPos c ⁻¹' {(((2 * n : ℕ) : ℕ∞), false)} = {a | a < c n ∧ ∀ m < n, c m < a} := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rcases seqPos_cases hc a with ⟨ha, h⟩ | ⟨m, h₁, h₂, h⟩ <;> rw [h]
  · simp only [Prod.mk.injEq, ENat.top_ne_natCast, false_and, false_iff]
    exact fun h' => not_le_of_mem_upperBounds hc ha n h'.1.le
  · simp only [Prod.mk.injEq, ENat.natCast_inj, and_true]
    refine ⟨fun h' => ?_, fun ⟨h₃, h₄⟩ => ?_⟩
    · split_ifs at h' with hm
      · omega
      · obtain rfl : m = n := by omega
        exact ⟨lt_of_le_of_ne h₁ hm, h₂⟩
    · -- The first term above `a` is `c n`, and `a` differs from it.
      obtain rfl : m = n := le_antisymm (not_lt.1 fun hnm => (h₂ n hnm).not_gt h₃)
        (not_lt.1 fun hnm => (h₄ m hnm).not_ge h₁)
      simp [h₃.ne]

/-- The fibre of `seqPos c` at `(⊤, false)` is the set of least upper bounds of the sequence. -/
private theorem preimage_seqPos_top_false (hc : StrictMono c) :
    seqPos c ⁻¹' {(⊤, false)} = {a | IsLUB (Set.range c) a} := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rcases seqPos_cases hc a with ⟨ha, h⟩ | ⟨m, h₁, -, h⟩ <;> rw [h]
  · simp only [Prod.mk.injEq, true_and, decide_eq_false_iff_not, not_exists, not_and, not_lt]
    exact ⟨fun h' => ⟨ha, fun b hb => h' b hb⟩, fun h' b hb => h'.2 hb⟩
  · simp only [Prod.mk.injEq, ENat.natCast_ne_top, false_and, false_iff]
    exact fun h' => not_le_of_mem_upperBounds hc h'.1 m h₁

/-- The fibre of `seqPos c` at `(⊤, true)` is the set of upper bounds of the sequence lying above
another upper bound. -/
private theorem preimage_seqPos_top_true (hc : StrictMono c) :
    seqPos c ⁻¹' {(⊤, true)} =
      {a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a} := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rcases seqPos_cases hc a with ⟨ha, h⟩ | ⟨m, h₁, -, h⟩ <;> rw [h]
  · simp [ha]
  · simp only [Prod.mk.injEq, ENat.natCast_ne_top, false_and, false_iff]
    exact fun h' => not_le_of_mem_upperBounds hc h'.1 m h₁

/-- The fibres of `seqPos c` at `(m, true)` are empty. -/
private theorem preimage_seqPos_coe_true (hc : StrictMono c) (m : ℕ) :
    seqPos c ⁻¹' {((m : ℕ∞), true)} = ∅ := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rcases seqPos_cases hc a with ⟨-, h⟩ | ⟨_, -, -, h⟩ <;> simp [h]

/-- The interval below `c n` and above the earlier terms is convex. -/
private theorem ordConnected_even (n : ℕ) :
    Set.OrdConnected {a | a < c n ∧ ∀ m < n, c m < a} :=
  ⟨fun _ hx _ hy _ hz => ⟨hz.2.trans_lt hy.1, fun m hm => (hx.2 m hm).trans_le hz.1⟩⟩

/-- In a dense order without least element, for strictly increasing `c`: above the terms before
`c n` and below a point `a` above them, there is another such point. -/
private theorem exists_lt_forall_lt [DenselyOrdered α] [NoMinOrder α] (hc : StrictMono c)
    {n : ℕ} {a : α} (ha : ∀ m < n, c m < a) : ∃ b < a, ∀ m < n, c m < b := by
  rcases n with _ | n
  · obtain ⟨b, hb⟩ := exists_lt a
    exact ⟨b, hb, fun m hm => absurd hm m.not_lt_zero⟩
  · obtain ⟨b, h₁, h₂⟩ := exists_between (ha n n.lt_succ_self)
    exact ⟨b, h₂, fun m hm => (hc.monotone (Nat.lt_succ_iff.1 hm)).trans_lt h₁⟩

/-- In a dense order without least element, for strictly increasing `c`, the interval below `c n`
and above the earlier terms has no least and no greatest element and is nonempty. -/
private theorem even_noEndpoints [DenselyOrdered α] [NoMinOrder α] (hc : StrictMono c)
    (n : ℕ) : (∀ a ∈ {a | a < c n ∧ ∀ m < n, c m < a},
      (∃ b ∈ {a | a < c n ∧ ∀ m < n, c m < a}, b < a) ∧
        ∃ b ∈ {a | a < c n ∧ ∀ m < n, c m < a}, a < b) ∧
      {a | a < c n ∧ ∀ m < n, c m < a}.Nonempty := by
  refine ⟨fun a ⟨h₁, h₂⟩ => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨b, hba, hb⟩ := exists_lt_forall_lt hc h₂
    exact ⟨b, ⟨hba.trans h₁, hb⟩, hba⟩
  · obtain ⟨b, hab, hb⟩ := exists_between h₁
    exact ⟨b, ⟨hb, fun m hm => (h₂ m hm).trans hab⟩, hab⟩
  · obtain ⟨b, hb, hbn⟩ := exists_lt_forall_lt hc (a := c n) fun m hm => hc hm
    exact ⟨b, hb, hbn⟩

/-- The upper bounds of the sequence lying above another upper bound form a convex set. -/
private theorem ordConnected_top_true :
    Set.OrdConnected
      {a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a} :=
  ⟨fun _ hx _ _ _ hz => ⟨fun _ hd => (hx.1 hd).trans hz.1,
    let ⟨b, hb, hbx⟩ := hx.2; ⟨b, hb, hbx.trans_le hz.1⟩⟩⟩

/-- In a dense order without greatest element, the upper bounds of the sequence lying above another
upper bound have no least and no greatest element, and exist exactly when the sequence is bounded
above. -/
private theorem top_true_noEndpoints [DenselyOrdered α] [NoMaxOrder α] :
    (∀ a ∈ {a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a},
      (∃ b ∈ {a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a},
        b < a) ∧
      ∃ b ∈ {a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a},
        a < b) ∧
    ({a | a ∈ upperBounds (Set.range c) ∧ ∃ b ∈ upperBounds (Set.range c), b < a}.Nonempty ↔
      BddAbove (Set.range c)) := by
  refine ⟨fun a ⟨ha, b, hb, hba⟩ => ⟨?_, ?_⟩, ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨b, hb⟩ => ?_⟩⟩
  · obtain ⟨x, hbx, hxa⟩ := exists_between hba
    exact ⟨x, ⟨fun _ hd => (hb hd).trans hbx.le, b, hb, hbx⟩, hxa⟩
  · obtain ⟨x, hax⟩ := exists_gt a
    exact ⟨x, ⟨fun _ hd => (ha hd).trans hax.le, b, hb, hba.trans hax⟩, hax⟩
  · obtain ⟨x, hbx⟩ := exists_gt b
    exact ⟨x, fun _ hd => (hb hd).trans hbx.le, b, hb, hbx⟩

/-- For strictly increasing sequences `c` and `d` in countable dense linear orders without
endpoints, the fibres of `seqPos c` and `seqPos d` are isomorphic when the two sequences are both
bounded above or both unbounded, and both have a supremum or both do not. -/
private theorem nonempty_orderIso_preimage_seqPos [Countable α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {d : ℕ → β} (hc : StrictMono c) (hd : StrictMono d)
    (hbdd : BddAbove (Set.range c) ↔ BddAbove (Set.range d))
    (hlub : (∃ a, IsLUB (Set.range c) a) ↔ ∃ b, IsLUB (Set.range d) b) (i : ℕ∞ × Bool) :
    Nonempty (seqPos c ⁻¹' {i} ≃o seqPos d ⁻¹' {i}) := by
  rcases i with ⟨k, _ | _⟩
  · induction k using ENat.recTopCoe with
    | top =>
      -- The least upper bounds: at most one, and one exactly when the sequence has a supremum.
      rw [preimage_seqPos_top_false hc, preimage_seqPos_top_false hd]
      exact Set.Subsingleton.nonempty_orderIso (fun _ hx _ hy => hx.unique hy)
        (fun _ hx _ hy => hx.unique hy) hlub
    | coe m =>
      -- The open intervals between consecutive terms, and the terms themselves.
      obtain ⟨n, rfl | rfl⟩ : ∃ n, m = 2 * n ∨ m = 2 * n + 1 := ⟨m / 2, by omega⟩
      · rw [preimage_seqPos_even hc, preimage_seqPos_even hd]
        exact (ordConnected_even n).nonempty_orderIso (ordConnected_even n)
          (even_noEndpoints hc n).1 (even_noEndpoints hd n).1
          (iff_of_true (even_noEndpoints hc n).2 (even_noEndpoints hd n).2)
      · rw [preimage_seqPos_odd hc, preimage_seqPos_odd hd]
        exact Set.Subsingleton.nonempty_orderIso Set.subsingleton_singleton
          Set.subsingleton_singleton (iff_of_true (Set.singleton_nonempty _)
            (Set.singleton_nonempty _))
  · induction k using ENat.recTopCoe with
    | top =>
      -- The upper bounds above another upper bound: nonempty exactly when the sequence is bounded.
      rw [preimage_seqPos_top_true hc, preimage_seqPos_top_true hd]
      exact ordConnected_top_true.nonempty_orderIso ordConnected_top_true
        top_true_noEndpoints.1 top_true_noEndpoints.1
        (top_true_noEndpoints.2.trans (hbdd.trans top_true_noEndpoints.2.symm))
    | coe m =>
      -- No point below an upper bound lies above an upper bound.
      rw [preimage_seqPos_coe_true hc, preimage_seqPos_coe_true hd]
      exact ⟨OrderIso.ofIsEmpty _ _⟩

/-- **Countable dense orders with an increasing sequence.** Let `α` and `β` be countable dense
linear orders without endpoints, and `c : ℕ → α`, `d : ℕ → β` strictly increasing. If `c` and `d`
are both bounded above or both unbounded, and both have a least upper bound or both do not, then
some order isomorphism `α ≃o β` carries `c` to `d`. -/
theorem exists_orderIso_comp_eq_of_strictMono [Countable α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] {d : ℕ → β}
    (hc : StrictMono c) (hd : StrictMono d)
    (hbdd : BddAbove (Set.range c) ↔ BddAbove (Set.range d))
    (hlub : (∃ a, IsLUB (Set.range c) a) ↔ ∃ b, IsLUB (Set.range d) b) :
    ∃ f : α ≃o β, f ∘ c = d := by
  -- Glue isomorphisms between corresponding pieces; the piece of `c n` is `{c n}`.
  let e i := (nonempty_orderIso_preimage_seqPos hc hd hbdd hlub i).some
  refine ⟨OrderIso.ofPreimageEquiv monotone_seqPos monotone_seqPos e, funext fun n => ?_⟩
  have hcn : c n ∈ seqPos c ⁻¹' {(((2 * n + 1 : ℕ) : ℕ∞), false)} := by
    rw [preimage_seqPos_odd hc]
    exact Set.mem_singleton _
  have hfn : OrderIso.ofPreimageEquiv monotone_seqPos monotone_seqPos e (c n) ∈
      seqPos d ⁻¹' {(((2 * n + 1 : ℕ) : ℕ∞), false)} :=
    (OrderIso.ofPreimageEquiv_map monotone_seqPos monotone_seqPos e (c n)).trans hcn
  rwa [preimage_seqPos_odd hd] at hfn

/-- **Classification of countable dense orders with an increasing sequence.** Countable dense
linear orders without endpoints, with strictly increasing sequences `c` and `d`, are isomorphic
by an order isomorphism carrying `c` to `d` if and only if `c` and `d` are both bounded above or
both unbounded, and both have a least upper bound or both do not. -/
theorem exists_orderIso_comp_eq_iff_of_strictMono [Countable α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {d : ℕ → β} (hc : StrictMono c) (hd : StrictMono d) :
    (∃ f : α ≃o β, f ∘ c = d) ↔ (BddAbove (Set.range c) ↔ BddAbove (Set.range d)) ∧
      ((∃ a, IsLUB (Set.range c) a) ↔ ∃ b, IsLUB (Set.range d) b) := by
  refine ⟨?_, fun h => exists_orderIso_comp_eq_of_strictMono hc hd h.1 h.2⟩
  rintro ⟨f, rfl⟩
  rw [Set.range_comp]
  exact ⟨f.bddAbove_image.symm, ⟨fun ⟨a, ha⟩ => ⟨f a, f.isLUB_image'.2 ha⟩,
    fun ⟨b, hb⟩ => ⟨f.symm b, f.isLUB_image.1 hb⟩⟩⟩

end Sequence

end Order
