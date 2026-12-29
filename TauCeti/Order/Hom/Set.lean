/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Hom.Set
import Mathlib.Data.Set.Monotone
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Monotone.Union
import TauCeti.Data.Set.Function
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Order isomorphisms and sets: evaluation, subsingleton sets, fixed points and gluing

`OrderIso.Iic` restricts an order isomorphism `e : α ≃o β` to the interval below a point,
`Set.Iic x ≃o Set.Iic (e x)`. It is built as a structure instance, so an application of it does
not rewrite on its own: a consumer that meets `(e.Iic x) y` in a goal has to unfold the
construction to get anywhere.

The first two lemmas here supply the missing evaluation rules for `OrderIso.Iic`, in both
directions. All the evaluation lemmas of this file hold by `rfl`, and stating them beside the
construction rather than at any use site means no consumer needs the body of a composite order
isomorphism exposed in order to compute with it.

The same holds for `OrderIso.Set.univ : univ ≃o α`, evaluated by `OrderIso.Set.univ_apply`, and for
`StrictMonoOn.orderIso`, the order isomorphism `s ≃o f '' s` induced by a map `f` strictly
monotone on `s`: `StrictMonoOn.orderIso_apply_coe` evaluates it to `f`. These two lemmas evaluate
the forward direction only.

`OrderIso.subtypeEquiv` restricts an order isomorphism to subtypes with corresponding predicates. It
applies to the intervals of partial orders, where `OrderIso.Iic` and its companions need lattices.

For a predicate `p` that holds above an element `x` of `Subtype p`, the elements of `Subtype p`
above `x` are all the elements above `x` in the ambient order (`OrderIso.iciSubtype`). If `p` holds
between two elements `x` and `y` of `Subtype p`, then the interval `[x, y]` of `Subtype p` is the
interval `[x, y]` of the ambient order (`OrderIso.iccSubtype`). An interval `[x, y]` is the set of
elements below `y` in `Set.Ici x` (`OrderIso.iicSubtypeIci`) and the set of elements above `x` in
`Set.Iic y` (`OrderIso.iciSubtypeIic`).

Two subsingleton sets, both empty or both nonempty, are order isomorphic
(`Set.Subsingleton.nonempty_orderIso`).

An order isomorphism from an interval `[a, b]` onto a bounded partial order `Q` is inverted by an
order embedding of `Q` with range `[a, b]`, sending `⊥` to `a` and `⊤` to `b`
(`OrderIso.exists_orderEmbedding_range_eq_Icc`).

An order automorphism fixing every point outside a set `s` fixes the least and the greatest
element of `s` (`OrderIso.apply_eq_self_of_isLeast`, `OrderIso.apply_eq_self_of_isGreatest`);
for instance, an order automorphism that is the identity outside `[a, b]` fixes `a` and `b`, so
it is the identity outside `(a, b)` (`OrderIso.apply_eq_self_of_notMem_Ioo`).

Two order isomorphisms `f` and `g` out of a linear order that agree at a point `a` glue to an order
isomorphism that agrees with `f` below `a` and with `g` above `a`
(`OrderIso.exists_eqOn_Iic_eqOn_Ici`).
-/

public section

namespace OrderIso

variable {α β : Type*} [Lattice α] [Lattice β]

/-- **Applying a restricted order isomorphism is applying the original.** -/
@[simp]
theorem Iic_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic x) : ((e.Iic x) y : β) = e y :=
  rfl

/-- **Applying the inverse of a restricted order isomorphism is applying the original
inverse.** -/
@[simp]
theorem Iic_symm_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic (e x)) :
    ((e.Iic x).symm y : α) = e.symm y :=
  rfl

/-- **Applying the order isomorphism `univ ≃o α` is taking the underlying element.** -/
@[simp]
theorem Set.univ_apply {α : Type*} [Preorder α] (x : (_root_.Set.univ : _root_.Set α)) :
    OrderIso.Set.univ x = x :=
  rfl

section Subtype

variable {α β : Type*} [LE α] [LE β] {p : α → Prop} {q : β → Prop}

/-- An order isomorphism `e : α ≃o β` restricts to an order isomorphism of subtypes when their
predicates correspond under `e`. This is `Equiv.subtypeEquiv` for order isomorphisms. -/
def subtypeEquiv (e : α ≃o β) (h : ∀ a, p a ↔ q (e a)) : {a // p a} ≃o {b // q b} where
  toEquiv := e.toEquiv.subtypeEquiv h
  map_rel_iff' := e.map_rel_iff

/-- The order isomorphism of subtypes induced by `e` applies `e` to the underlying element. -/
@[simp]
theorem subtypeEquiv_apply_coe (e : α ≃o β) (h : ∀ a, p a ↔ q (e a)) (a : {a // p a}) :
    (e.subtypeEquiv h a : β) = e a :=
  (rfl)

/-- The inverse of the order isomorphism of subtypes induced by `e` applies `e.symm` to the
underlying element. -/
@[simp]
theorem subtypeEquiv_symm_apply_coe (e : α ≃o β) (h : ∀ a, p a ↔ q (e a)) (b : {b // q b}) :
    ((e.subtypeEquiv h).symm b : α) = e.symm b :=
  (rfl)

variable {γ : Type*} [Preorder γ] {p : γ → Prop}

/-- If `p` holds for every element above an element `x` of `Subtype p`, then the elements of
`Subtype p` above `x` are all the elements above `x` in the ambient order. -/
def iciSubtype (x : Subtype p) (h : ∀ y, x.val ≤ y → p y) : Set.Ici x ≃o Set.Ici x.val where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, h y.val y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem iciSubtype_apply_coe (x : Subtype p) (h : ∀ y, x.val ≤ y → p y) (y : Set.Ici x) :
    (iciSubtype x h y : γ) = y.val.val :=
  (rfl)

@[simp]
theorem iciSubtype_symm_apply_coe (x : Subtype p) (h : ∀ y, x.val ≤ y → p y)
    (y : Set.Ici x.val) : (((iciSubtype x h).symm y : Subtype p) : γ) = y :=
  (rfl)

/-- If `p` holds for every element between two elements `x` and `y` of `Subtype p`, then the
interval `[x, y]` of `Subtype p` is the interval `[x, y]` of the ambient order. -/
def iccSubtype (x y : Subtype p) (h : ∀ z, x.val ≤ z → z ≤ y.val → p z) :
    Set.Icc x y ≃o Set.Icc x.val y.val where
  toEquiv := Equiv.subtypeSubtypeEquivSubtype (p := p) (q := fun z ↦ x.val ≤ z ∧ z ≤ y.val)
    fun hz ↦ h _ hz.1 hz.2
  map_rel_iff' := Iff.rfl

@[simp]
theorem iccSubtype_apply_coe (x y : Subtype p) (h : ∀ z, x.val ≤ z → z ≤ y.val → p z)
    (z : Set.Icc x y) : (iccSubtype x y h z : γ) = z.val.val :=
  (rfl)

@[simp]
theorem iccSubtype_symm_apply_coe (x y : Subtype p) (h : ∀ z, x.val ≤ z → z ≤ y.val → p z)
    (z : Set.Icc x.val y.val) : (((iccSubtype x y h).symm z : Subtype p) : γ) = z :=
  (rfl)

/-- The elements below `y` in the upper set `Set.Ici x` form the interval `[x, y]` of the ambient
order. -/
def iicSubtypeIci {x : γ} (y : Set.Ici x) : Set.Iic y ≃o Set.Icc x y.val where
  toEquiv := Equiv.subtypeSubtypeEquivSubtypeInter (x ≤ ·) (· ≤ y.val)
  map_rel_iff' := Iff.rfl

@[simp]
theorem iicSubtypeIci_apply_coe {x : γ} (y : Set.Ici x) (z : Set.Iic y) :
    (iicSubtypeIci y z : γ) = z.val.val :=
  (rfl)

@[simp]
theorem iicSubtypeIci_symm_apply_coe {x : γ} (y : Set.Ici x) (z : Set.Icc x y.val) :
    (((iicSubtypeIci y).symm z : Set.Ici x) : γ) = z :=
  (rfl)

/-- The elements above `x` in the lower set `Set.Iic y` form the interval `[x, y]` of the ambient
order. -/
def iciSubtypeIic {y : γ} (x : Set.Iic y) : Set.Ici x ≃o Set.Icc x.val y where
  toEquiv := (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ y) (x.val ≤ ·)).trans
    (Equiv.subtypeEquivRight fun _ => and_comm)
  map_rel_iff' := Iff.rfl

@[simp]
theorem iciSubtypeIic_apply_coe {y : γ} (x : Set.Iic y) (z : Set.Ici x) :
    (iciSubtypeIic x z : γ) = z.val.val :=
  (rfl)

@[simp]
theorem iciSubtypeIic_symm_apply_coe {y : γ} (x : Set.Iic y) (z : Set.Icc x.val y) :
    (((iciSubtypeIic x).symm z : Set.Iic y) : γ) = z :=
  (rfl)

end Subtype

end OrderIso

/-- **Applying the order isomorphism induced by a strictly monotone map is applying the map.** -/
@[simp]
theorem StrictMonoOn.orderIso_apply_coe {α β : Type*} [LinearOrder α] [Preorder β] (f : α → β)
    (s : Set α) (hf : StrictMonoOn f s) (x : s) : (hf.orderIso f s x : β) = f x :=
  rfl

/-- If the interval `[a, b]` of a preorder `P` is isomorphic to a partial order `Q` with a least
element `⊥` and a greatest element `⊤`, then `Q` embeds in `P` with range `[a, b]`, sending `⊥` to
`a` and `⊤` to `b`. -/
theorem OrderIso.exists_orderEmbedding_range_eq_Icc {P Q : Type*} [Preorder P]
    [PartialOrder Q] [BoundedOrder Q] {a b : P} (e : Set.Icc a b ≃o Q) :
    ∃ f : Q ↪o P, Set.range f = Set.Icc a b ∧ f ⊥ = a ∧ f ⊤ = b := by
  have hab : a ≤ b := (e.symm ⊥).property.1.trans (e.symm ⊥).property.2
  refine ⟨e.symm.toOrderEmbedding.trans (OrderEmbedding.subtype _),
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe, ?_, ?_⟩
  · exact congrArg Subtype.val <| e.symm_apply_eq.2
      (e.map_bot' (x := ⟨a, le_rfl, hab⟩) (fun x => x.property.1) fun _ => bot_le).symm
  · exact congrArg Subtype.val <| e.symm_apply_eq.2
      (e.map_top' (x := ⟨b, hab, le_rfl⟩) (fun x => x.property.2) fun _ => le_top).symm

/-- Two subsingleton sets, both empty or both nonempty, are order isomorphic. -/
theorem Set.Subsingleton.nonempty_orderIso {α β : Type*} [Preorder α] [Preorder β] {s : Set α}
    {t : Set β} (hs : s.Subsingleton) (ht : t.Subsingleton) (h : s.Nonempty ↔ t.Nonempty) :
    Nonempty (s ≃o t) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 (h.not.1 Set.not_nonempty_empty)
    exact ⟨OrderIso.ofIsEmpty _ _⟩
  · obtain ⟨b, hb⟩ := h.1 ⟨a, ha⟩
    have : Unique s := ⟨⟨⟨a, ha⟩⟩, fun x => Subtype.ext (hs x.property ha)⟩
    have : Unique t := ⟨⟨⟨b, hb⟩⟩, fun x => Subtype.ext (ht x.property hb)⟩
    exact ⟨OrderIso.ofUnique _ _⟩

namespace OrderIso

variable {α : Type*} [PartialOrder α] {f : α ≃o α} {s : Set α} {a : α}

/-- An order automorphism fixing every point outside `s` fixes the least element of `s`. -/
theorem apply_eq_self_of_isLeast (h : ∀ x ∉ s, f x = x) (ha : IsLeast s a) : f a = a := by
  have h' : ∀ x ∉ s, f.symm x = x := fun x hx ↦ f.symm_apply_eq.2 (h x hx).symm
  refine le_antisymm ?_ (ha.2 (f.injective.mapsTo_of_eq_self h ha.1))
  simpa using f.monotone (ha.2 (f.symm.injective.mapsTo_of_eq_self h' ha.1))

/-- An order automorphism fixing every point outside `s` fixes the greatest element of `s`. -/
theorem apply_eq_self_of_isGreatest (h : ∀ x ∉ s, f x = x) (ha : IsGreatest s a) : f a = a := by
  have h' : ∀ x ∉ s, f.symm x = x := fun x hx ↦ f.symm_apply_eq.2 (h x hx).symm
  refine le_antisymm (ha.2 (f.injective.mapsTo_of_eq_self h ha.1)) ?_
  simpa using f.monotone (ha.2 (f.symm.injective.mapsTo_of_eq_self h' ha.1))

/-- An order automorphism that is the identity outside `[a, b]` is the identity outside
`(a, b)`. -/
theorem apply_eq_self_of_notMem_Ioo {b x : α} (h : ∀ x ∉ Set.Icc a b, f x = x)
    (hx : x ∉ Set.Ioo a b) : f x = x := by
  by_cases hxs : x ∈ Set.Icc a b
  · have hab : a ≤ b := hxs.1.trans hxs.2
    rcases eq_or_ne x a with rfl | hxa
    · exact apply_eq_self_of_isLeast h (isLeast_Icc hab)
    rcases eq_or_ne x b with rfl | hxb
    · exact apply_eq_self_of_isGreatest h (isGreatest_Icc hab)
    exact absurd ⟨hxs.1.lt_of_ne hxa.symm, hxs.2.lt_of_ne hxb⟩ hx
  · exact h x hxs

/-- **Gluing order isomorphisms at a point.** If two order isomorphisms `f` and `g` out of a linear
order agree at `a`, then some order isomorphism agrees with `f` on `(-∞, a]` and with `g` on
`[a, ∞)`. -/
theorem exists_eqOn_Iic_eqOn_Ici {α β : Type*} [LinearOrder α] [Preorder β] (f g : α ≃o β)
    {a : α} (h : f a = g a) :
    ∃ e : α ≃o β, Set.EqOn e f (Set.Iic a) ∧ Set.EqOn e g (Set.Ici a) := by
  let k : α → β := fun x ↦ if x ≤ a then f x else g x
  have hf : Set.EqOn k f (Set.Iic a) := fun _ hx ↦ ite_eq_left hx
  have hg : Set.EqOn k g (Set.Ici a) := Set.eqOn_ite_le_Ici h
  have hk : StrictMono k := ((f.strictMono.strictMonoOn _).congr hf.symm).Iic_union_Ici
    ((g.strictMono.strictMonoOn _).congr hg.symm)
  have hsurj : Function.Surjective k := fun b ↦ by
    rcases le_total (f.symm b) a with hb | hb
    · exact ⟨f.symm b, (hf (Set.mem_Iic.2 hb)).trans (f.apply_symm_apply b)⟩
    · refine ⟨g.symm b, (hg ?_).trans (g.apply_symm_apply b)⟩
      rw [Set.mem_Ici, g.le_symm_apply, ← h]
      exact f.le_symm_apply.1 hb
  exact ⟨hk.orderIsoOfSurjective k hsurj, by rwa [hk.coe_orderIsoOfSurjective],
    by rwa [hk.coe_orderIsoOfSurjective]⟩

end OrderIso

end
