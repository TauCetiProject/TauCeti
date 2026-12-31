/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Logic.Equiv.Set

/-!
# Order embeddings and order isomorphisms

For any `[LE α]`, an order embedding `f : α ↪o β` carries the pointwise preorder and partial order
lifted from `α → β` (`f ≤ g ↔ ∀ x, f x ≤ g x`), matching the Mathlib instances on `α →o β`.

When `α` is a linear order, a strictly monotone map out of `α` is an order embedding
(`OrderEmbedding.ofStrictMono`), and every order embedding is strictly monotone. Together these
identify `α ↪o β` with the subtype of strictly monotone maps `α → β`
(`OrderEmbedding.equivSubtypeStrictMono`). An order embedding `s : α ↪o γ` whose values lie in
the image `e '' H` of an order embedding `e : β ↪o γ` factors through `e` by an order embedding
with values in `H` (`OrderEmbedding.exists_trans_eq_of_forall_mem_image`). A map out of a linear
order is injective as soon as it separates the two points of every increasing pair `Fin 2 ↪o α`
(`Function.Injective.of_orderEmbedding_fin_two_ne`).

`OrderIso.toOrderEmbedding_toEmbedding` records that viewing an order isomorphism `e : α ≃o β`
as an order embedding preserves its underlying `Function.Embedding`, and
`OrderIso.forall_inf_eq_bot_iff` transports bounded infimum-triviality conditions across an order
isomorphism of semilattices with bottom.

`OrderIso.ofAntitoneInvolutive` turns an antitone involution on a preorder into an order
isomorphism with its order dual, with evaluation lemmas `OrderIso.ofAntitoneInvolutive_apply` and
`OrderIso.ofAntitoneInvolutive_symm_apply`, accompanied by `Antitone.le_apply_iff_of_involutive`
and `Antitone.map_bot_of_involutive`.

Order isomorphisms can be assembled piece by piece. If `p : α → ι` and `q : β → ι` are monotone
maps from linear orders to a common partial order, their fibres are convex pieces laid out in the
order of `ι`, so order isomorphisms between the fibres `p ⁻¹' {i}` and `q ⁻¹' {i}` glue to an order
isomorphism `OrderIso.ofPreimageEquiv : α ≃o β` carrying each fibre onto the corresponding one.
This is the order-isomorphism form of `Equiv.ofPreimageEquiv`.
-/

public section

namespace OrderEmbedding

section Preorder

variable {α β : Type*} [LE α]

/-- The preorder structure on `α ↪o β` is pointwise inequality: `f ≤ g ↔ ∀ x, f x ≤ g x`. -/
instance instPreorder [Preorder β] : Preorder (α ↪o β) :=
  Preorder.lift DFunLike.coe

/-- The partial order structure on `α ↪o β` is pointwise inequality. -/
instance instPartialOrder [PartialOrder β] : PartialOrder (α ↪o β) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

theorem le_def [Preorder β] {f g : α ↪o β} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_le_coe [Preorder β] {f g : α ↪o β} : (f : α → β) ≤ g ↔ f ≤ g :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_lt_coe [Preorder β] {f g : α ↪o β} : (f : α → β) < g ↔ f < g :=
  Iff.rfl

end Preorder

section StrictMono

variable {α β : Type*} [LinearOrder α] [Preorder β]

/-- For a linear order `α`, an order embedding `α ↪o β` is the same as a strictly monotone map
`α → β`. -/
@[expose, simps]
def equivSubtypeStrictMono : (α ↪o β) ≃ {f : α → β // StrictMono f} where
  toFun f := ⟨f, f.strictMono⟩
  invFun f := ofStrictMono f.val f.property
  left_inv _ := DFunLike.coe_injective (coe_ofStrictMono _)
  right_inv _ := Subtype.ext (coe_ofStrictMono _)

/-- **Lifting through an order embedding.** For a linear order `α`, an order embedding
`s : α ↪o γ` with values in the image `e '' H` of an order embedding `e : β ↪o γ` is `s'.trans e`
for an order embedding `s' : α ↪o β` with values in `H`. -/
theorem exists_trans_eq_of_forall_mem_image {γ : Type*} [Preorder γ] (e : β ↪o γ)
    {H : Set β} (s : α ↪o γ) (hs : ∀ k, s k ∈ e '' H) :
    ∃ s' : α ↪o β, (∀ k, s' k ∈ H) ∧ s'.trans e = s := by
  choose f hfH hf using hs
  refine ⟨.ofStrictMono f fun a b hab ↦ ?_, hfH, RelEmbedding.ext hf⟩
  rw [← e.lt_iff_lt, hf, hf]
  exact s.strictMono hab

end StrictMono

end OrderEmbedding

/-- A map out of a linear order is injective if it takes different values at the two points of
every increasing pair. -/
theorem Function.Injective.of_orderEmbedding_fin_two_ne {α β : Type*} [LinearOrder α]
    {f : α → β} (h : ∀ t : Fin 2 ↪o α, f (t 0) ≠ f (t 1)) : Function.Injective f :=
  .of_lt_imp_ne fun x y hxy ↦ h (.ofStrictMono ![x, y] (by simpa using hxy))

namespace OrderIso

/-- Viewing an order isomorphism as an order embedding preserves the underlying
`Function.Embedding`. -/
@[simp]
theorem toOrderEmbedding_toEmbedding {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    e.toOrderEmbedding.toEmbedding = e.toEmbedding := by
  ext x
  rw [RelEmbedding.coe_toEmbedding, coe_toOrderEmbedding, ← RelIso.coe_toEmbedding]

/-- An order isomorphism of semilattices with bottom transports bounded infimum-triviality
conditions between predicates `P` and `Q` preserved by `e` and `e.symm`. -/
theorem forall_inf_eq_bot_iff {α β : Type*} [SemilatticeInf α] [OrderBot α]
    [SemilatticeInf β] [OrderBot β] (e : α ≃o β) {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, P a → Q (e a)) (hQP : ∀ b, Q b → P (e.symm b)) {x : α} :
    (∀ b, Q b → e x ⊓ b = ⊥ → b = ⊥) ↔ (∀ a, P a → x ⊓ a = ⊥ → a = ⊥) := by
  refine ⟨fun h a ha hxa => e.injective ?_, fun h b hb hxb => e.symm.injective ?_⟩
  · rw [map_bot]
    exact h (e a) (hPQ a ha) (by rw [← map_inf, hxa, map_bot])
  · rw [map_bot]
    refine h (e.symm b) (hQP b hb) (e.injective ?_)
    rw [map_inf, e.apply_symm_apply, hxb, map_bot]

/-- An antitone involution on a preorder induces an order isomorphism with its order dual. -/
def ofAntitoneInvolutive {α : Type*} [Preorder α] {f : α → α} (hf : Antitone f)
    (hinv : Function.Involutive f) : α ≃o αᵒᵈ :=
  ((Function.Involutive.toPerm f hinv).trans OrderDual.toDual).toOrderIso
    (fun _ _ h ↦ by
      simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm (h := hinv),
        OrderDual.toDual_le_toDual]
      exact hf h)
    (fun _ _ h ↦ by
      simp only [Equiv.symm_trans_apply, OrderDual.toDual_symm_eq,
        Function.Involutive.toPerm_symm (h := hinv),
        Function.Involutive.coe_toPerm (h := hinv)]
      exact hf (OrderDual.ofDual_le_ofDual.mpr h))

/-- Forward evaluation of `OrderIso.ofAntitoneInvolutive`. -/
@[simp]
theorem ofAntitoneInvolutive_apply {α : Type*} [Preorder α] {f : α → α} (hf : Antitone f)
    (hinv : Function.Involutive f) (a : α) :
    ofAntitoneInvolutive hf hinv a = OrderDual.toDual (f a) :=
  (rfl)

/-- Inverse evaluation of `OrderIso.ofAntitoneInvolutive`. -/
@[simp]
theorem ofAntitoneInvolutive_symm_apply {α : Type*} [Preorder α] {f : α → α} (hf : Antitone f)
    (hinv : Function.Involutive f) (a : αᵒᵈ) :
    (ofAntitoneInvolutive hf hinv).symm a = f (OrderDual.ofDual a) := by
  rw [symm_apply_eq, ofAntitoneInvolutive_apply, hinv, OrderDual.toDual_ofDual]

section OfPreimageEquiv

variable {α β ι : Type*} [LinearOrder α] [LinearOrder β] [PartialOrder ι] {p : α → ι} {q : β → ι}

/-- The bijection glued from order isomorphisms between the fibres of two monotone maps is
strictly monotone. -/
private theorem strictMono_ofPreimageEquiv (hp : Monotone p) (hq : Monotone q)
    (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i}) :
    StrictMono (Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv) := by
  intro a a' h
  rcases (hp h.le).lt_or_eq with hlt | heq
  · -- Points over distinct values of `p` land over the same distinct values of `q`.
    refine lt_of_not_ge fun hge => hlt.not_ge ?_
    rw [← Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a,
      ← Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a']
    exact hq hge
  · -- Points over the same value are compared inside a single fibre.
    rw [Equiv.ofPreimageEquiv_apply_of_eq _ rfl, Equiv.ofPreimageEquiv_apply_of_eq _ heq.symm]
    exact (e (p a)).strictMono h

/-- **Gluing order isomorphisms along fibres.** Let `p : α → ι` and `q : β → ι` be monotone maps
from linear orders to a partial order. Order isomorphisms between the fibres `p ⁻¹' {i}` and
`q ⁻¹' {i}`, for every `i`, glue to an order isomorphism `α ≃o β` that agrees with `e i` on the
fibre of `p` over `i`. -/
def ofPreimageEquiv (hp : Monotone p) (hq : Monotone q)
    (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i}) : α ≃o β where
  toEquiv := Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv
  map_rel_iff' := (strictMono_ofPreimageEquiv hp hq e).le_iff_le

variable (hp : Monotone p) (hq : Monotone q) (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i})

/-- The glued order isomorphism has the glued bijection `Equiv.ofPreimageEquiv` as its underlying
equivalence. -/
@[simp]
theorem toEquiv_ofPreimageEquiv :
    (ofPreimageEquiv hp hq e).toEquiv =
      Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv :=
  (rfl)

/-- On the fibre of `p` over `i`, the glued order isomorphism is `e i`. -/
theorem ofPreimageEquiv_apply_of_eq {a : α} {i : ι} (h : p a = i) :
    ofPreimageEquiv hp hq e a = e i ⟨a, h⟩ :=
  Equiv.ofPreimageEquiv_apply_of_eq _ h

/-- The glued order isomorphism carries the fibre of `p` over `i` into the fibre of `q` over
`i`. -/
theorem ofPreimageEquiv_map (a : α) : q (ofPreimageEquiv hp hq e a) = p a :=
  Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a

/-- The inverse of the glued order isomorphism is glued from the inverses of the fibrewise order
isomorphisms. -/
@[simp]
theorem ofPreimageEquiv_symm :
    (ofPreimageEquiv hp hq e).symm = ofPreimageEquiv hq hp fun i => (e i).symm := by
  ext b
  rw [symm_apply_eq, ofPreimageEquiv_apply_of_eq hq hp _ rfl,
    ofPreimageEquiv_apply_of_eq hp hq e ((e (q b)).symm ⟨b, rfl⟩).property, Subtype.coe_eta,
    apply_symm_apply]

end OfPreimageEquiv

end OrderIso

namespace Antitone

/-- For an antitone involution `f` on a preorder, `a ≤ f b` holds if and only if `b ≤ f a`. -/
theorem le_apply_iff_of_involutive {α : Type*} [Preorder α] {f : α → α} (hf : Antitone f)
    (hinv : Function.Involutive f) {a b : α} : a ≤ f b ↔ b ≤ f a :=
  ⟨fun h ↦ hinv b ▸ hf h, fun h ↦ hinv a ▸ hf h⟩

/-- An antitone involution on a bounded partial order sends `⊥` to `⊤`. -/
theorem map_bot_of_involutive {α : Type*} [PartialOrder α] [OrderBot α] [OrderTop α] {f : α → α}
    (hf : Antitone f) (hinv : Function.Involutive f) : f ⊥ = ⊤ :=
  eq_top_iff.mpr (hinv ⊤ ▸ hf bot_le)

end Antitone
