/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Hom.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Order.Sum.Order
import Mathlib.Order.Bounds.Basic

/-!
# Order structure of binary products

For the componentwise order on `α × β`, `Prod.exists_le_le_iff` says that two pairs have a common
lower bound exactly when their first components do and their second components do.
`Set.InjOn.prod_lt_iff_of_injOn_snd` compares points of a set on which both coordinates are
injective: there `x < y` means that both coordinates of `x` are less than those of `y`. When only
the first coordinate is injective, the second need only be at most that of `y`
(`Set.InjOn.prod_lt_iff`). In an antichain of a product of two linear orders the second coordinate
decreases as the first increases (`IsAntichain.fst_lt_fst_iff`), so the last point has the least
second coordinate (`IsAntichain.isGreatest_image_fst_iff`).

For the lexicographic order on `α ×ₗ β`, `TauCeti.monotone_toLex_mk_iff` says that a map
`x ↦ (f x, u x)` is monotone exactly when `f` is monotone and `u` is weakly increasing on every
level set of `f`. `Monotone.toLex_mk_comp` applies this to `x ↦ (f x, g (w x))` for monotone
`f` and `g` and a map `w` that is weakly increasing on every level set of `f`. For a monotone map
`f` from a total preorder to a partial order, `Monotone.toLex_mk_lt_toLex_mk_iff` compares the
pairs `(a, f b)` and `(a', f b')` by `(a, b)` and `(a', b')`, if `b' < b` whenever `f b = f b'`.

`OrderIso.finSuccProdLex k β` splits `Fin (k + 1) ×ₗ β` into the pairs with first component `0`,
a copy of `β`, followed by the other pairs, a copy of `Fin k ×ₗ β`.
-/

public section

/-- Two pairs have a common lower bound exactly when their first components do and their second
components do. -/
theorem Prod.exists_le_le_iff {α β : Type*} [LE α] [LE β] {x y : α × β} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ (∃ p, p ≤ x.1 ∧ p ≤ y.1) ∧ ∃ q, q ≤ x.2 ∧ q ≤ y.2 :=
  ⟨fun ⟨r, hrx, hry⟩ ↦ ⟨⟨r.1, hrx.1, hry.1⟩, r.2, hrx.2, hry.2⟩,
    fun ⟨⟨p, hpx, hpy⟩, q, hqx, hqy⟩ ↦ ⟨(p, q), ⟨hpx, hqx⟩, ⟨hpy, hqy⟩⟩⟩

/-- In a set on which the first coordinate is injective, a pair is less than another exactly when
its first component is less and its second component is at most that of the other. -/
theorem Set.InjOn.prod_lt_iff {α β : Type*} [PartialOrder α] [Preorder β] {s : Set (α × β)}
    (h₁ : s.InjOn Prod.fst) {x y : α × β} (hx : x ∈ s) (hy : y ∈ s) :
    x < y ↔ x.1 < y.1 ∧ x.2 ≤ y.2 :=
  ⟨fun h ↦ ⟨h.le.1.lt_of_ne fun he ↦ h.ne (h₁ hx hy he), h.le.2⟩, fun h ↦ Prod.lt_iff.mpr (.inl h)⟩

/-- In a set on which both coordinates are injective, a pair is less than another exactly when both
its components are less. -/
theorem Set.InjOn.prod_lt_iff_of_injOn_snd {α β : Type*} [PartialOrder α] [PartialOrder β]
    {s : Set (α × β)} (h₁ : s.InjOn Prod.fst) (h₂ : s.InjOn Prod.snd) {x y : α × β} (hx : x ∈ s)
    (hy : y ∈ s) :
    x < y ↔ x.1 < y.1 ∧ x.2 < y.2 := by
  rw [h₁.prod_lt_iff hx hy]
  exact and_congr_right fun h ↦ ⟨fun hle ↦ hle.lt_of_ne fun he ↦ h.ne (congrArg Prod.fst
    (h₂ hx hy he)), le_of_lt⟩

namespace IsAntichain

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {A : Set (α × β)} {x y : α × β}

/-- In an antichain of a product of two linear orders, the second coordinate decreases as the first
increases. -/
theorem fst_lt_fst_iff (hA : IsAntichain (· ≤ ·) A) (hx : x ∈ A) (hy : y ∈ A) :
    x.1 < y.1 ↔ y.2 < x.2 := by
  constructor <;> intro h <;> by_contra! hle
  · exact h.ne (congrArg Prod.fst (hA.eq hx hy ⟨h.le, hle⟩))
  · exact h.ne (congrArg Prod.snd (hA.eq hy hx ⟨hle, h.le⟩))

/-- A point of an antichain of a product of two linear orders has the greatest first coordinate
exactly when it has the least second coordinate. -/
theorem isGreatest_image_fst_iff (hA : IsAntichain (· ≤ ·) A) (hx : x ∈ A) :
    IsGreatest (Prod.fst '' A) x.1 ↔ IsLeast (Prod.snd '' A) x.2 := by
  simp only [IsGreatest, IsLeast, mem_upperBounds, mem_lowerBounds, Set.forall_mem_image,
    Set.mem_image_of_mem _ hx, true_and]
  exact forall₂_congr fun y hy ↦ by rw [← _root_.not_lt, hA.fst_lt_fst_iff hx hy, _root_.not_lt]

end IsAntichain

/-- A map `x ↦ (f x, u x)` into a lexicographic product is monotone exactly when `f` is monotone
and `u` is weakly increasing on every level set of `f`. -/
theorem TauCeti.monotone_toLex_mk_iff {ι α β : Type*} [Preorder ι] [PartialOrder α] [Preorder β]
    {f : ι → α} {u : ι → β} :
    Monotone (fun x ↦ toLex (f x, u x)) ↔
      Monotone f ∧ ∀ ⦃a b⦄, a ≤ b → f a = f b → u a ≤ u b := by
  simp only [Monotone, Prod.Lex.toLex_le_toLex', forall_and]

/-- If `f` and `g` are monotone and `w` is weakly increasing on every level set of `f`, then
`x ↦ (f x, g (w x))` is monotone in the lexicographic order. -/
theorem Monotone.toLex_mk_comp {ι α β γ : Type*} [PartialOrder ι] [PartialOrder α]
    [Preorder β] [Preorder γ] {f : ι → α} {g : β → γ} {w : ι → β} (hf : Monotone f)
    (hg : Monotone g) (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a ≤ w b) :
    Monotone (fun x ↦ toLex (f x, g (w x))) :=
  TauCeti.monotone_toLex_mk_iff.2 ⟨hf, fun _ _ hab heq ↦
    hg (hab.eq_or_lt.elim (fun h ↦ (congrArg w h).le) fun hlt ↦ hw hlt heq)⟩

/-- Let `f` be a monotone map from a total preorder to a partial order. If `b' < b` in case
`f b = f b'`, then `(a, f b)` is lexicographically less than `(a', f b')` exactly when `(a, b)` is
at most `(a', b')`. -/
theorem Monotone.toLex_mk_lt_toLex_mk_iff {α β γ : Type*} [LT α] [Preorder β]
    [@Std.Total β (· ≤ ·)] [PartialOrder γ] {f : β → γ} (hf : Monotone f) {a a' : α} {b b' : β}
    (h : f b = f b' → b' < b) :
    toLex (a, f b) < toLex (a', f b') ↔ toLex (a, b) ≤ toLex (a', b') := by
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex]
  exact or_congr_right <| and_congr_right fun _ =>
    ⟨fun hlt => (Std.Total.total b b').resolve_right fun hge => hlt.not_ge (hf hge),
      fun hle => (hf hle).lt_of_ne fun he => (h he).not_ge hle⟩

namespace OrderIso

/-- `Fin (k + 1) ×ₗ β` as the lexicographic sum of the pairs with first component `0` and the
remaining pairs. This is `OrderIso.finSuccSumLex` in the first component. -/
def finSuccProdLex (k : ℕ) (β : Type*) [Preorder β] :
    Fin (k + 1) ×ₗ β ≃o β ⊕ₗ (Fin k ×ₗ β) :=
  (Prod.Lex.prodLexCongr (finSuccSumLex k) (.refl β)).trans <|
    (Prod.Lex.sumLexProdLexDistrib Unit (Fin k) β).trans <|
      (Prod.Lex.uniqueProd Unit β).sumLexCongr (.refl _)

variable {k : ℕ} {β : Type*} [Preorder β]

/-- `OrderIso.finSuccProdLex` sends a pair with first component `0` to the left summand. -/
@[simp]
theorem finSuccProdLex_zero (b : β) :
    finSuccProdLex k β (toLex (0, b)) = toLex (Sum.inl b) :=
  (rfl)

/-- `OrderIso.finSuccProdLex` sends a pair with first component `i.succ` to the right summand. -/
@[simp]
theorem finSuccProdLex_succ (i : Fin k) (b : β) :
    finSuccProdLex k β (toLex (i.succ, b)) = toLex (Sum.inr (toLex (i, b))) :=
  (rfl)

/-- The inverse of `OrderIso.finSuccProdLex` sends `b` in the left summand to `(0, b)`. -/
@[simp]
theorem finSuccProdLex_symm_inl (b : β) :
    (finSuccProdLex k β).symm (toLex (Sum.inl b)) = toLex (0, b) :=
  (rfl)

/-- The inverse of `OrderIso.finSuccProdLex` sends `(i, b)` in the right summand to
`(i.succ, b)`. -/
@[simp]
theorem finSuccProdLex_symm_inr (q : Fin k ×ₗ β) :
    (finSuccProdLex k β).symm (toLex (Sum.inr q)) = toLex ((ofLex q).1.succ, (ofLex q).2) :=
  (rfl)

end OrderIso
