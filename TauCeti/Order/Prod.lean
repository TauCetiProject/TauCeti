/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Order.Sum.Order

/-!
# Order structure of binary products

For the componentwise order on `α × β`, `Prod.exists_le_le_iff` says that two pairs have a common
lower bound exactly when their first components do and their second components do.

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
